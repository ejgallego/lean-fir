import Batteries.Tactic.OpenPrivate
import FirTalos.ConcreteFinalLcnfTyping

/-!
# Source steps in the routing fragment

Execution preserves fragment membership of the current code and of each
saved continuation. The same step also runs above a shorter stack unless
it is returning to one of the removed callers. This fact is what lets
us isolate a nonreturning activation later. In the other direction,
an advance in an empty runtime can be replayed above arbitrary callers
in any existing runtime.
-/

namespace Fir.Scalar

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Correctness FirTalos.Concrete

/-- All available parameter and result kinds are scalar. A declaration
with no result kind is allowed in the table. Reaching it as the entry
or as the result-producing callee of a validated let is excluded. -/
def AllScalarSignatures (program : Fir.LeanIR.ImpureProgram) : Prop :=
  ∀ {name d}, program.findDecl? name = some d →
    (∀ k, effectiveDeclarationResultKind? d = some k → k.isScalar = true) ∧
    (∀ ks, declarationParameterKinds? program d = some ks →
      ∀ k ∈ ks.toList, k.isScalar = true)

/-- Check syntax and internal call sites, including self calls.
The separate signature condition restricts types. -/
inductive Body (p : Fir.LeanIR.ImpureProgram) : LCNF.Code .impure → Prop where
  | ret {x} : Body p (.return x)
  | branch {cs} (arms : ∀ alt ∈ cs.alts.toList, Body p alt.getCode) : Body p (.cases cs)
  | call {decl : LCNF.LetDecl .impure} {tail name args d body}
      (site : decl.value = .fap name args)
      (positive : args.isEmpty = false)
      (found : p.findDecl? name = some d)
      (internal : d.value = .code body)
      (arity : args.size = d.params.size)
      (rest : Body p tail) : Body p (.let decl tail)

structure Fragment (p : Fir.LeanIR.ImpureProgram) : Prop where
  scalar : AllScalarSignatures p
  closed : ∀ {name d code}, p.findDecl? name = some d → d.value = .code code → Body p code

/-- Lean's ABI compatibility can forget object information. At a
scalar destination it determines the argument kind exactly. -/
theorem scalar_eq {actual expected : AbiKind}
    (hs : expected.isScalar = true) (hc : actual.leanCompatible expected = true) :
    actual = expected := by
  cases actual <;> cases expected <;>
    simp_all [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike, AbiKind.isScalar]

theorem positiveArity {args : Array (LCNF.Arg .impure)} {n : Nat}
    (positive : args.isEmpty = false) (arity : args.size = n) : 0 < n := by
  rw [← arity]
  exact Nat.pos_of_ne_zero fun eq => by simp [Array.isEmpty, eq] at positive

open private FirTalos.Concrete.selected_alt_mem_of_chooseAlt from
  FirTalos.ConcreteStructuredValidation
open Fir.LeanIR (ImpureProgram)

theorem selectedAlternative {tag alts body} (h : chooseAlt tag alts = some body) :
    ∃ a ∈ alts, a.getCode = body := by
  rcases FirTalos.Concrete.selected_alt_mem_of_chooseAlt h with ⟨_, member⟩ | member <;>
    exact ⟨_, member, rfl⟩

def ResumeCode (p : ImpureProgram) : Frame → Prop
  | .bind _ tail .. => Body p tail
  | _ => False

def Ready (p : ImpureProgram) : Control → Prop
  | .code c => Body p c
  | .yielded _ => True
  | .invokeName name args =>
    ∃ d body, p.findDecl? name = some d ∧ d.value = .code body ∧
      args.size = d.params.size ∧ 0 < d.params.size
  | .invokeValue .. => False

/-- Purely source-side stack and control shape. In particular we do not
constrain the contents of the saved local environments or their depth. -/
structure Active (p : ImpureProgram) (s : MachineState) : Prop where
  program : s.program = p
  ready : Ready p s.control
  saved : ∀ f ∈ s.frames, ResumeCode p f

variable {p : ImpureProgram} {impl : ExternalImpl} {s t : MachineState}

/-- A typed entry is an active saturated request before the initial step. -/
theorem Active.initial {e d body ks} {xs : Array Value}
    (found : p.findDecl? e = some d) (code : d.value = .code body)
    (pos : 0 < d.params.size) (params : declarationParameterKinds? p d = some ks)
    (typed : SemanticValuesAtAbi ks.toList xs.toList) :
    Active p (initialState p e xs {}) :=
  ⟨rfl, ⟨d, body, found, code,
    (by simpa using typed.length : ks.size = xs.size).symm.trans
      (declarationParameterKinds?_size_of_some params), pos⟩, by simp [initialState]⟩

/-- Erasing a suffix of callers commutes with this step, provided
a yield still has a local continuation. -/
def Trims (s t : MachineState) : Prop :=
  ∀ {base top : List Frame}, s.frames = top ++ base →
    (∀ v, s.control = .yielded v → s.frames ≠ base) →
    ∃ more, t.frames = more ++ base ∧
      coreStep {s with frames := top} = .next {t with frames := more}

/-- A transition can shed suspended callers. If it succeeded in an
empty runtime, it can also run in a pre-existing one without disturbing it. -/
structure LocalStep (s t : MachineState) : Prop where
  trim : Trims s t
  replay : s.runtime = {} → ∀ rt fs,
    coreStep {s with runtime := rt, frames := s.frames ++ fs} =
      .next {t with runtime := rt, frames := t.frames ++ fs}

/-- These cases read no caller. They may push one. -/
private theorem above (step : executeStep impl s = .next t) (u : MachineState)
    (extra : List Frame)
    (law : ∀ fs rt, rt = s.runtime ∨ s.runtime = {} →
      coreStep {s with frames := fs, runtime := rt} =
        .next {u with frames := extra ++ fs, runtime := rt}) :
    t = {u with frames := extra ++ s.frames, runtime := s.runtime} ∧ LocalStep s t := by
  have eq : coreStep s = _ := law s.frames s.runtime (.inl rfl)
  simp only [executeStep, eq, ExecResult.next.injEq] at step
  subst t
  refine ⟨rfl, ?_, ?_⟩
  · intro base top split _
    exact ⟨extra ++ top, by simp [split], law top s.runtime (.inl rfl)⟩
  · intro empty rt fs
    simpa only [List.append_assoc] using law (s.frames ++ fs) rt (.inr empty)

private theorem mustSucceed (step : executeStep impl s = .next t)
    {α : Type} (test : Except RuntimeFault α)
    (fails : ∀ f, test = .error f → coreStep s = fail s f) : ∃ v, test = .ok v := by
  cases eq : test with
  | ok v => exact ⟨_, rfl⟩
  | error f =>
    simp only [executeStep, fails f eq, fail] at step
    contradiction

theorem returning {id} (step : executeStep impl s = .next t)
    (active : s.control = .code (.return id)) :
    ∃ v, t = {s with control := .yielded v} ∧ LocalStep s t := by
  obtain ⟨v, read⟩ := mustSucceed step (lookupValue s.env id)
    fun _ eq => by simp only [coreStep, active, eq]
  exact ⟨v, above step {s with control := .yielded v} []
    (fun _ _ _ => by simp only [coreStep, active, read]; rfl)⟩

theorem branching {cs} (step : executeStep impl s = .next t)
    (active : s.control = .code (.cases cs)) :
    ∃ alt ∈ cs.alts.toList, t = {s with control := .code alt.getCode} ∧ LocalStep s t := by
  obtain ⟨v, read⟩ := mustSucceed step (lookupValue s.env cs.discr)
    fun _ eq => by simp only [coreStep, active, eq]
  obtain ⟨tag, tagEq⟩ := mustSucceed step (getTag s.runtime v)
    fun _ eq => by simp only [coreStep, active, read, eq]
  cases chosen : chooseAlt tag cs.alts.toList with
  | none =>
    simp only [executeStep, coreStep, active, read, tagEq, chosen, fail] at step
    contradiction
  | some body =>
    obtain ⟨alt, mem, rfl⟩ := selectedAlternative chosen
    refine ⟨alt, mem, above step {s with control := .code alt.getCode} [] ?_⟩
    intro fs rt ok
    -- A successful tag read with the empty heap cannot have read an address.
    have same : getTag rt v = .ok tag := by
      rcases ok with rfl | empty
      · exact tagEq
      rw [empty] at tagEq
      cases v <;> try exact tagEq
      case object ref =>
        cases ref
        · exact tagEq
        · contradiction
    simp only [coreStep, active, read, same, chosen]
    rfl

theorem calling {decl tail name args} (step : executeStep impl s = .next t)
    (active : s.control = .code (.let decl tail))
    (site : decl.value = .fap name args) :
    ∃ vs : Array Value, vs.size = args.size ∧
      t = {s with control := .invokeName name vs, frames := .bind decl.fvarId tail s.env s.joins :: s.frames} ∧
      LocalStep s t := by
  obtain ⟨vs, read⟩ := mustSucceed step (evalArgs s.env args) fun f eq => by
    simp only [coreStep, active, evalLetValue, site, eq, Bind.bind, Except.bind]
  refine ⟨vs, evalArgs_size_of_ok read, above step {s with control := .invokeName name vs}
    [.bind decl.fvarId tail s.env s.joins] ?_⟩
  intro fs rt _
  simp only [coreStep, active, evalLetValue, site, read, Bind.bind, Except.bind]
  rfl

/-- A ready internal invocation actually has a successor. Parameter
binding is independent of the old environment, local jumps and frames. -/
theorem enterAt {name vs d body}
    (active : s.control = .invokeName name vs)
    (found : s.program.findDecl? name = some d)
    (defined : d.value = .code body)
    (arity : vs.size = d.params.size)
    (positive : 0 < d.params.size) :
    ∃ env, ∀ old joins fs rt,
      coreStep {s with env := old, joins, frames := fs, runtime := rt} =
        .next {s with control := .code body, env, joins := [], frames := fs, runtime := rt} := by
  obtain ⟨env, bound⟩ := bindParams_exists_of_size_eq d.params vs arity.symm
  refine ⟨env, fun _ _ fs rt => ?_⟩
  have pos : 0 < vs.size := arity.symm ▸ positive
  simp [coreStep, invokeDecl, active, found, defined, ← arity, Array.isEmpty, bound,
    Nat.ne_of_gt pos]

theorem Active.invoke {name vs} (live : Active p s)
    (active : s.control = .invokeName name vs) (impl : ExternalImpl) :
    ∃ t, executeStep impl s = .next t := by
  have ready := live.ready
  rw [active, Ready, ← live.program] at ready
  obtain ⟨_, _, found, defined, arity, pos⟩ := ready
  obtain ⟨_, step⟩ := enterAt active found defined arity pos
  have eq : coreStep s = _ := step s.env s.joins s.frames s.runtime
  simp only [executeStep, eq, ExecResult.next.injEq]
  exact ⟨_, rfl⟩

theorem entering {name vs d body} (step : executeStep impl s = .next t)
    (active : s.control = .invokeName name vs)
    (found : s.program.findDecl? name = some d)
    (defined : d.value = .code body)
    (arity : vs.size = d.params.size)
    (positive : 0 < d.params.size) :
    ∃ env, t = {s with control := .code body, env, joins := []} ∧ LocalStep s t := by
  obtain ⟨env, law⟩ := enterAt active found defined arity positive
  exact ⟨env, above step {s with control := .code body, env, joins := []} [] (fun fs rt _ => law s.env s.joins fs rt)⟩

theorem Active.next (frag : Fragment p) (live : Active p s)
    (step : executeStep impl s = .next t) :
    Active p t ∧ t.runtime = s.runtime ∧ LocalStep s t := by
  obtain ⟨prog, ready, saved⟩ := live
  subst p
  cases ctrl : s.control <;> rw [ctrl, Ready] at ready
  case invokeValue => contradiction
  case invokeName =>
    obtain ⟨_, _, found, defined, arity, pos⟩ := ready
    obtain ⟨_, rfl, trim⟩ := entering step ctrl found defined arity pos
    exact ⟨⟨rfl, frag.closed found defined, saved⟩, rfl, trim⟩
  case yielded =>
    cases fs : s.frames with
    | nil => simp [executeStep, coreStep, ctrl, fs] at step
    | cons f tail =>
      rw [fs, List.forall_mem_cons] at saved
      cases f <;> try exact False.elim saved.1
      simp only [executeStep, coreStep, ctrl, fs, ExecResult.next.injEq] at step
      subst t
      refine ⟨⟨rfl, saved.1, saved.2⟩, rfl, ?_, ?_⟩
      · intro base top split nonempty
        cases top with
        | nil => exact (nonempty _ ctrl split).elim
        | cons head rest =>
          rw [fs, List.cons_append] at split
          obtain ⟨rfl, rfl⟩ := List.cons.inj split
          exact ⟨rest, rfl, by simp only [coreStep, ctrl]⟩
      · intros
        simp only [coreStep, ctrl, fs, List.cons_append]
  case code =>
    cases ready with
    | ret =>
      obtain ⟨_, rfl, trim⟩ := returning step ctrl
      exact ⟨⟨rfl, trivial, saved⟩, rfl, trim⟩
    | branch arms =>
      obtain ⟨a, mem, rfl, trim⟩ := branching step ctrl
      exact ⟨⟨rfl, arms a mem, saved⟩, rfl, trim⟩
    | @call _ _ _ _ d _ site positive found internal arity rest =>
      obtain ⟨vs, count, rfl, trim⟩ := calling step ctrl site
      have pos := positiveArity positive arity
      exact ⟨⟨rfl, ⟨_, _, found, internal, count.trans arity, pos⟩,
        List.forall_mem_cons.mpr ⟨rest, saved⟩⟩, rfl, trim⟩

end Fir.Scalar
