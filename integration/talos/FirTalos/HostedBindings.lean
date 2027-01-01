module

public import FirTalos.HostedConstants
public import FirTalos.HostedSegments
public import Fir.Compiler.HeapArguments

/-!
# Local bindings across indexed hosted segments

Keep local correspondence for the identifiers used by the continuation.
A fresh write may shadow an earlier binding. Distinct identifiers keep
their old numeric slots and their representation under an extended map.
-/

@[expose] public section

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation

/-- The environment is defined where the next instructions need it.
Every represented lane has its actual numeric Wasm local. -/
structure LocalImage (m : AddrMap) (sc : Spec.Scope .bits32)
    (need : FVarId → Prop) (fn : Fir.Wasm.Function) (ls : Wasm.Locals) where
  locals : FVarId → Option ConcreteValue
  shape : fn.params.size + fn.locals.size = ls.params.length + ls.locals.length
  reads : ∀ {x v}, need x → sc.get x = .ok v →
    ∃ c, locals x = some c ∧ SpecValueRel m c v
  physical : ∀ {x c}, locals x = some c →
    ∃ i, findFVar? (fn.params.toList ++ fn.locals.toList) x = some i ∧
      ls.get i = some (physicalOfLane c.toLaneValue)

variable {m m' : AddrMap} {sc : Spec.Scope .bits32} {need : FVarId → Prop}
  {fn : Fir.Wasm.Function} {ls out : Wasm.Locals} {x : FVarId} {index : Nat}
  {c : ConcreteValue} {v : Spec.Value .bits32} {raw : Array Spec.Arg}

theorem LocalImage.arguments (image : LocalImage m sc need fn ls)
    (used : ∀ x, (.fvar x : Spec.Arg) ∈ raw → need x) :
    ReadsLocals m sc image.locals raw :=
  fun x _ member read => image.reads (used x member) read

def LocalImage.assign (image : LocalImage m sc need fn ls)
    (found : findFVar? (fn.params.toList ++ fn.locals.toList) x = some index)
    (ext : m.Extends m') (val : SpecValueRel m' c v)
    (write : LocalUpdate ls out index (physicalOfLane c.toLaneValue))
    (pars : out.params.length = ls.params.length)
    (locals : out.locals.length = ls.locals.length) :
    LocalImage m' (Spec.boundScope sc x v) (fun y => y = x ∨ need y) fn out where
  locals := fun y => if y == x then some c else image.locals y
  shape := by rw [pars, locals, image.shape]
  reads := by
    intro y w member read
    by_cases eq : y = x
    · subst y
      simp [Spec.boundScope, Spec.Scope.get, Spec.need] at read
      subst w
      exact ⟨c, ite_eq_left (beq_self_eq_true x), val⟩
    · have old : sc.get y = .ok w := by
        simpa [Spec.boundScope, Spec.Scope.get, List.lookup, beq_eq_false_iff_ne.mpr eq] using read
      obtain ⟨a, get, related⟩ := image.reads (member.resolve_left eq) old
      exact ⟨a, by simpa [beq_eq_false_iff_ne.mpr eq] using get, related.mono ext⟩
  physical := by
    intro y a get
    split at get
    · rename_i e
      have eq : y = x := eq_of_beq e
      subst y
      cases get
      exact ⟨index, found, write.1⟩
    · rename_i e
      have ne : y ≠ x := fun eq => e (by rw [eq]; exact beq_self_eq_true x)
      obtain ⟨i, lookup, value⟩ := image.physical get
      have distinct : y.name ≠ x.name := by
        intro e
        apply ne
        cases y; cases x; cases e; rfl
      exact ⟨i, lookup, (write.2 (findFVar?_ne_of_name_ne _ distinct lookup found)).trans value⟩

variable {tables : ClosureTables} {mod : Spec.Module} {st next : Spec.State .bits32}
  {decl : LCNF.LetDecl .impure} {tail : Spec.Code} {initial : Wasm.Store Host}
  {rest : Wasm.Program} {frames : List StructuredWasmFrame}

/-- Common continuation invariant after a local binding. The new scope
contains the source result and the remaining machine instructions start
on the original expression stack. Only a heap replacement may change the
store. The new map preserves all previously represented addresses. -/
def BindingAfter (tables : ClosureTables) (st : Spec.State .bits32)
    (sc : Spec.Scope .bits32) (x : FVarId) (tail : Spec.Code) (m : AddrMap)
    (need : FVarId → Prop) (fn : Fir.Wasm.Function) (initial : Wasm.Store Host)
    (ls : Wasm.Locals) (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (next : Spec.State .bits32) (after : StructuredWasmState Host) : Prop :=
  ∃ v out m',
    next = {st with rt.heap := next.rt.heap, control := .code (Spec.boundScope sc x v) tail} ∧
    after.control = .running out rest ∧ after.frames = frames ∧ out.values = ls.values ∧
    (after.store = initial ∨ after.store = replaceHeap initial after.store.host.runtime.heap) ∧
    m.Extends m' ∧ HeapRel tables next.rt.heap after.store.host.runtime.heap m' ∧
    WithinCharge after.store.host.runtime.heap next.rt.heap ∧
    Nonempty (LocalImage m' (Spec.boundScope sc x v) (fun y => y = x ∨ need y) fn out)

/-- A binding does not disturb the source or target trace and world. -/
theorem BindingAfter.observations {after : StructuredWasmState Host}
    (related : BindingAfter tables st sc x tail m need fn initial ls rest frames next after) :
    next.rt.trace = st.rt.trace ∧ next.rt.world = st.rt.world ∧
    after.store.host.runtime.trace = initial.host.runtime.trace ∧
    after.store.host.runtime.world = initial.host.runtime.world := by
  obtain ⟨_, _, _, source, _, _, _, store, _⟩ := related
  rw [source]
  rcases store with same | updated
  · rw [same]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [updated]
    exact ⟨rfl, rfl, rfl, rfl⟩

variable {E R : Type} {isAtomic : Wasm.Instruction → Bool}
  {trace : Wasm.Store Host → Array E} {world : Wasm.Store Host → Nat}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
  {classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
  {source : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {labels : LabelContext}
  {program : Wasm.Program} {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}

/-- Literal case of the public segment simulation. At every absolute
index the concrete machine makes progress to a related continuation. -/
theorem literal_segment {lit : LCNF.LitValue}
    {entry : Name} {oracle : Spec.ExternalOracle .bits32} {input : SourceInput} {n : Nat}
    (small : SmallRun mod oracle entry input)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let decl tail))
    (literal : decl.value = .lit lit)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (rel : HeapRel tables st.rt.heap initial.host.runtime.heap m)
    (budget : WithinCharge initial.host.runtime.heap st.rt.heap)
    (image : LocalImage m sc need fn ls)
    (i32 : ∀ v, isAtomic (.const v) = true)
    (i64 : ∀ v, isAtomic (.constI64 v) = true)
    (atomic : ∀ i, isAtomic (.localSet i) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env)
      (fun s => trace s.store) (fun s => world s.store))
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) (time : Nat) :
    Nonempty (SegmentAdvance (target := structuredTargetTraceMachineWithTerminal isAtomic trace
      world terminal classify target.wasmModule hosts.env law)
      (BindingAfter tables st sc decl.fvarId tail m need fn initial ls rest frames)
      next time ⟨initial, .running ls (program ++ rest), frames⟩) := by
  obtain ⟨idx, out, final, m', c, v, found, eq, store, ext, heap, charge, val,
      update, pars, locals, stack, _, run⟩ :=
    all_literals isAtomic trace terminal classify small reached ctrl literal step compiled
      adapted resolved emitted rel budget ls image.shape i32 i64 atomic rest frames
  let before : StructuredWasmState Host := ⟨initial, .running ls (program ++ rest), frames⟩
  have related : BindingAfter tables st sc decl.fvarId tail m need fn initial ls rest frames
      next ⟨final, .running out rest, frames⟩ :=
    ⟨v, out, m', eq, rfl, rfl, stack, store, ext, heap, charge,
      ⟨image.assign found ext val update pars locals⟩⟩
  exact ⟨advanceOfTime law (by decide : 0 < 2) (run before 0 rfl) related time⟩

end FirTalos.HostedSteps
