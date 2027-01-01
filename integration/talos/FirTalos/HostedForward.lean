module

public import FirTalos.HostedScalarPrefix

/-!
# Passing a value through a local join

A jump to a unary local join transfers an argument through a block,
a load and store, and a branch to the continuation. The source restores
the captured environment before installing the parameter.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {j : LCNF.FunDecl .impure} {p : LCNF.Param .impure} {x : FVarId}
  {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {src : Fir.Wasm.Module}
  {code : List Fir.Wasm.Instruction} {program outer : Wasm.Program}

/-- A local join called in tail position with a represented parameter. -/
def forward (j : LCNF.FunDecl .impure) (x : FVarId) : Spec.Code :=
  .jp j (.jmp j.fvarId #[.fvar x])

def withJoin (ctx : Fir.Wasm.Context) (j : LCNF.FunDecl .impure) : Fir.Wasm.Context :=
  {ctx with joins := (j.fvarId, j) :: ctx.joins}

theorem join_lower {body : Spec.Code}
    (ok : compileCode ctx (.jp j body) = .ok code) :
    ∃ first last, compileCode (withJoin ctx j) body = .ok first ∧
      compileCode (withJoin ctx j) j.value = .ok last ∧
      code = .block j.fvarId first :: last := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  dsimp only at core
  change (do
    let a ← compileCodeCore (withJoin ctx j) body
    let b ← compileCodeCore (withJoin ctx j) j.value
    pure ([.block j.fvarId a] ++ b) : CompileM (List Fir.Wasm.Instruction)) =
      some (.ok code) at core
  cases first : compileCodeCore (withJoin ctx j) body with
  | none => simp [first, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
  | some left =>
    cases left with
    | error => simp [first, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core; cases core
    | ok a =>
      cases last : compileCodeCore (withJoin ctx j) j.value with
      | none => simp [first, last, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
      | some right =>
        cases right with
        | error => simp [first, last, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core; cases core
        | ok b =>
          refine ⟨a,b,finishCompileResult_eq_ok_iff.mpr first,
            finishCompileResult_eq_ok_iff.mpr last,?_⟩
          rw [first,last] at core
          exact (Except.ok.inj (Option.some.inj core)).symm

private theorem jump_lower {id : FVarId} {args : Array Spec.Arg}
    (ok : compileCode ctx (.jmp id args) = .ok code) : compileJump ctx id args = .ok code := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  exact Option.some.inj core

theorem forward_lower (params : j.params = #[p])
    (ok : compileCode ctx (forward j x) = .ok code) :
    ∃ load last, (load = Fir.Wasm.Instruction.localGet x ∨ load = .localGetObject x) ∧
      compileCode (withJoin ctx j) j.value = .ok last ∧
      code = .block j.fvarId [load,.localSet p.fvarId,.br j.fvarId] :: last := by
  obtain ⟨first,last,entry,tail,rfl⟩ := join_lower ok
  have jump := jump_lower entry
  simp [compileJump, withJoin, findJoinPoint?, params, List.foldlM_cons,
     bind, Except.bind, pure, Except.pure] at jump
  cases kind : checkedJoinParamKind j p with
  | error => simp [kind] at jump
  | ok k =>
    cases lookup : findLocalKind? ctx.localKinds x with
    | none => cases k <;> simp [kind, compileArg, lookup] at jump
    | some actual =>
      cases k <;> simp only [kind, compileArg, lookup] at jump
      all_goals
        split_ifs at jump <;> simp at jump
        all_goals subst first
        all_goals first
          | exact ⟨_, _, .inl rfl, tail, rfl⟩
          | exact ⟨_, _, .inr rfl, tail, rfl⟩

def transfer (fromIndex toIndex : Nat) : Wasm.Instruction :=
  .block 0 0 [.localGet fromIndex, .localSet toIndex, .br 0] [] []

theorem forward_adapt (params : j.params = #[p])
    (ok : compileCode ctx (forward j x) = .ok code)
    (emitted : instructions src fn [] code = .ok program) :
    ∃ i k last rest, findFVar? (fn.params.toList ++ fn.locals.toList) x = some i ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) p.fvarId = some k ∧
      compileCode (withJoin ctx j) j.value = .ok last ∧
      instructions src fn [] last = .ok rest ∧ program = transfer i k :: rest := by
  obtain ⟨load,last,choice,compiled,rfl⟩ := forward_lower params ok
  rcases choice with rfl | rfl
  all_goals
    simp only [instructions, instruction, findLabel?, beq_self_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure] at emitted
    cases get : findFVar? (fn.params.toList ++ fn.locals.toList) x with
    | none => simp [get, throw] at emitted
    | some i =>
      cases set : findFVar? (fn.params.toList ++ fn.locals.toList) p.fvarId with
      | none => simp [get, set, throw] at emitted
      | some k =>
        cases rest : instructions src fn [] last with
        | error => simp [get,set,rest] at emitted
        | ok tail =>
          simp only [get,set,rest,Except.ok.injEq] at emitted
          exact ⟨_,_,_,_,rfl,rfl,compiled,rest,emitted.symm⟩


variable {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {n time : Nat} {sc : Spec.Scope .bits32}
  {ls : Wasm.Locals} {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
  {wm : Wasm.Module} {env : Wasm.HostEnv Host} {initial : StructuredWasmState Host}
  {store : Wasm.Store Host} {am : AddrMap}

/-- This hypothesis is used only on the safe side of the contract's
wrong-prefix split. All code in this fragment preserves the initial trace. -/
def NoLocalFault (mod : Spec.Module) (entry : Name) (oracle : Spec.ExternalOracle .bits32)
    (input : SourceInput) : Prop :=
  ∀ n, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
    (Spec.start mod entry input.args input.rt) n ≠ .inl (.goesWrong input.rt.trace)

open Fir.LeanIR.Spec.RC (bindList bind_eq)

private theorem bind_one (v : Spec.Value .bits32) (env : Spec.Env .bits32)
    (kept : ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .erased ∧ t ≠ .void) :
    Spec.bindParams env #[p] #[v] = .ok ((p.fvarId,v) :: env) ∨
    Spec.bindParams env #[p] #[v] = .error .invalid := by
  rw [bind_eq env rfl]
  cases type : ImpureType.ofExpr? p.type with
  | none => simp [bindList, type, Spec.need, bind, Except.bind]
  | some t =>
    obtain ⟨e,z⟩ := kept t type
    have rep : (t == .erased || t == .void) = false := by
      cases t <;> first | rfl | contradiction
    cases fits : v.matchesType t <;>
      simp only [bindList, type, Spec.need, Spec.checkedValue, Spec.ensure, rep, fits,
        bind, Except.bind, pure, Except.pure] <;> first | exact .inl rfl | exact .inr rfl

private theorem forward_source (params : j.params = #[p])
    (kept : ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .erased ∧ t ≠ .void)
    (safe : NoLocalFault mod entry oracle input)
    (atJoin : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (forward j x),[],input.rt⟩) :
    ∃ v, sc.get x = .ok v ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+2) =
        .inr ⟨.code (Spec.boundScope sc p.fvarId v) j.value,[],input.rt⟩ := by
  specialize safe (n+2)
  rw [Spec.atTime, Spec.atTime, atJoin] at safe ⊢
  let binder : Spec.Join .bits32 := ⟨j,sc.env,sc.joins⟩
  let entered := { sc with joins := (j.fvarId,binder) :: sc.joins }
  have bound : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (forward j x),[],input.rt⟩ =
      .inr ⟨.code entered (.jmp j.fvarId #[.fvar x]),[],input.rt⟩ := rfl
  simp only [bound] at safe ⊢
  have argument : (#[.fvar x] : Array Spec.Arg).mapM entered.arg =
      (do let v ← sc.get x; pure #[v]) := by
    rw [Array.mapM_eq_mapM_toList]
    have read : entered.arg (.fvar x) = sc.get x := rfl
    simp only [List.mapM_cons, read]
    cases sc.get x <;> rfl
  simp only [Spec.step, Spec.advance, Spec.runCode, argument, entered, binder,
    List.lookup, beq_self_eq_true, params, Spec.need, bind, Except.bind,
    pure, Except.pure] at safe ⊢
  cases get : sc.get x with
  | error err =>
    cases err with
    | invalid => simp [get] at safe
    | failure e =>
      unfold Spec.Scope.get at get
      cases found : sc.env.lookup x <;> simp [Spec.need,found] at get
  | ok v =>
    refine ⟨v,rfl,?_⟩
    rcases bind_one v sc.env kept with ok | fail
    · simp only [ok]; rfl
    · simp [get,fail] at safe


def passLocal (i k : Nat) (ls : Wasm.Locals) : Option Wasm.Locals := do
  let v ← ls.get i
  let updated ← {ls with values := v :: ls.values}.set? k v
  return {updated with values := ls.values}

/-- The entry block, load, assignment, branch and label exit are five
actual steps. Bad local indices end in a stuck state before the branch. -/
theorem transfer_step {i k : Nat}
    (reached : atTime (returnMachine cache fallback wm env) initial time =
      .inr ⟨store, .running ls (transfer i k :: outer), []⟩) :
    atTime (returnMachine cache fallback wm env) initial (time+5) =
      match passLocal i k ls with
      | some out => .inr ⟨store, .running out outer, []⟩
      | none => .inl (.goesWrong store.host.runtime.trace) := by
  rw [atTime_succ, atTime_succ, atTime_succ, atTime_succ, atTime_succ, reached]
  cases get : ls.get i with
  | none =>
    simp only [returnMachine, transfer, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
      Wasm.execOne.eq_def, get, passLocal, bind, Option.bind]
  | some v =>
    cases set : {ls with values := v :: ls.values}.set? k v <;>
      simp only [returnMachine, transfer, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
        Wasm.execOne.eq_def, get, set, passLocal, bind, Option.bind, pure,
        List.take_zero, List.drop_zero, List.nil_append]

theorem forward_step (params : j.params = #[p])
    (kept : ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .erased ∧ t ≠ .void)
    (safe : NoLocalFault mod entry oracle input)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (forward j x),[],input.rt⟩)
    (compiled : compileCode ctx (forward j x) = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (targetAt : atTime (returnMachine cache fallback wm env) initial time =
      .inr ⟨store,.running ls (program ++ outer),[]⟩) :
    ∃ v out rest last, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+2) =
        .inr ⟨.code (Spec.boundScope sc p.fvarId v) j.value,[],input.rt⟩ ∧
      compileCode (withJoin ctx j) j.value = .ok rest ∧
      instructions src fn [] rest = .ok last ∧
      Nonempty (LocalImage am (Spec.boundScope sc p.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache fallback wm env) initial (time+5) =
        .inr ⟨store,.running out (last ++ outer),[]⟩ := by
  obtain ⟨v,read,reached⟩ := forward_source params kept safe sourceAt
  obtain ⟨i,k,rest,last,idx,dst,body,tail,rfl⟩ := forward_adapt params compiled emitted
  obtain ⟨c,get,val⟩ := image.reads trivial read
  obtain ⟨_,pos,physical⟩ := image.physical get
  rw [idx] at pos
  cases pos
  let w := physicalOfLane c.toLaneValue
  have valid := findFVar?_lt_length dst
  simp only [List.length_append, Array.length_toList, image.shape] at valid
  obtain ⟨updated,ok⟩ := locals_set?_exists
    (locals := {ls with values := w :: ls.values}) (value := w) valid
  let out := {updated with values := ls.values}
  have passed : passLocal i k ls = some out := by
    change ls.get i = some w at physical
    simp only [passLocal, physical, bind, Option.bind, ok, pure]
    rfl
  have lengths := locals_lengths_of_set? ok
  have update := localUpdate_of_set? ok
  have write : LocalUpdate ls out k w := update
  let image' := image.assign dst (.refl _) val write lengths.1 lengths.2
  refine ⟨v,out,rest,last,reached,body,tail,⟨{ image' with
    reads := fun _ a => image'.reads (.inr trivial) a }⟩,rfl,?_⟩
  simp only [List.cons_append] at targetAt
  rw [transfer_step targetAt, passed]


end FirTalos.HostedSteps
