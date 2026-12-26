import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.LinkedRuns
import FirTalos.HostedModel
import FirTalos.HostedRuntimeLaws
import FirTalos.TailCallRefinementSim

/-!
# `Linking.Supplied` along reachable runs of validated, adapted modules

This file discharges the `enough : ∀ i s, atTime (p.step m env) a i = .inr s → Supplied m s`
premise of `FirTalos.Linking.Linked.runs` (Count 3b) for every validated and adapted
module (`FirTalos.adapt source spell = .ok target`):

1. A lightweight stack-height typing judgment (`InstOk`, `ProgOk`, `FuncsOk`) on
   adapted Talos `Wasm.Program`s using `AtomicStackEffect` (abstracting atomic
   instruction execution to pure `(pops, pushes)` stack-height laws) and a `List Bool`
   of branch-target reachability flags matching `Adapter.LabelContext`.
2. Frame-stack and state invariants (`FramesOk`, `StateOk`) preserved by every
   `StructuredWasmStep m env` under `FuncsOk m` and `ImportResultsExact m env`,
   immediately implying `Linking.Supplied m state` (`StateOk.supplied`).
3. Full soundness of `FirTalos.instructions` / `FirTalos.function` / `FirTalos.adapt`
   against `Fir.Wasm.validateModule` (`adapted_funcsOk`), covering every
   `Fir.Wasm.Instruction` constructor (including all scalar, float, memory, conversion,
   and structured-control instructions).
4. Unconditional `resolvedImportResultsExact` for every `resolveHostsIn reuse source = .ok hosts`
   across both `.frontier` and `.lists guard` hosting modes and all external imports.
5. Top-level theorems covering BOTH function-body entry (`entryFrame` /
   `functionEntry`: `supplied_of_adapted_run`, `supplied_of_adapted_functionEntry`,
   `supplied_of_hosted_run`) AND synthetic top-level call entry
   (`⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩`, matching `Observer.start`:
   `topCall_stateOk`, `supplied_of_adapted_topCall_reaches`,
   `supplied_of_adapted_topCall_run`, `supplied_of_ideal_topCall_run`,
   `supplied_of_hosted_topCall_run`), with zero extra hypotheses beyond
   `adapt` / `resolveHostsIn`.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.HostedRuntimeLaws

open private checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical
  validateFunctionWithIndex from Fir.Wasm.Validate

/-! ## 1. Stack-height typing for adapted Talos programs -/

/-- Pure stack-height effect `(pops, pushes)` of an atomic Wasm instruction:
whenever `execOne` falls through from at least `pops` values, the resulting
operand stack has height `l.values.length - pops + pushes`. -/
def AtomicStackEffect (inst : Wasm.Instruction) (pops pushes : Nat) : Prop :=
  IsEmittedAtomicInstruction inst ∧
  ∀ {α : Type} {fuel : Nat} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {st st' : Wasm.Store α} {l l' : Wasm.Locals},
    Wasm.execOne fuel m st l inst env = .Fallthrough st' l' →
    pops ≤ l.values.length →
    l'.values.length = l.values.length - pops + pushes

/-- An atomic instruction (such as `.unreachable`) that can never fall through. -/
def NeverFallthrough (inst : Wasm.Instruction) : Prop :=
  IsEmittedAtomicInstruction inst ∧
  ∀ {α : Type} {fuel : Nat} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {st st' : Wasm.Store α} {l l' : Wasm.Locals},
    Wasm.execOne fuel m st l inst env ≠ .Fallthrough st' l'

/-- Every returning imported host function produces at least `imp.results.length`
values so `vs.take imp.results.length` always has exact length `imp.results.length`. -/
def ImportResultsExact {H : Type} (m : Wasm.Module) (env : Wasm.HostEnv H) : Prop :=
  ∀ {id : Nat} {imp : Wasm.ImportDecl} {fn : Wasm.HostFn H}
    {a a' : Wasm.Store H} {args vs : List Wasm.Value},
    m.imports[id]? = some imp →
    env.funcs[id]? = some fn →
    fn.invoke a args = .Return vs a' →
    imp.results.length ≤ vs.length

mutual

/-- Stack-height typing of a single adapted Talos instruction relative to module `m`,
enclosing function return arity `retArity`, and label reachability flags `labels`. -/
inductive InstOk (m : Wasm.Module) (retArity : Nat) :
    List Bool → Option Nat → Wasm.Instruction → Option Nat → Prop where
  | unreachableCode {labels : List Bool} {inst : Wasm.Instruction} :
      InstOk m retArity labels none inst none
  | atomic {labels : List Bool} {h pops pushes : Nat} {inst : Wasm.Instruction} :
      pops ≤ h →
      AtomicStackEffect inst pops pushes →
      InstOk m retArity labels (some h) inst (some (h - pops + pushes))
  | neverFall {labels : List Bool} {h : Nat} {inst : Wasm.Instruction} :
      NeverFallthrough inst →
      InstOk m retArity labels (some h) inst none
  | callImport {labels : List Bool} {h id : Nat} {imp : Wasm.ImportDecl} :
      m.imports[id]? = some imp →
      imp.params.length ≤ h →
      InstOk m retArity labels (some h) (.call id)
        (some (h - imp.params.length + imp.results.length))
  | callFunc {labels : List Bool} {h id : Nat} {fn : Wasm.Function} :
      m.imports[id]? = none →
      m.funcs[id - m.imports.length]? = some fn →
      fn.numParams ≤ h →
      InstOk m retArity labels (some h) (.call id)
        (some (h - fn.numParams + fn.results.length))
  | block {labels : List Bool} {h : Nat} {canBreak : Bool} {body : Wasm.Program}
      {hBodyOut hOut : Option Nat} :
      ProgOk m retArity (canBreak :: labels) (some h) body hBodyOut →
      (canBreak = true ∨ hBodyOut.isSome = true → hOut = some h) →
      InstOk m retArity labels (some h) (.block 0 0 body) hOut
  | loop {labels : List Bool} {h : Nat} {body : Wasm.Program} {hBodyOut hOut : Option Nat} :
      ProgOk m retArity (true :: labels) (some h) body hBodyOut →
      (hBodyOut.isSome = true → hOut = some h) →
      InstOk m retArity labels (some h) (.loop 0 0 body) hOut
  | iff {labels : List Bool} {h : Nat} {thenBody elseBody : Wasm.Program}
      {hThen hElse hOut : Option Nat} :
      1 ≤ h →
      ProgOk m retArity (false :: labels) (some (h - 1)) thenBody hThen →
      ProgOk m retArity (false :: labels) (some (h - 1)) elseBody hElse →
      (hThen.isSome = true ∨ hElse.isSome = true → hOut = some (h - 1)) →
      InstOk m retArity labels (some h) (.iff 0 0 thenBody elseBody) hOut
  | br {labels : List Bool} {h level : Nat} :
      labels[level]? = some true →
      InstOk m retArity labels (some h) (.br level) none
  | ret {labels : List Bool} {h : Nat} :
      retArity = h →
      InstOk m retArity labels (some h) .ret none

/-- Stack-height typing of an adapted Talos instruction sequence. -/
inductive ProgOk (m : Wasm.Module) (retArity : Nat) :
    List Bool → Option Nat → Wasm.Program → Option Nat → Prop where
  | nil {labels : List Bool} {h : Option Nat} :
      ProgOk m retArity labels h [] h
  | cons {labels : List Bool} {h1 h2 h3 : Option Nat} {inst : Wasm.Instruction}
      {rest : Wasm.Program} :
      InstOk m retArity labels h1 inst h2 →
      ProgOk m retArity labels h2 rest h3 →
      ProgOk m retArity labels h1 (inst :: rest) h3

end

theorem ProgOk.of_unreachable {m : Wasm.Module} {retArity : Nat} {labels : List Bool}
    (prog : Wasm.Program) :
    ProgOk m retArity labels none prog none := by
  induction prog with
  | nil => exact .nil
  | cons inst rest ih => exact .cons .unreachableCode ih

theorem ProgOk.append {m : Wasm.Module} {retArity : Nat} {labels : List Bool}
    {h1 h2 h3 : Option Nat} {p q : Wasm.Program}
    (hp : ProgOk m retArity labels h1 p h2)
    (hq : ProgOk m retArity labels h2 q h3) :
    ProgOk m retArity labels h1 (p ++ q) h3 :=
  match hp with
  | .nil => hq
  | .cons hi hrest => .cons hi (hrest.append hq)

/-- Every defined function in `m` has a stack-height-safe body whose reachable
fallthrough produces exactly `f.results.length` values. -/
def FuncsOk (m : Wasm.Module) : Prop :=
  ∀ f ∈ m.funcs, ∃ hOut,
    ProgOk m f.results.length [] (some 0) f.body hOut ∧
    (∀ h, hOut = some h → f.results.length = h)

/-! ## 2. Control-frame and machine-state invariants and preservation -/

/-- The bottom frame fixes the result count of the entry. Each nested call
checks its own result count and restores the saved caller on return. -/
inductive FramesOk (m : Wasm.Module) (results : Nat) :
    Nat → List Bool → Option Nat → List StructuredWasmFrame → Prop where
  | nil {hOut : Option Nat} :
      (∀ h, hOut = some h → results = h) →
      FramesOk m results results [] hOut []
  | label {retArity : Nat} {outerLabels : List Bool}
      {canBreak : Bool} {hBodyOut hOuterOut : Option Nat}
      {belowStack : List Wasm.Value} {rest : Wasm.Program}
      {frames : List StructuredWasmFrame} :
      (canBreak = true ∨ hBodyOut.isSome = true →
        ProgOk m retArity outerLabels (some belowStack.length) rest hOuterOut) →
      FramesOk m results retArity outerLabels hOuterOut frames →
      FramesOk m results retArity (canBreak :: outerLabels) hBodyOut
        (.label 0 belowStack rest :: frames)
  | loop {retArity : Nat} {outerLabels : List Bool}
      {hBodyOut hOuterOut : Option Nat}
      {belowStack : List Wasm.Value} {body rest : Wasm.Program}
      {frames : List StructuredWasmFrame} :
      ProgOk m retArity (true :: outerLabels) (some belowStack.length) body hBodyOut →
      (hBodyOut.isSome = true →
        ProgOk m retArity outerLabels (some belowStack.length) rest hOuterOut) →
      FramesOk m results retArity outerLabels hOuterOut frames →
      FramesOk m results retArity (true :: outerLabels) hBodyOut
        (.loop 0 0 belowStack body rest :: frames)
  | call {retArity callerRetArity : Nat} {callerLabels : List Bool}
      {hCalleeOut hCallerOut : Option Nat}
      {callerRemainder : List Wasm.Value} {callerLocals : Wasm.Locals}
      {rest : Wasm.Program} {frames : List StructuredWasmFrame} :
      (∀ h, hCalleeOut = some h → retArity = h) →
      ProgOk m callerRetArity callerLabels (some (retArity + callerRemainder.length)) rest hCallerOut →
      FramesOk m results callerRetArity callerLabels hCallerOut frames →
      FramesOk m results retArity [] hCalleeOut
        (.call retArity callerRemainder callerLocals rest :: frames)

/-- Stack-height invariant for an entry expecting `results` values on exit. -/
inductive StateOk {α : Type} (m : Wasm.Module) (results : Nat) : StructuredWasmState α → Prop where
  | running {store : Wasm.Store α} {locals : Wasm.Locals} {prog : Wasm.Program}
      {frames : List StructuredWasmFrame} {retArity : Nat} {labels : List Bool}
      {hOut : Option Nat} :
      ProgOk m retArity labels (some locals.values.length) prog hOut →
      FramesOk m results retArity labels hOut frames →
      StateOk m results ⟨store, .running locals prog, frames⟩
  | breaking {store : Wasm.Store α} {level : Nat} {locals : Wasm.Locals}
      {frames : List StructuredWasmFrame} {retArity : Nat} {labels : List Bool}
      {hOut : Option Nat} :
      labels[level]? = some true →
      FramesOk m results retArity labels hOut frames →
      StateOk m results ⟨store, .breaking level locals, frames⟩
  | returning {store : Wasm.Store α} {values : List Wasm.Value}
      {frames : List StructuredWasmFrame} {retArity : Nat} {labels : List Bool}
      {hOut : Option Nat} :
      retArity = values.length →
      FramesOk m results retArity labels hOut frames →
      StateOk m results ⟨store, .returning values, frames⟩
  | halted {store : Wasm.Store α} {values : List Wasm.Value} :
      results = values.length → StateOk m results ⟨store, .halted values, []⟩

/-- Any well-typed state immediately satisfies `Linking.Supplied`. -/
theorem StateOk.supplied {results : Nat} {α : Type} {m : Wasm.Module} {st : StructuredWasmState α}
    (hOk : StateOk m results st) : Supplied m st := by
  intro s k rest f hCtrl hNotImp hFunc
  cases hOk with
  | running hProg _ =>
      cases hCtrl
      cases hProg with
      | cons hInst _ =>
          cases hInst with
          | atomic _ hEff => exact False.elim hEff.1
          | neverFall hNever => exact False.elim hNever.1
          | callImport hImp _ => rw [hNotImp] at hImp; cases hImp
          | callFunc _ hFound hLe =>
              rw [hFunc] at hFound
              cases hFound
              exact hLe
  | breaking _ _ => cases hCtrl
  | returning _ _ => cases hCtrl
  | halted _ => cases hCtrl

private theorem execOne_importedCall_values_length {H : Type}
    {fuel id : Nat} {m : Wasm.Module} {env : Wasm.HostEnv H}
    {imp : Wasm.ImportDecl} {st st' : Wasm.Store H} {l l' : Wasm.Locals}
    (hImportRes : ImportResultsExact m env)
    (hImp : m.imports[id]? = some imp)
    (hExec : Wasm.execOne fuel m st l (.call id) env = .Fallthrough st' l') :
    l'.values.length = imp.results.length + (l.values.length - imp.params.length) := by
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at hExec; cases hExec
  | succ f =>
      rw [Wasm.execOne.eq_def] at hExec
      dsimp only at hExec
      unfold Wasm.run at hExec
      simp only [hImp] at hExec
      cases hFn : env.funcs[id]? with
      | none => rw [hFn] at hExec; cases hExec
      | some fn =>
          rw [hFn] at hExec
          dsimp only at hExec
          cases hInv : fn.invoke st (l.values.take imp.params.length).reverse with
          | Trap _ _ => rw [hInv] at hExec; cases hExec
          | Throw _ _ _ => rw [hInv] at hExec; cases hExec
          | Return vs nextStore =>
              rw [hInv] at hExec
              cases hExec
              have hLen := hImportRes hImp hFn hInv
              simp [List.length_take, List.length_drop, Nat.min_eq_left hLen]

/-- `StateOk` is preserved by every step of `StructuredWasmStep`. -/
theorem StateOk.step {results : Nat} {H : Type} {m : Wasm.Module} {env : Wasm.HostEnv H}
    (hFuncs : FuncsOk m) (hImportRes : ImportResultsExact m env)
    {s s' : StructuredWasmState H}
    (hOk : StateOk m results s) (hStep : StructuredWasmStep m env s s') :
    StateOk m results s' := by
  cases hStep with
  | atomic hAtomic hExec =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg with
          | cons hInst hRest =>
              cases hInst with
              | atomic hPops hEff =>
                  have hLen := hEff.2 hExec hPops
                  exact .running (hLen ▸ hRest) hFrames
              | neverFall hNever =>
                  exact False.elim (hNever.2 hExec)
              | callImport _ _ => exact False.elim hAtomic
              | callFunc _ _ _ => exact False.elim hAtomic
              | block _ _ => exact False.elim hAtomic
              | loop _ _ => exact False.elim hAtomic
              | iff _ _ _ _ => exact False.elim hAtomic
              | br _ => exact False.elim hAtomic
              | ret _ => exact False.elim hAtomic
  | importedCall hImp hExec =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg with
          | cons hInst hRest =>
              cases hInst with
              | atomic _ hEff => exact False.elim hEff.1
              | neverFall hNever => exact False.elim hNever.1
              | callImport hImp' hParamsLe =>
                  rw [hImp] at hImp'; cases hImp'
                  have hLen := execOne_importedCall_values_length hImportRes hImp hExec
                  exact .running (by rwa [hLen, Nat.add_comm]) hFrames
              | callFunc hNotImp _ _ => rw [hImp] at hNotImp; cases hNotImp
  | enterCall hNotImp hFunc =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg with
          | cons hInst hRest =>
              cases hInst with
              | atomic _ hEff => exact False.elim hEff.1
              | neverFall hNever => exact False.elim hNever.1
              | callImport hImp _ => rw [hNotImp] at hImp; cases hImp
              | callFunc _ hFunc' hParamsLe =>
                  rw [hFunc] at hFunc'; cases hFunc'
                  obtain ⟨hCalleeOut, hBodyOk, hCalleeRet⟩ := hFuncs _ (List.mem_of_getElem? hFunc)
                  refine .running (by simpa [Wasm.Function.toLocals] using hBodyOk)
                    (.call hCalleeRet (by simpa [List.length_drop, Nat.add_comm] using hRest) hFrames)
  | enterBlock =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg with
          | cons hInst hRest =>
              cases hInst with
              | atomic _ hEff => exact False.elim hEff.1
              | neverFall hNever => exact False.elim hNever.1
              | block hBody hOutEq =>
                  refine .running hBody (.label (fun hReach => ?_) hFrames)
                  rw [hOutEq hReach] at hRest
                  simpa using hRest
  | enterLoop =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg with
          | cons hInst hRest =>
              cases hInst with
              | atomic _ hEff => exact False.elim hEff.1
              | neverFall hNever => exact False.elim hNever.1
              | loop hBody hOutEq =>
                  refine .running hBody (.loop (by simpa using hBody) (fun hReach => ?_) hFrames)
                  rw [hOutEq hReach] at hRest
                  simpa using hRest
  | enterIffThen _ =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg with
          | cons hInst hRest =>
              cases hInst with
              | atomic _ hEff => exact False.elim hEff.1
              | neverFall hNever => exact False.elim hNever.1
              | iff _ hThen _ hOutEq =>
                  refine .running (by simpa [List.length_cons, Nat.add_sub_cancel] using hThen)
                    (.label (fun hReach => ?_) hFrames)
                  rcases hReach with hFalse | hSome
                  · cases hFalse
                  · rw [hOutEq (.inl hSome)] at hRest
                    simpa [List.length_cons, Nat.add_sub_cancel] using hRest
  | enterIffElse =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg with
          | cons hInst hRest =>
              cases hInst with
              | atomic _ hEff => exact False.elim hEff.1
              | neverFall hNever => exact False.elim hNever.1
              | iff _ _ hElse hOutEq =>
                  refine .running (by simpa [List.length_cons, Nat.add_sub_cancel] using hElse)
                    (.label (fun hReach => ?_) hFrames)
                  rcases hReach with hFalse | hSome
                  · cases hFalse
                  · rw [hOutEq (.inr hSome)] at hRest
                    simpa [List.length_cons, Nat.add_sub_cancel] using hRest
  | leaveLabel =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg
          cases hFrames with
          | label hRest hOuter =>
              simpa using StateOk.running (hRest (.inr rfl)) hOuter
  | leaveLoop =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg
          cases hFrames with
          | loop _ hRest hOuter =>
              simpa using StateOk.running (hRest rfl) hOuter
  | leaveCall =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg
          cases hFrames with
          | call hRetEq hRest hOuter =>
              have hLe := hRetEq _ rfl
              exact .running (by simpa [List.length_append, List.length_take, Nat.min_eq_left (Nat.le_of_eq hLe)] using hRest) hOuter
  | beginBreak =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg with
          | cons hInst _ =>
              cases hInst with
              | atomic _ hEff => exact False.elim hEff.1
              | neverFall hNever => exact False.elim hNever.1
              | br hLbl => exact .breaking hLbl hFrames
  | breakLabelZero =>
      cases hOk with
      | breaking hLbl hFrames =>
          cases hFrames with
          | label hRest hOuter =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hLbl
              simpa using StateOk.running (hRest (.inl hLbl)) hOuter
  | breakLabelSucc =>
      cases hOk with
      | breaking hLbl hFrames =>
          cases hFrames with
          | label _ hOuter =>
              simp only [List.getElem?_cons_succ] at hLbl
              exact .breaking hLbl hOuter
  | breakLoopZero =>
      cases hOk with
      | breaking _ hFrames =>
          cases hFrames with
          | loop hBody hRest hOuter =>
              simpa using StateOk.running hBody (.loop hBody hRest hOuter)
  | breakLoopSucc =>
      cases hOk with
      | breaking hLbl hFrames =>
          cases hFrames with
          | loop _ _ hOuter =>
              simp only [List.getElem?_cons_succ] at hLbl
              exact .breaking hLbl hOuter
  | beginReturn =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg with
          | cons hInst _ =>
              cases hInst with
              | atomic _ hEff => exact False.elim hEff.1
              | neverFall hNever => exact False.elim hNever.1
              | ret hLe => exact .returning hLe hFrames
  | returnLabel =>
      cases hOk with
      | returning hLe hFrames =>
          cases hFrames with
          | label _ hOuter => exact .returning hLe hOuter
  | returnLoop =>
      cases hOk with
      | returning hLe hFrames =>
          cases hFrames with
          | loop _ _ hOuter => exact .returning hLe hOuter
  | returnCall =>
      cases hOk with
      | returning hLe hFrames =>
          cases hFrames with
          | call _ hRest hOuter =>
              exact .running (by simpa [List.length_append, List.length_take, Nat.min_eq_left (Nat.le_of_eq hLe)] using hRest) hOuter
  | haltFallthrough =>
      cases hOk with
      | running hProg hFrames =>
          cases hProg
          cases hFrames with
          | nil atEnd => exact .halted (atEnd _ rfl)
  | haltReturn =>
      cases hOk with
      | returning eq hFrames =>
          cases hFrames
          exact .halted eq

theorem StateOk.reaches {results : Nat} {H : Type} {m : Wasm.Module} {env : Wasm.HostEnv H}
    (hFuncs : FuncsOk m) (hImportRes : ImportResultsExact m env)
    {start s : StructuredWasmState H}
    (hOk : StateOk m results start) (hReach : FiniteReaches (StructuredWasmStep m env) start s) :
    StateOk m results s := by
  obtain ⟨n, hPath⟩ := hReach
  induction hPath with
  | refl => exact hOk
  | cons hStep _ ih => exact ih (hOk.step hFuncs hImportRes hStep)

theorem StateOk.atTime_targetStep {results : Nat} {H E R : Type} {m : Wasm.Module} {env : Wasm.HostEnv H}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store H → Array E}
    {terminal : Wasm.Store H → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classify : Nat → Wasm.Store H → Behavior E R ExhaustionWitness}
    (hFuncs : FuncsOk m) (hImportRes : ImportResultsExact m env)
    (hEmitted : ∀ {i}, isAtomic i = true → IsEmittedAtomicInstruction i)
    {start : StructuredWasmState H} (hStart : StateOk m results start) :
    ∀ i s,
      atTime (targetStepWithTerminal isAtomic trace terminal classify m env) start i = .inr s →
      StateOk m results s := by
  intro i
  induction i with
  | zero =>
      intro s h
      cases h
      exact hStart
  | succ i ih =>
      intro s h
      rw [atTime_succ] at h
      cases hPrev : atTime (targetStepWithTerminal isAtomic trace terminal classify m env) start i with
      | inl _ => rw [hPrev] at h; cases h
      | inr s0 =>
          rw [hPrev] at h
          have hStep := GenericTargetMachine.targetStepWithTerminal_sound hEmitted h
          exact (ih s0 hPrev).step hFuncs hImportRes hStep

/-! ## 3. `AtomicStackEffect` for all emitted FIR instructions -/

private theorem neverFall_unreachable : NeverFallthrough .unreachable := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h => ?_⟩
  cases fuel <;> simp [Wasm.execOne.eq_def] at h

private theorem atomic_push1_const (v : UInt32) : AtomicStackEffect (.const v) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f => rw [Wasm.execOne.eq_def] at h; cases h; simp

private theorem atomic_push1_constI64 (v : UInt64) : AtomicStackEffect (.constI64 v) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f => rw [Wasm.execOne.eq_def] at h; cases h; simp

private theorem atomic_push1_f32Const (v : UInt32) : AtomicStackEffect (.f32Const v) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f => rw [Wasm.execOne.eq_def] at h; cases h; simp

private theorem atomic_push1_f64Const (v : UInt64) : AtomicStackEffect (.f64Const v) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f => rw [Wasm.execOne.eq_def] at h; cases h; simp

private theorem atomic_push1_localGet (idx : Nat) : AtomicStackEffect (.localGet idx) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; dsimp only at h
      split at h <;> cases h; simp

private theorem atomic_push1_globalGet (idx : Nat) : AtomicStackEffect (.globalGet idx) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; dsimp only at h
      split at h <;> cases h; simp

private theorem atomic_push1_memorySize : AtomicStackEffect .memorySize 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f => rw [Wasm.execOne.eq_def] at h; cases h; simp

private theorem atomic_pop1_localSet (idx : Nat) : AtomicStackEffect (.localSet idx) 1 0 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; dsimp only at h
      cases hv : l.values with
      | nil => rw [hv] at h; cases h
      | cons v vs =>
          rw [hv] at h; dsimp only at h
          split at h <;> cases h; simp

private theorem atomic_pop1_globalSet (idx : Nat) : AtomicStackEffect (.globalSet idx) 1 0 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; dsimp only at h
      cases hv : l.values with
      | nil => rw [hv] at h; cases h
      | cons v vs =>
          rw [hv] at h; dsimp only at h
          split at h <;> cases h; simp

local macro "prove_unary_effect" : tactic => `(tactic| (
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; try dsimp only at h
      cases hv : l.values with
      | nil => rw [hv] at h; cases h
      | cons v vs =>
          rw [hv] at h; try dsimp only at h
          cases v
          all_goals (
            try dsimp only at h
            repeat' split at h
            all_goals cases h
            all_goals (simp; try omega))))

local macro "prove_binary_effect" : tactic => `(tactic| (
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; try dsimp only at h
      cases hv : l.values with
      | nil => rw [hv] at h; cases h
      | cons v1 rest =>
          rw [hv] at h; try dsimp only at h
          cases rest with
          | nil => cases v1 <;> cases h
          | cons v2 vs =>
              cases v1 <;> cases v2
              all_goals (
                try dsimp only at h
                repeat' split at h
                all_goals cases h
                all_goals (simp; try omega))))

local macro "prove_store_effect" : tactic => `(tactic| (
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; try dsimp only at h
      cases hv : l.values with
      | nil => rw [hv] at h; cases h
      | cons v1 rest =>
          rw [hv] at h; try dsimp only at h
          cases rest with
          | nil => cases v1 <;> cases h
          | cons v2 vs =>
              cases v1 <;> cases v2
              all_goals (
                try dsimp only at h
                repeat' split at h
                all_goals cases h
                all_goals (simp; try omega))))

/-! ## 4. Soundness of `FirTalos.instructions` and `FirTalos.adapt` -/

/-- Every reachable escaping branch in `branches` resolves in `aLabels` to a
label depth whose flag in `bLabels` is `true`. -/
def BranchesOk (aLabels : LabelContext) (bLabels : List Bool) (branches : List FVarId) : Prop :=
  ∀ lbl ∈ branches, ∃ d, findLabel? aLabels lbl = some d ∧ bLabels[d]? = some true

private theorem popKinds_len {fn : Name} {stack expected rest : OperandStack}
    (h : popKinds fn stack expected = .ok rest) :
    expected.length ≤ stack.length ∧ rest.length = stack.length - expected.length := by
  unfold popKinds at h
  by_cases hLt : stack.length < expected.length
  · simp [hLt, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  · simp only [hLt, ↓reduceIte, Bind.bind, Except.bind] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨by omega, by simp⟩
    · cases h

private theorem stackMatches_len {actual expected : OperandStack}
    (h : stackMatches actual expected = true) : actual.length = expected.length := by
  unfold stackMatches at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private theorem stackEquivalent_len {left right : OperandStack}
    (h : stackEquivalent left right = true) : left.length = right.length := by
  unfold stackEquivalent at h
  simp only [Bool.and_eq_true] at h
  exact stackMatches_len h.1

private theorem checkUnaryPhysical_ok {ctx : CheckContext} {stack : OperandStack}
    {input : Fir.Wasm.ValueType} {result : AbiKind} {flow : Flow}
    (h : checkUnaryPhysical ctx (some stack) input result = .ok flow) :
    1 ≤ stack.length ∧ flow.fallthrough.map List.length = some (stack.length - 1 + 1) := by
  unfold checkUnaryPhysical at h
  simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind, Functor.map, Except.map] at h
  by_cases hEmp : stack.isEmpty = true
  · simp only [hEmp, ↓reduceIte] at h; cases h
  · have hPos : 1 ≤ stack.length := by
      cases stack with
      | nil => simp at hEmp
      | cons _ _ => simp
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at h
    cases hLast : stack.getLast? with
    | none => rw [hLast] at h; cases h
    | some op =>
        rw [hLast] at h; dsimp only at h
        by_cases hCond : (op.valueType == input) = true
        · simp only [hCond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
          cases h
          refine ⟨hPos, ?_⟩
          simp only [Option.map_some, Option.some.injEq, List.length_append,
            List.length_take, List.length_singleton]
          omega
        · simp only [hCond] at h; cases h

private theorem checkBinaryPhysical_ok {ctx : CheckContext} {stack : OperandStack}
    {input : Fir.Wasm.ValueType} {result : AbiKind} {flow : Flow}
    (h : checkBinaryPhysical ctx (some stack) input result = .ok flow) :
    2 ≤ stack.length ∧ flow.fallthrough.map List.length = some (stack.length - 2 + 1) := by
  unfold checkBinaryPhysical at h
  simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind, Functor.map, Except.map] at h
  by_cases hLt : stack.length < 2
  · simp only [hLt, ↓reduceIte] at h; cases h
  · simp only [hLt, ↓reduceIte] at h
    by_cases hCond : ((stack.drop (stack.length - 2)).all fun x => x.valueType == input) = true
    · simp only [hCond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      cases h
      refine ⟨by omega, ?_⟩
      simp only [Option.map_some, Option.some.injEq, List.length_append,
        List.length_take, List.length_singleton]
      omega
    · simp only [hCond] at h; cases h

private theorem checkLoadPhysical_ok {ctx : CheckContext} {stack : OperandStack}
    {result : AbiKind} {flow : Flow}
    (h : checkLoadPhysical ctx (some stack) result = .ok flow) :
    1 ≤ stack.length ∧ flow.fallthrough.map List.length = some (stack.length - 1 + 1) := by
  unfold checkLoadPhysical at h
  simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind, Functor.map, Except.map] at h
  split at h
  · by_cases hEmp : stack.isEmpty = true
    · simp only [hEmp, ↓reduceIte] at h; cases h
    · have hPos : 1 ≤ stack.length := by
        cases stack with
        | nil => simp at hEmp
        | cons _ _ => simp
      simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at h
      cases hLast : stack.getLast? with
      | none => rw [hLast] at h; cases h
      | some addr =>
          rw [hLast] at h; dsimp only at h
          by_cases hCond : (addr.valueType == Fir.Wasm.ValueType.i32) = true
          · simp only [hCond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
            cases h
            refine ⟨hPos, ?_⟩
            simp only [Option.map_some, Option.some.injEq, List.length_append,
              List.length_take, List.length_singleton]
            omega
          · simp only [hCond] at h; cases h
  · cases h

private theorem checkStorePhysical_ok {ctx : CheckContext} {stack : OperandStack}
    {value : AbiKind} {flow : Flow}
    (h : checkStorePhysical ctx (some stack) value = .ok flow) :
    2 ≤ stack.length ∧ flow.fallthrough.map List.length = some (stack.length - 2 + 0) := by
  unfold checkStorePhysical at h
  simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind, Functor.map, Except.map] at h
  split at h
  · cases hPop : popKinds ctx.function.name stack [.uint32, value] with
    | error _ => rw [hPop] at h; cases h
    | ok rest =>
        rw [hPop] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        cases h
        obtain ⟨hLe, hLen⟩ := popKinds_len hPop
        exact ⟨by simpa using hLe, by simp [hLen]⟩
  · cases h

private theorem checkReinterpret_ok {ctx : CheckContext} {stack : OperandStack}
    {expected : AbiKind} {expectedVt : Fir.Wasm.ValueType} {result : AbiKind}
    {flow : Flow}
    (h : ((do
      let stack? ← (some stack).mapM fun (s : OperandStack) => do
        if s.isEmpty then throw (SymbolicError.stackUnderflow ctx.function.name [expected])
        let remaining := s.take (s.length - 1)
        let some operand := s.getLast? |
          throw (SymbolicError.stackUnderflow ctx.function.name [expected])
        unless operand.valueType == expectedVt do
          throw (SymbolicError.stackMismatch ctx.function.name [expected] [operand])
        return remaining ++ [result]
      return { fallthrough := stack? : Flow }) : Except SymbolicError Flow) = Except.ok flow) :
    1 ≤ stack.length ∧ flow.fallthrough.map List.length = some (stack.length - 1 + 1) := by
  simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind, Functor.map, Except.map] at h
  by_cases hEmp : stack.isEmpty = true
  · simp only [hEmp, ↓reduceIte] at h; cases h
  · have hPos : 1 ≤ stack.length := by
      cases stack with
      | nil => simp at hEmp
      | cons _ _ => simp
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at h
    cases hLast : stack.getLast? with
    | none => rw [hLast] at h; cases h
    | some op =>
        rw [hLast] at h; dsimp only at h
        by_cases hCond : (op.valueType == expectedVt) = true
        · simp only [hCond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
          cases h
          refine ⟨hPos, ?_⟩
          simp only [Option.map_some, Option.some.injEq, List.length_append,
            List.length_take, List.length_singleton]
          omega
        · simp only [hCond] at h; cases h

private theorem adapt_extract {source : Fir.Wasm.Module} {spell : Name → String}
    {target : AdaptedModule} (hAdapt : FirTalos.adapt source spell = .ok target) :
    Fir.Wasm.validateModule source = .ok () ∧
    source.functions.toList.mapM (FirTalos.function source) = .ok target.wasmModule.funcs ∧
    target.wasmModule.imports = source.imports.toList.map FirTalos.importDecl := by
  unfold FirTalos.adapt at hAdapt
  cases hVal : Fir.Wasm.validateModule source with
  | error e => rw [hVal] at hAdapt; simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hAdapt
  | ok u =>
      cases u
      rw [hVal] at hAdapt
      simp only [pure, Except.pure, Bind.bind, Except.bind] at hAdapt
      cases hFns : source.functions.toList.mapM (FirTalos.function source) with
      | error e => rw [hFns] at hAdapt; simp at hAdapt
      | ok fns =>
          rw [hFns] at hAdapt; dsimp only at hAdapt
          split at hAdapt
          · simp only [Except.ok.injEq] at hAdapt
            subst target
            exact ⟨rfl, rfl, rfl⟩
          · simp [throw, throwThe, MonadExceptOf.throw] at hAdapt

private theorem mapM_getElem?_eq_some {α β ε : Type} {f : α → Except ε β}
    {xs : List α} {ys : List β} (hMap : xs.mapM f = .ok ys) :
    ∀ {i : Nat} {x : α}, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys with
  | nil => intro i x hAt; simp at hAt
  | cons a rest ih =>
      simp only [List.mapM_cons, Bind.bind, Except.bind, pure, Except.pure] at hMap
      cases hFa : f a with
      | error e => rw [hFa] at hMap; cases hMap
      | ok b =>
          rw [hFa] at hMap
          cases hRest : rest.mapM f with
          | error e => rw [hRest] at hMap; cases hMap
          | ok bs =>
              rw [hRest] at hMap
              cases hMap
              intro i x hAt
              cases i with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
                  subst x
                  exact ⟨b, rfl, hFa⟩
              | succ i =>
                  simp only [List.getElem?_cons_succ] at hAt ⊢
                  exact ih hRest hAt

private theorem mapM_mem_exists {α β ε : Type} {f : α → Except ε β}
    {xs : List α} {ys : List β} (hMap : xs.mapM f = .ok ys) :
    ∀ {y : β}, y ∈ ys → ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hMap
      subst ys
      intro _ h; cases h
  | cons a rest ih =>
      simp only [List.mapM_cons, Bind.bind, Except.bind, pure, Except.pure] at hMap
      cases hFa : f a with
      | error e => rw [hFa] at hMap; cases hMap
      | ok b =>
          rw [hFa] at hMap
          cases hRest : rest.mapM f with
          | error e => rw [hRest] at hMap; cases hMap
          | ok bs =>
              rw [hRest] at hMap
              cases hMap
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨a, List.mem_cons_self, hFa⟩
              · obtain ⟨x, hx, hFx⟩ := ih hRest hy'
                exact ⟨x, List.mem_cons_of_mem a hx, hFx⟩

private theorem instruction_call_ok {source : Fir.Wasm.Module} {target : AdaptedModule}
    {fn : Fir.Wasm.Function} {ctx : CheckContext} {aLabels : LabelContext}
    {bLabels : List Bool} {stack : OperandStack} {callTarget : CallTarget}
    {flow : Flow} {inst : Wasm.Instruction}
    (hVal : Fir.Wasm.validateModule source = .ok ())
    (hFns : source.functions.toList.mapM (FirTalos.function source) = .ok target.wasmModule.funcs)
    (hImps : target.wasmModule.imports = source.imports.toList.map FirTalos.importDecl)
    (hCtxIdx : ctx.index? = some source.checkIndex)
    (hCheck : checkInstruction ctx (some stack) (.call callTarget) = .ok flow)
    (hInst : FirTalos.instruction source fn aLabels (.call callTarget) = .ok inst) :
    InstOk target.wasmModule fn.results.size bLabels (some stack.length) inst
      (flow.fallthrough.map List.length) := by
  unfold checkInstruction at hCheck
  cases hSig : ctx.callSignature? callTarget with
  | none => rw [hSig] at hCheck; cases hCheck
  | some sig =>
      rw [hSig] at hCheck
      simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
        Functor.map, Except.map] at hCheck
      cases hPop : popKinds ctx.function.name stack sig.params.toList with
      | error e => rw [hPop] at hCheck; cases hCheck
      | ok rem =>
          rw [hPop] at hCheck
          simp only [pure, Except.pure, Except.ok.injEq] at hCheck
          subst flow
          obtain ⟨hParamsLe, hRemLen⟩ := popKinds_len hPop
          simp only [Array.length_toList] at hParamsLe hRemLen
          have hModSig : source.callSignature? callTarget = some sig := by
            unfold CheckContext.callSignature? at hSig
            rw [hCtxIdx] at hSig
            simpa [FirTalos.TailCallRefinement.checkIndex_callSignature?_eq] using hSig
          unfold FirTalos.instruction at hInst
          cases hCallIdx : callIndex? source callTarget with
          | none => rw [hCallIdx] at hInst; cases hInst
          | some id =>
              rw [hCallIdx] at hInst
              simp only [pure, Except.pure, Except.ok.injEq] at hInst
              subst inst
              have hOutLen : (some (rem ++ sig.results.toList)).map List.length =
                  some (stack.length - sig.params.size + sig.results.size) := by
                simp [hRemLen]
              rw [hOutLen]
              rcases FirTalos.TailCallRefinement.callIndex_signature_of_validateModule hVal hCallIdx hModSig with
                ⟨hLt, hImpSig⟩ | ⟨fnIdx, gSym, rfl, hFnAt, hFnSig⟩
              · have hWasmImp : target.wasmModule.imports[id]? =
                    some (FirTalos.importDecl (source.imports[id]'hLt)) := by
                  rw [hImps, List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hLt]
                  rfl
                have hPLen : (FirTalos.importDecl (source.imports[id]'hLt)).params.length =
                    sig.params.size := by
                  simp [FirTalos.importDecl, hImpSig]
                have hRLen : (FirTalos.importDecl (source.imports[id]'hLt)).results.length =
                    sig.results.size := by
                  simp [FirTalos.importDecl, hImpSig]
                rw [← hPLen, ← hRLen]
                exact .callImport hWasmImp (by omega)
              · have hImpLen : target.wasmModule.imports.length = source.imports.size := by
                  rw [hImps]; simp
                have hNotImp : target.wasmModule.imports[source.imports.size + fnIdx]? = none :=
                  List.getElem?_eq_none (by omega)
                have hListAt : source.functions.toList[fnIdx]? = some gSym := by
                  rw [Array.getElem?_toList]; exact hFnAt
                obtain ⟨gWasm, hWasmAt, hAdapted⟩ := mapM_getElem?_eq_some hFns hListAt
                obtain ⟨hP, _, hR⟩ := FirTalos.Correctness.function_preserves_signature hAdapted
                have hPLen : gWasm.numParams = sig.params.size := by
                  simp [Wasm.Function.numParams, hP, ← hFnSig, Fir.Wasm.Function.signature]
                have hRLen : gWasm.results.length = sig.results.size := by
                  simp [hR, ← hFnSig, Fir.Wasm.Function.signature]
                have hSub : source.imports.size + fnIdx - target.wasmModule.imports.length = fnIdx := by
                  omega
                rw [← hPLen, ← hRLen]
                exact .callFunc hNotImp (by rw [hSub]; exact hWasmAt) (by omega)

set_option maxHeartbeats 2400000 in
mutual

private theorem instruction_progOk
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {fn : Fir.Wasm.Function} {ctx : CheckContext}
    (hVal : Fir.Wasm.validateModule source = .ok ())
    (hFns : source.functions.toList.mapM (FirTalos.function source) = .ok target.wasmModule.funcs)
    (hImps : target.wasmModule.imports = source.imports.toList.map FirTalos.importDecl)
    (hCtxMod : ctx.module = source)
    (hCtxFn : ctx.function = fn)
    (hCtxIdx : ctx.index? = some source.checkIndex)
    (aLabels : LabelContext) (bLabels : List Bool)
    (stack? : Option OperandStack) (symInst : Fir.Wasm.Instruction)
    (flow : Flow) (inst : Wasm.Instruction)
    (hCheck : checkInstruction ctx stack? symInst = .ok flow)
    (hInst : FirTalos.instruction source fn aLabels symInst = .ok inst)
    (hBr : BranchesOk aLabels bLabels flow.branches) :
    InstOk target.wasmModule fn.results.size bLabels (stack?.map List.length) inst
      (flow.fallthrough.map List.length) := by
  cases stack? with
  | none =>
      have hNone := checkInstruction_fallthrough_none_of_unreachable ctx symInst flow hCheck
      simp only [Option.map_none, hNone]
      exact .unreachableCode
  | some stack =>
      simp only [Option.map_some]
      cases symInst with
      | i32Const kind v =>
          unfold checkInstruction at hCheck
          split at hCheck
          · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_const v)
          · cases hCheck
      | i64Const kind v =>
          unfold checkInstruction at hCheck
          split at hCheck
          · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_constI64 v)
          · cases hCheck
      | f32Const v =>
          simp only [checkInstruction, pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_f32Const v)
      | f64Const v =>
          simp only [checkInstruction, pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_f64Const v)
      | localGet x =>
          unfold checkInstruction at hCheck
          split at hCheck
          · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
            unfold FirTalos.instruction at hInst; dsimp only at hInst
            cases hIdx : findFVar? (fn.params.toList ++ fn.locals.toList) x with
            | none => rw [hIdx] at hInst; cases hInst
            | some idx =>
                rw [hIdx] at hInst; simp only [pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_localGet idx)
          · cases hCheck
      | localGetObject x =>
          unfold checkInstruction at hCheck
          split at hCheck
          · split at hCheck
            · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
              unfold FirTalos.instruction at hInst; dsimp only at hInst
              cases hIdx : findFVar? (fn.params.toList ++ fn.locals.toList) x with
              | none => rw [hIdx] at hInst; cases hInst
              | some idx =>
                  rw [hIdx] at hInst; simp only [pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                  simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_localGet idx)
            · cases hCheck
          · cases hCheck
      | localSet x =>
          unfold checkInstruction at hCheck
          split at hCheck
          · rename_i kind _
            simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
              Functor.map, Except.map] at hCheck
            cases hPop : popKinds ctx.function.name stack [kind] with
            | error _ => rw [hPop] at hCheck; cases hCheck
            | ok rem =>
                rw [hPop] at hCheck; simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
                obtain ⟨hLe, hLen⟩ := popKinds_len hPop
                unfold FirTalos.instruction at hInst; dsimp only at hInst
                cases hIdx : findFVar? (fn.params.toList ++ fn.locals.toList) x with
                | none => rw [hIdx] at hInst; cases hInst
                | some idx =>
                    rw [hIdx] at hInst; simp only [pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                    simpa [hLen] using InstOk.atomic hLe (atomic_pop1_localSet idx)
          · cases hCheck
      | globalGet idx kind =>
          unfold checkInstruction at hCheck
          split at hCheck
          · split at hCheck
            · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
              simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
              simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_globalGet idx)
            · cases hCheck
          · cases hCheck
      | globalSet idx kind =>
          unfold checkInstruction at hCheck
          split at hCheck
          · split at hCheck
            · simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
                Functor.map, Except.map] at hCheck
              cases hPop : popKinds ctx.function.name stack [kind] with
              | error _ => rw [hPop] at hCheck; cases hCheck
              | ok rem =>
                  rw [hPop] at hCheck; simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
                  obtain ⟨hLe, hLen⟩ := popKinds_len hPop
                  simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                  simpa [hLen] using InstOk.atomic hLe (atomic_pop1_globalSet idx)
            · cases hCheck
          · cases hCheck
      | call callTarget =>
          exact instruction_call_ok hVal hFns hImps hCtxIdx hCheck hInst
      | i32Eq =>
          unfold checkInstruction at hCheck
          simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
            Functor.map, Except.map] at hCheck
          by_cases hLt : stack.length < 2
          · simp only [hLt, ↓reduceIte] at hCheck; cases hCheck
          · simp only [hLt, ↓reduceIte] at hCheck
            cases h0 : (stack.drop (stack.length - 2))[0]? with
            | none => rw [h0] at hCheck; cases hCheck
            | some l0 =>
                rw [h0] at hCheck; dsimp only at hCheck
                cases h1 : (stack.drop (stack.length - 2))[1]? with
                | none => rw [h1] at hCheck; cases hCheck
                | some r0 =>
                    rw [h1] at hCheck; dsimp only at hCheck
                    by_cases hCond :
                        ((l0.valueType == Fir.Wasm.ValueType.i32 &&
                          r0.valueType == Fir.Wasm.ValueType.i32 &&
                          l0.refines r0 && r0.refines l0) = true)
                    · simp only [hCond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCheck
                      subst flow
                      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst
                      subst inst
                      have hEff : AtomicStackEffect .eq 2 1 := by prove_binary_effect
                      have hOutLen :
                          (some (stack.take (stack.length - 2) ++ [AbiKind.uint32])).map List.length =
                          some (stack.length - 2 + 1) := by
                        simp only [Option.map_some, Option.some.injEq, List.length_append,
                          List.length_take, List.length_singleton]
                        omega
                      rw [hOutLen]
                      exact InstOk.atomic (by omega) hEff
                    · simp only [hCond] at hCheck; cases hCheck
      | memorySize =>
          unfold checkInstruction at hCheck
          split at hCheck
          · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            simpa using InstOk.atomic (Nat.zero_le _) atomic_push1_memorySize
          · cases hCheck
      | memoryGrow =>
          unfold checkInstruction at hCheck
          split at hCheck
          · simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
              Functor.map, Except.map] at hCheck
            cases hPop : popKinds ctx.function.name stack [.uint32] with
            | error _ => rw [hPop] at hCheck; cases hCheck
            | ok rem =>
                rw [hPop] at hCheck; simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
                obtain ⟨hLe, hLen⟩ := popKinds_len hPop
                simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                have hEff : AtomicStackEffect .memoryGrow 1 1 := by prove_unary_effect
                simpa [hLen] using InstOk.atomic hLe hEff
          · cases hCheck
      | i32Eqz | i32Clz | i32Ctz | i32Popcnt
      | i64Eqz | i64Clz | i64Ctz | i64Popcnt
      | f32Abs | f32Neg | f32Ceil | f32Floor | f32Trunc | f32Nearest | f32Sqrt
      | f64Abs | f64Neg | f64Ceil | f64Floor | f64Trunc | f64Nearest | f64Sqrt
      | f32ConvertI32S | f32ConvertI32U | f32ConvertI64S | f32ConvertI64U
      | f64ConvertI32S | f64ConvertI32U | f64ConvertI64S | f64ConvertI64U
      | f32DemoteF64 | f64PromoteF32 =>
          simp only [checkInstruction] at hCheck
          obtain ⟨hLe, hOut⟩ := checkUnaryPhysical_ok hCheck
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          rw [hOut]
          refine InstOk.atomic hLe ?_
          prove_unary_effect
      | i32WrapI64 _ | i64ExtendI32S _ | i64ExtendI32U _
      | i32Extend8S _ | i32Extend16S _ | i64Extend8S _ | i64Extend16S _ | i64Extend32S _
      | i32TruncF32S _ | i32TruncF32U _ | i32TruncSatF32S _ | i32TruncSatF32U _
      | i32TruncF64S _ | i32TruncF64U _ | i32TruncSatF64S _ | i32TruncSatF64U _
      | i64TruncF32S _ | i64TruncF32U _ | i64TruncSatF32S _ | i64TruncSatF32U _
      | i64TruncF64S _ | i64TruncF64U _ | i64TruncSatF64S _ | i64TruncSatF64U _ =>
          unfold checkInstruction at hCheck
          split at hCheck
          · obtain ⟨hLe, hOut⟩ := checkUnaryPhysical_ok hCheck
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            rw [hOut]
            refine InstOk.atomic hLe ?_
            prove_unary_effect
          · cases hCheck
      | i32ReinterpretF32 _ | i64ReinterpretF64 _ | f32ReinterpretI32 _ | f64ReinterpretI64 _ =>
          unfold checkInstruction at hCheck
          split at hCheck
          · obtain ⟨hLe, hOut⟩ := checkReinterpret_ok hCheck
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            rw [hOut]
            refine InstOk.atomic hLe ?_
            prove_unary_effect
          · cases hCheck
      | f32Load _ | f64Load _ =>
          simp only [checkInstruction] at hCheck
          obtain ⟨hLe, hOut⟩ := checkLoadPhysical_ok hCheck
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          rw [hOut]
          refine InstOk.atomic hLe ?_
          prove_unary_effect
      | i32Load _ _ | i32Load8S _ _ | i32Load8U _ _ | i32Load16S _ _ | i32Load16U _ _
      | i64Load _ _ | i64Load8S _ _ | i64Load8U _ _ | i64Load16S _ _ | i64Load16U _ _
      | i64Load32S _ _ | i64Load32U _ _ =>
          unfold checkInstruction at hCheck
          split at hCheck
          · obtain ⟨hLe, hOut⟩ := checkLoadPhysical_ok hCheck
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            rw [hOut]
            refine InstOk.atomic hLe ?_
            prove_unary_effect
          · cases hCheck
      | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
      | i32Add | i32Sub | i32Mul | i32DivS | i32DivU | i32RemS | i32RemU
      | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU | i32Rotl | i32Rotr
      | i64Eq | i64Ne | i64LtS | i64LtU | i64GtS | i64GtU | i64LeS | i64LeU | i64GeS | i64GeU
      | i64Add | i64Sub | i64Mul | i64DivS | i64DivU | i64RemS | i64RemU
      | i64And | i64Or | i64Xor | i64Shl | i64ShrS | i64ShrU | i64Rotl | i64Rotr
      | f32Eq | f32Ne | f32Lt | f32Gt | f32Le | f32Ge
      | f32Add | f32Sub | f32Mul | f32Div | f32Min | f32Max | f32Copysign
      | f64Eq | f64Ne | f64Lt | f64Gt | f64Le | f64Ge
      | f64Add | f64Sub | f64Mul | f64Div | f64Min | f64Max | f64Copysign =>
          simp only [checkInstruction] at hCheck
          obtain ⟨hLe, hOut⟩ := checkBinaryPhysical_ok hCheck
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          rw [hOut]
          refine InstOk.atomic hLe ?_
          prove_binary_effect
      | f32Store _ | f64Store _ =>
          simp only [checkInstruction] at hCheck
          obtain ⟨hLe, hOut⟩ := checkStorePhysical_ok hCheck
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          rw [hOut]
          refine InstOk.atomic hLe ?_
          prove_store_effect
      | i32Store8 _ _ | i32Store16 _ _ | i32Store _ _
      | i64Store8 _ _ | i64Store16 _ _ | i64Store32 _ _ | i64Store _ _ =>
          unfold checkInstruction at hCheck
          split at hCheck
          · obtain ⟨hLe, hOut⟩ := checkStorePhysical_ok hCheck
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            rw [hOut]
            refine InstOk.atomic hLe ?_
            prove_store_effect
          · cases hCheck
      | block label body =>
          unfold checkInstruction at hCheck
          simp only [Bind.bind, Except.bind] at hCheck
          cases hBodyCheck : checkInstructions
              { ctx with labels := { fvarId := label, stack? := some stack } :: ctx.labels }
              (some stack) body with
          | error e => rw [hBodyCheck] at hCheck; cases hCheck
          | ok innerFlow =>
              rw [hBodyCheck] at hCheck; dsimp only at hCheck
              unfold FirTalos.instruction at hInst
              simp only [Bind.bind, Except.bind] at hInst
              cases hBodyInst : FirTalos.instructions source fn (some label :: aLabels) body with
              | error e => rw [hBodyInst] at hInst; cases hInst
              | ok bodyProg =>
                  rw [hBodyInst] at hInst
                  simp only [pure, Except.pure, Except.ok.injEq] at hInst
                  subst inst
                  let caught := innerFlow.branches.any (·.name == label.name)
                  have hNormal : ∃ normal : Bool,
                      (normal = true ↔ innerFlow.fallthrough.isSome = true) ∧
                      flow = {
                        fallthrough := if normal || caught then some stack else none
                        branches := innerFlow.branches.filter (·.name != label.name) } := by
                    cases hFall : innerFlow.fallthrough with
                    | none =>
                        simp only [hFall, pure, Except.pure, Except.ok.injEq] at hCheck
                        exact ⟨false, by simp, hCheck.symm⟩
                    | some actual =>
                        simp only [hFall] at hCheck
                        split at hCheck
                        · simp only [pure, Except.pure, Except.ok.injEq] at hCheck
                          exact ⟨true, by simp, hCheck.symm⟩
                        · simp [throw, throwThe, MonadExceptOf.throw] at hCheck
                  obtain ⟨normal, hNormIff, rfl⟩ := hNormal
                  have hInnerBr : BranchesOk (some label :: aLabels) (caught :: bLabels) innerFlow.branches := by
                    intro lbl hMem
                    by_cases hSame : (label.name == lbl.name) = true
                    · refine ⟨0, by simp [findLabel?, hSame], ?_⟩
                      have hCaught : caught = true := by
                        refine List.any_eq_true.mpr ⟨lbl, hMem, ?_⟩
                        have hEq : label.name = lbl.name := beq_iff_eq.mp hSame
                        simp [hEq]
                      simp [hCaught]
                    · have hNe : (lbl.name != label.name) = true := by
                        simp only [bne_iff_ne]
                        intro hEq
                        apply hSame
                        simp [hEq]
                      obtain ⟨d, hFind, hFlag⟩ := hBr lbl (List.mem_filter.mpr ⟨hMem, hNe⟩)
                      refine ⟨d + 1, by simp [findLabel?, hSame, hFind], by simpa using hFlag⟩
                  have hBodyOk := instructions_progOk
                    (ctx := { ctx with labels := { fvarId := label, stack? := some stack } :: ctx.labels })
                    hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                    (some label :: aLabels) (caught :: bLabels) (some stack) body innerFlow bodyProg
                    hBodyCheck hBodyInst hInnerBr
                  refine .block (canBreak := caught) (by simpa using hBodyOk) (fun hReach => ?_)
                  rcases hReach with hC | hF
                  · simp [hC]
                  · have hF' : innerFlow.fallthrough.isSome = true := by
                      cases hFall : innerFlow.fallthrough <;> simp [hFall] at hF ⊢
                    have hN : normal = true := hNormIff.mpr hF'
                    simp [hN]
      | loop label body =>
          unfold checkInstruction at hCheck
          simp only [Bind.bind, Except.bind] at hCheck
          cases hBodyCheck : checkInstructions
              { ctx with labels := { fvarId := label, stack? := some stack } :: ctx.labels }
              (some stack) body with
          | error e => rw [hBodyCheck] at hCheck; cases hCheck
          | ok innerFlow =>
              rw [hBodyCheck] at hCheck; dsimp only at hCheck
              unfold FirTalos.instruction at hInst
              simp only [Bind.bind, Except.bind] at hInst
              cases hBodyInst : FirTalos.instructions source fn (some label :: aLabels) body with
              | error e => rw [hBodyInst] at hInst; cases hInst
              | ok bodyProg =>
                  rw [hBodyInst] at hInst
                  simp only [pure, Except.pure, Except.ok.injEq] at hInst
                  subst inst
                  have hNormal : ∃ normal : Bool,
                      (normal = true ↔ innerFlow.fallthrough.isSome = true) ∧
                      flow = {
                        fallthrough := if normal then some stack else none
                        branches := innerFlow.branches.filter (·.name != label.name) } := by
                    cases hFall : innerFlow.fallthrough with
                    | none =>
                        simp only [hFall, pure, Except.pure, Except.ok.injEq] at hCheck
                        exact ⟨false, by simp, hCheck.symm⟩
                    | some actual =>
                        simp only [hFall] at hCheck
                        split at hCheck
                        · simp only [pure, Except.pure, Except.ok.injEq] at hCheck
                          exact ⟨true, by simp, hCheck.symm⟩
                        · simp [throw, throwThe, MonadExceptOf.throw] at hCheck
                  obtain ⟨normal, hNormIff, rfl⟩ := hNormal
                  have hInnerBr : BranchesOk (some label :: aLabels) (true :: bLabels) innerFlow.branches := by
                    intro lbl hMem
                    by_cases hSame : (label.name == lbl.name) = true
                    · exact ⟨0, by simp [findLabel?, hSame], rfl⟩
                    · have hNe : (lbl.name != label.name) = true := by
                        simp only [bne_iff_ne]
                        intro hEq; apply hSame; simp [hEq]
                      obtain ⟨d, hFind, hFlag⟩ := hBr lbl (List.mem_filter.mpr ⟨hMem, hNe⟩)
                      exact ⟨d + 1, by simp [findLabel?, hSame, hFind], by simpa using hFlag⟩
                  have hBodyOk := instructions_progOk
                    (ctx := { ctx with labels := { fvarId := label, stack? := some stack } :: ctx.labels })
                    hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                    (some label :: aLabels) (true :: bLabels) (some stack) body innerFlow bodyProg
                    hBodyCheck hBodyInst hInnerBr
                  refine .loop (by simpa using hBodyOk) (fun hF => ?_)
                  have hF' : innerFlow.fallthrough.isSome = true := by
                    cases hFall : innerFlow.fallthrough <;> simp [hFall] at hF ⊢
                  have hN : normal = true := hNormIff.mpr hF'
                  simp [hN]
      | ifElse thenBody elseBody =>
          unfold checkInstruction at hCheck
          simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
            Functor.map, Except.map] at hCheck
          cases hPop : popKinds ctx.function.name stack [.uint32] with
          | error e => rw [hPop] at hCheck; cases hCheck
          | ok rem =>
              rw [hPop] at hCheck; dsimp only at hCheck
              obtain ⟨hLe, hRemLen⟩ := popKinds_len hPop
              simp only [List.length_singleton] at hLe hRemLen
              cases hThenCheck : checkInstructions ctx (some rem) thenBody with
              | error e => rw [hThenCheck] at hCheck; cases hCheck
              | ok thenFlow =>
                  rw [hThenCheck] at hCheck; dsimp only at hCheck
                  cases hElseCheck : checkInstructions ctx (some rem) elseBody with
                  | error e => rw [hElseCheck] at hCheck; cases hCheck
                  | ok elseFlow =>
                      rw [hElseCheck] at hCheck; dsimp only at hCheck
                      cases hMerge : mergeFallthrough ctx.function.name
                          thenFlow.fallthrough elseFlow.fallthrough with
                      | error e => rw [hMerge] at hCheck; cases hCheck
                      | ok merged =>
                          rw [hMerge] at hCheck; dsimp only at hCheck
                          have hFlowEq : flow = {
                              fallthrough := merged
                              branches := thenFlow.branches ++ elseFlow.branches } ∧
                              (∀ actual, merged = some actual → actual.length = rem.length) := by
                            cases merged with
                            | none =>
                                simp only [pure, Except.pure, Except.ok.injEq] at hCheck
                                exact ⟨hCheck.symm, fun _ h => by cases h⟩
                            | some actual =>
                                dsimp only at hCheck
                                by_cases hEquiv : stackEquivalent actual rem = true
                                · simp only [hEquiv, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCheck
                                  exact ⟨hCheck.symm, fun a hA => by
                                    cases hA
                                    exact stackEquivalent_len hEquiv⟩
                                · simp only [hEquiv] at hCheck; cases hCheck
                          obtain ⟨rfl, hMergedLen⟩ := hFlowEq
                          unfold FirTalos.instruction at hInst
                          simp only [Bind.bind, Except.bind] at hInst
                          cases hThenInst : FirTalos.instructions source fn (none :: aLabels) thenBody with
                          | error e => rw [hThenInst] at hInst; cases hInst
                          | ok thenProg =>
                              rw [hThenInst] at hInst; dsimp only at hInst
                              cases hElseInst : FirTalos.instructions source fn (none :: aLabels) elseBody with
                              | error e => rw [hElseInst] at hInst; cases hInst
                              | ok elseProg =>
                                  rw [hElseInst] at hInst
                                  simp only [pure, Except.pure, Except.ok.injEq] at hInst
                                  subst inst
                                  have hThenBr : BranchesOk (none :: aLabels) (false :: bLabels) thenFlow.branches := by
                                    intro lbl hMem
                                    obtain ⟨d, hFind, hFlag⟩ := hBr lbl (List.mem_append_left _ hMem)
                                    exact ⟨d + 1, by simp [findLabel?, hFind], by simpa using hFlag⟩
                                  have hElseBr : BranchesOk (none :: aLabels) (false :: bLabels) elseFlow.branches := by
                                    intro lbl hMem
                                    obtain ⟨d, hFind, hFlag⟩ := hBr lbl (List.mem_append_right _ hMem)
                                    exact ⟨d + 1, by simp [findLabel?, hFind], by simpa using hFlag⟩
                                  have hThenOk := instructions_progOk hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                                    (none :: aLabels) (false :: bLabels) (some rem) thenBody thenFlow thenProg
                                    hThenCheck hThenInst hThenBr
                                  have hElseOk := instructions_progOk hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                                    (none :: aLabels) (false :: bLabels) (some rem) elseBody elseFlow elseProg
                                    hElseCheck hElseInst hElseBr
                                  refine .iff hLe (by simpa [hRemLen] using hThenOk)
                                    (by simpa [hRemLen] using hElseOk) (fun hReach => ?_)
                                  have hMergedSome : ∃ actual, merged = some actual := by
                                    unfold mergeFallthrough at hMerge
                                    rcases hReach with hT | hE
                                    · cases hTF : thenFlow.fallthrough with
                                      | none => simp [hTF] at hT
                                      | some ts =>
                                          cases hEF : elseFlow.fallthrough with
                                          | none =>
                                              simp [hTF, hEF, pure, Except.pure] at hMerge
                                              exact ⟨ts, hMerge.symm⟩
                                          | some es =>
                                              simp only [hTF, hEF] at hMerge
                                              split at hMerge
                                              · simp only [pure, Except.pure, Except.ok.injEq] at hMerge
                                                exact ⟨ts, hMerge.symm⟩
                                              · cases hMerge
                                    · cases hEF : elseFlow.fallthrough with
                                      | none => simp [hEF] at hE
                                      | some es =>
                                          cases hTF : thenFlow.fallthrough with
                                          | none =>
                                              simp [hTF, hEF, pure, Except.pure] at hMerge
                                              exact ⟨es, hMerge.symm⟩
                                          | some ts =>
                                              simp only [hTF, hEF] at hMerge
                                              split at hMerge
                                              · simp only [pure, Except.pure, Except.ok.injEq] at hMerge
                                                exact ⟨ts, hMerge.symm⟩
                                              · cases hMerge
                                  obtain ⟨actual, hAct⟩ := hMergedSome
                                  simp [hAct, hMergedLen actual hAct, hRemLen]
      | br label =>
          unfold checkInstruction at hCheck
          cases hLbl : ctx.findLabel? label with
          | none => rw [hLbl] at hCheck; cases hCheck
          | some targetLbl =>
              rw [hLbl] at hCheck; dsimp only at hCheck
              cases hTS : targetLbl.stack? with
              | none => simp only [hTS] at hCheck; cases hCheck
              | some expected =>
                  simp only [hTS] at hCheck
                  split at hCheck
                  · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
                    unfold FirTalos.instruction at hInst
                    cases hFind : findLabel? aLabels label with
                    | none => rw [hFind] at hInst; cases hInst
                    | some d =>
                        rw [hFind] at hInst; simp only [pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                        obtain ⟨d', hFind', hFlag⟩ := hBr label (by simp)
                        rw [hFind] at hFind'; cases hFind'
                        exact .br hFlag
                  · cases hCheck
      | ret =>
          unfold checkInstruction at hCheck
          dsimp only at hCheck
          by_cases hMatch : stackMatches stack ctx.function.results.toList = true
          · simp only [hMatch, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            have hLen := stackMatches_len hMatch
            rw [hCtxFn] at hLen
            exact .ret (by simpa using hLen.symm)
          · simp only [hMatch] at hCheck; cases hCheck
      | unreachable =>
          simp only [checkInstruction, pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          exact .neverFall neverFall_unreachable

private theorem instructions_progOk
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {fn : Fir.Wasm.Function} {ctx : CheckContext}
    (hVal : Fir.Wasm.validateModule source = .ok ())
    (hFns : source.functions.toList.mapM (FirTalos.function source) = .ok target.wasmModule.funcs)
    (hImps : target.wasmModule.imports = source.imports.toList.map FirTalos.importDecl)
    (hCtxMod : ctx.module = source)
    (hCtxFn : ctx.function = fn)
    (hCtxIdx : ctx.index? = some source.checkIndex)
    (aLabels : LabelContext) (bLabels : List Bool)
    (stack? : Option OperandStack) (symBody : List Fir.Wasm.Instruction)
    (flow : Flow) (prog : Wasm.Program)
    (hCheck : checkInstructions ctx stack? symBody = .ok flow)
    (hInsts : FirTalos.instructions source fn aLabels symBody = .ok prog)
    (hBr : BranchesOk aLabels bLabels flow.branches) :
    ProgOk target.wasmModule fn.results.size bLabels (stack?.map List.length) prog
      (flow.fallthrough.map List.length) := by
  cases symBody with
  | nil =>
      simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
      simp only [FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hInsts; subst prog
      exact .nil
  | cons symInst rest =>
      rw [checkInstructions_cons] at hCheck
      simp only [Bind.bind, Except.bind] at hCheck
      cases hFirst : checkInstruction ctx stack? symInst with
      | error e => rw [hFirst] at hCheck; cases hCheck
      | ok f1 =>
          rw [hFirst] at hCheck; dsimp only at hCheck
          cases hTail : checkInstructions ctx f1.fallthrough rest with
          | error e => rw [hTail] at hCheck; cases hCheck
          | ok f2 =>
              rw [hTail] at hCheck; simp only [pure, Except.pure, Except.ok.injEq] at hCheck
              subst flow
              unfold FirTalos.instructions at hInsts
              simp only [Bind.bind, Except.bind] at hInsts
              cases hI1 : FirTalos.instruction source fn aLabels symInst with
              | error e => rw [hI1] at hInsts; cases hInsts
              | ok i1 =>
                  rw [hI1] at hInsts; dsimp only at hInsts
                  cases hI2 : FirTalos.instructions source fn aLabels rest with
                  | error e => rw [hI2] at hInsts; cases hInsts
                  | ok p2 =>
                      rw [hI2] at hInsts; simp only [pure, Except.pure, Except.ok.injEq] at hInsts
                      subst prog
                      have hBr1 : BranchesOk aLabels bLabels f1.branches :=
                        fun lbl hM => hBr lbl (List.mem_append_left _ hM)
                      have hBr2 : BranchesOk aLabels bLabels f2.branches :=
                        fun lbl hM => hBr lbl (List.mem_append_right _ hM)
                      exact .cons
                        (instruction_progOk hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                          aLabels bLabels stack? symInst f1 i1 hFirst hI1 hBr1)
                        (instructions_progOk hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                          aLabels bLabels f1.fallthrough rest f2 p2 hTail hI2 hBr2)

end

private theorem validateFunction_extract {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (hFnVal : validateFunction source fn = .ok ()) :
    ∃ flow,
      checkInstructions (validationContext source.checkIndex source fn) (some []) fn.body = .ok flow ∧
      flow.branches = [] ∧
      ∀ actual, flow.fallthrough = some actual → actual.length = fn.results.size := by
  unfold validateFunction validateFunctionWithIndex at hFnVal
  dsimp only at hFnVal
  split at hFnVal
  · cases hFnVal
  · split at hFnVal
    · cases hFnVal
    · simp only [Bind.bind, Except.bind] at hFnVal
      cases hCheck : checkInstructions (validationContext source.checkIndex source fn) (some []) fn.body with
      | error e => rw [hCheck] at hFnVal; cases hFnVal
      | ok flow =>
          rw [hCheck] at hFnVal; dsimp only at hFnVal
          cases hBr : flow.branches with
          | cons _ _ =>
              simp only [hBr, List.head?_cons] at hFnVal
              cases hFnVal
          | nil =>
              simp only [hBr, List.head?_nil] at hFnVal
              refine ⟨flow, rfl, hBr, fun actual hFall => ?_⟩
              simp only [hFall] at hFnVal
              split at hFnVal
              · rename_i hMatch
                have hLen := stackMatches_len hMatch
                simpa using hLen
              · cases hFnVal

/-- Every function in an adapted module (`FirTalos.adapt source spell = .ok target`)
satisfies `FuncsOk target.wasmModule`. -/
theorem adapted_funcsOk {source : Fir.Wasm.Module} {spell : Name → String}
    {target : AdaptedModule} (hAdapt : FirTalos.adapt source spell = .ok target) :
    FuncsOk target.wasmModule := by
  obtain ⟨hVal, hFns, hImps⟩ := adapt_extract hAdapt
  intro wf hMem
  obtain ⟨fn, hSymMem, hFnAdapt⟩ := mapM_mem_exists hFns hMem
  have hFnVal := validateFunction_ok_of_validateModule source fn hVal hSymMem
  obtain ⟨flow, hCheck, hBranches, hRetEqn⟩ := validateFunction_extract hFnVal
  obtain ⟨_, _, hResEq⟩ := FirTalos.Correctness.function_preserves_signature hFnAdapt
  have hResLen : wf.results.length = fn.results.size := by simp [hResEq]
  unfold FirTalos.function at hFnAdapt
  simp only [Bind.bind, Except.bind] at hFnAdapt
  cases hBodyAdapt : FirTalos.instructions source fn [] fn.body with
  | error e => rw [hBodyAdapt] at hFnAdapt; cases hFnAdapt
  | ok bodyProg =>
      rw [hBodyAdapt] at hFnAdapt
      simp only [pure, Except.pure, Except.ok.injEq] at hFnAdapt
      have hBodyEq : wf.body = bodyProg ++ FirTalos.functionTerminal source fn := by
        rw [← hFnAdapt]
      have hProgOk := instructions_progOk hVal hFns hImps rfl rfl rfl [] [] (some [])
        fn.body flow bodyProg hCheck hBodyAdapt (by rw [hBranches]; intro _ h; cases h)
      dsimp only [validationContext] at hProgOk
      rw [hBodyEq, hResLen]
      cases hFall : flow.fallthrough with
      | none =>
          rw [hFall] at hProgOk
          refine ⟨none, hProgOk.append (.of_unreachable _), fun _ h => by cases h⟩
      | some actual =>
          have hTerm : FirTalos.functionTerminal source fn = [] :=
            FirTalos.TailCallRefinement.functionTerminal_eq_nil_of_fallthrough_some
              hFnVal hCheck (by simp [hFall])
          rw [hTerm, List.append_nil]
          rw [hFall] at hProgOk
          refine ⟨some actual.length, by simpa using hProgOk, fun h hEq => ?_⟩
          cases hEq
          exact (hRetEqn actual hFall).symm

/-! ## 5. Unconditional `ImportResultsExact` for all resolved concrete hosts -/

private theorem runtimeHostResultsExact :
    ∀ {op : RuntimeOp} {fn : Wasm.HostFn Host},
      FirTalos.Concrete.hostFn? op = some fn →
      ∀ {a a' : Wasm.Store Host} {args vs : List Wasm.Value},
        fn.invoke a args = .Return vs a' → fn.results.length ≤ vs.length := by
  intro op fn selected a a' args vs hRet
  cases op with
  | literal value result =>
      cases value with
      | nat value =>
          have hEq : fn = naturalLiteralFn value :=
            (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
          subst hEq
          unfold naturalLiteralFn naturalLiteralStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [naturalLiteralFn]
      | str value =>
          have hEq : fn = stringLiteralFn value :=
            (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
          subst hEq
          unfold stringLiteralFn stringLiteralStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [stringLiteralFn]
      | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
          simp [FirTalos.Concrete.hostFn?] at selected
  | allocCtor info fields result =>
      have hEq : fn = allocCtorFn info fields result := (Option.some.inj selected).symm
      subst hEq
      unfold allocCtorFn allocCtorStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [allocCtorFn]
  | objectProj index result =>
      have hEq : fn = objectProjFn index := (Option.some.inj selected).symm
      subst hEq
      unfold objectProjFn objectProjStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [objectProjFn]
  | usizeProj index =>
      have hEq : fn = usizeProjFn index := (Option.some.inj selected).symm
      subst hEq
      unfold usizeProjFn usizeProjStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [usizeProjFn]
  | scalarProj width offset kind =>
      cases kind with
      | uint8 | uint16 | uint32 | uint64 | float32 | float =>
          have hEq := selectedScalarProjFunction (by simp) selected
          subst hEq
          unfold scalarProjFn scalarProjStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [scalarProjFn]
      | object | tagged | tobject | erased | reuseToken | usize =>
          cases (show (none : Option _) = some fn from selected)
  | cacheSet declaration kind =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have hEq : fn = cacheSetFn declaration kind := selected'.2.symm
      subst hEq
      unfold cacheSetFn cacheSetStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [cacheSetFn]
  | partialApply target arity fixed fields result =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have hEq : fn = partialApplyFn target arity fixed fields result := selected'.2.symm
      subst hEq
      unfold partialApplyFn partialApplyStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [partialApplyFn]
  | closureApply _ _ =>
      simp [FirTalos.Concrete.hostFn?] at selected
  | closureMatches target arity fixed =>
      have hEq : fn = closureMatchesFn target arity fixed := (Option.some.inj selected).symm
      subst hEq
      unfold closureMatchesFn closureMatchesStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      all_goals simp [closureMatchesFn]
  | closureProj target arity fixed index result =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have hEq : fn = closureProjFn target arity fixed index result := selected'.2.symm
      subst hEq
      unfold closureProjFn closureProjStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [closureProjFn]
  | reset count =>
      have hEq : fn = resetFn count := (Option.some.inj selected).symm
      subst hEq
      unfold resetFn resetStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [resetFn]
  | reuse info updateHeader fields result =>
      have hEq : fn = reuseFn info updateHeader fields result := (Option.some.inj selected).symm
      subst hEq
      unfold reuseFn reuseStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [reuseFn]
  | box scalar result =>
      cases scalar with
      | uint8 =>
          have hEq := selectedBoxFunction (kind := .uint8) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | uint16 =>
          have hEq := selectedBoxFunction (kind := .uint16) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | uint32 =>
          have hEq := selectedBoxFunction (kind := .uint32) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | uint64 =>
          have hEq := selectedBoxFunction (kind := .uint64) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | usize =>
          have hEq := selectedBoxFunction (kind := .usize) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | float32 =>
          have hEq := selectedBoxFunction (kind := .float32) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | float =>
          have hEq := selectedBoxFunction (kind := .float) selected; subst hEq
          unfold boxFn boxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [boxFn]
      | object | tagged | tobject | erased | reuseToken =>
          cases (show (none : Option _) = some fn from selected)
  | unbox scalar =>
      cases scalar with
      | uint8 =>
          have hEq := selectedUnboxFunction (kind := .uint8) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | uint16 =>
          have hEq := selectedUnboxFunction (kind := .uint16) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | uint32 =>
          have hEq := selectedUnboxFunction (kind := .uint32) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | uint64 =>
          have hEq := selectedUnboxFunction (kind := .uint64) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | usize =>
          have hEq := selectedUnboxFunction (kind := .usize) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | float32 =>
          have hEq := selectedUnboxFunction (kind := .float32) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | float =>
          have hEq := selectedUnboxFunction (kind := .float) selected; subst hEq
          unfold unboxFn unboxStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [unboxFn]
      | object | tagged | tobject | erased | reuseToken =>
          cases (show (none : Option _) = some fn from selected)
  | isShared =>
      have hEq : fn = isSharedFn := (Option.some.inj selected).symm
      subst hEq
      unfold isSharedFn isSharedStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [isSharedFn]
  | objectSet index fieldKind =>
      have hEq : fn = objectSetFn index fieldKind := (Option.some.inj selected).symm
      subst hEq; simp [objectSetFn]
  | usizeSet index =>
      have hEq : fn = usizeSetFn index := (Option.some.inj selected).symm
      subst hEq; simp [usizeSetFn]
  | scalarSet width offset kind =>
      cases kind with
      | uint8 | uint16 | uint32 | uint64 | float32 | float =>
          have hEq := selectedScalarSetFunction (by simp) selected
          subst hEq; simp [scalarSetFn]
      | object | tagged | tobject | erased | reuseToken | usize =>
          cases (show (none : Option _) = some fn from selected)
  | setTag tag =>
      have hEq : fn = setTagFn tag := (Option.some.inj selected).symm
      subst hEq; simp [setTagFn]
  | inc amount check =>
      have hEq : fn = incrementFn amount check := (Option.some.inj selected).symm
      subst hEq; simp [incrementFn]
  | dec amount check objectFields? =>
      have hEq : fn = decrementFn amount check objectFields? := (Option.some.inj selected).symm
      subst hEq; simp [decrementFn]
  | delete =>
      have hEq : fn = deleteFn := (Option.some.inj selected).symm
      subst hEq; simp [deleteFn]
  | getTag =>
      have hEq : fn = getTagFn := (Option.some.inj selected).symm
      subst hEq
      unfold getTagFn getTagStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [getTagFn]

private theorem runtimeHostResultsExactIn (reuse : FirTalos.Concrete.Hosting) :
    ∀ {op : RuntimeOp} {fn : Wasm.HostFn Host},
      FirTalos.Concrete.hostFnIn? reuse op = some fn →
      ∀ {a a' : Wasm.Store Host} {args vs : List Wasm.Value},
        fn.invoke a args = .Return vs a' → fn.results.length ≤ vs.length := by
  cases reuse with
  | frontier => exact runtimeHostResultsExact
  | lists guard =>
      intro op fn selected a a' args vs hRet
      obtain ⟨f, picked, rfl⟩ := Option.map_eq_some_iff.mp selected
      replace hRet := (Hosting.wrap_returns hRet).2
      simp only [FirTalos.Concrete.reusingFn?, Option.map_eq_some_iff] at picked
      obtain ⟨baseFn, baseSelected, rfl⟩ := picked
      cases hStep : reuseStep? op with
      | none =>
          simp only [hStep] at hRet ⊢
          exact runtimeHostResultsExact baseSelected hRet
      | some invoke =>
          simp only [hStep] at hRet ⊢
          change invoke a args = .Return vs a' at hRet
          change baseFn.results.length ≤ vs.length
          unfold reuseStep? at hStep
          split at hStep
          case h_5 =>
            obtain ⟨bk, hBk, rfl⟩ := Option.map_eq_some_iff.mp hStep
            simp only [boxReuse, allocStep] at hRet
            repeat' split at hRet
            all_goals cases hRet
            simp only [FirTalos.Concrete.hostFn?, hBk, Option.map_some, Option.some.injEq] at baseSelected
            subst baseSelected; simp [boxFn]
          all_goals cases hStep
          · -- naturalLiteralReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected
            simp only [naturalLiteralReuse, allocStep] at hRet
            repeat' split at hRet
            all_goals cases hRet
            simp [naturalLiteralFn]
          · -- stringLiteralReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected
            simp only [stringLiteralReuse, allocStep] at hRet
            repeat' split at hRet
            all_goals cases hRet
            simp [stringLiteralFn]
          · -- allocCtorReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected
            simp only [allocCtorReuse, allocStep] at hRet
            repeat' split at hRet
            all_goals cases hRet
            simp [allocCtorFn]
          · -- partialApplyReuse
            simp only [FirTalos.Concrete.hostFn?, Option.ite_none_right_eq_some,
              Option.some.injEq] at baseSelected
            rcases baseSelected with ⟨_, rfl⟩
            simp only [partialApplyReuse, allocStep] at hRet
            repeat' split at hRet
            all_goals cases hRet
            simp [partialApplyFn]
          · -- decrementReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected; simp [decrementFn]
          · -- deleteReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected; simp [deleteFn]
          · -- closureMatchesReuse
            simp only [FirTalos.Concrete.hostFn?, Option.some.injEq] at baseSelected
            subst baseSelected; simp [closureMatchesFn, (closureMatchesReuse_return hRet).arity]
          · -- closureProjReuse
            simp only [FirTalos.Concrete.hostFn?, Option.ite_none_right_eq_some, Option.some.injEq] at baseSelected
            obtain ⟨_, rfl⟩ := baseSelected
            simp [closureProjFn, (closureProjReuse_return hRet).arity]

private theorem runtimeHost_results_len_eq {reuse : FirTalos.Concrete.Hosting}
    {op : RuntimeOp} {fn : Wasm.HostFn Host}
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some fn) :
    fn.results.length = op.signature.results.size := by
  have hFrontier : ∀ {f : Wasm.HostFn Host},
      FirTalos.Concrete.hostFn? op = some f → f.results.length = op.signature.results.size := by
    intro f hSel
    cases op with
    | literal value result =>
        cases value with
        | nat v =>
            have hEq : f = naturalLiteralFn v :=
              (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using hSel)).symm
            subst hEq; simp [naturalLiteralFn, RuntimeOp.signature]
        | str v =>
            have hEq : f = stringLiteralFn v :=
              (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using hSel)).symm
            subst hEq; simp [stringLiteralFn, RuntimeOp.signature]
        | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
            simp [FirTalos.Concrete.hostFn?] at hSel
    | allocCtor info fields result =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [allocCtorFn, RuntimeOp.signature]
    | objectProj index result =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [objectProjFn, RuntimeOp.signature]
    | usizeProj index =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [usizeProjFn, RuntimeOp.signature]
    | scalarProj width offset kind =>
        cases kind with
        | uint8 | uint16 | uint32 | uint64 | float32 | float =>
            have hEq := selectedScalarProjFunction (by simp) hSel; subst hEq
            simp [scalarProjFn, RuntimeOp.signature]
        | object | tagged | tobject | erased | reuseToken | usize =>
            cases (show (none : Option _) = some f from hSel)
    | cacheSet decl kind =>
        have h' := by simpa [FirTalos.Concrete.hostFn?] using hSel
        have hEq : f = cacheSetFn decl kind := h'.2.symm; subst hEq
        simp [cacheSetFn, RuntimeOp.signature]
    | partialApply target arity fixed fields result =>
        have h' := by simpa [FirTalos.Concrete.hostFn?] using hSel
        have hEq : f = partialApplyFn target arity fixed fields result := h'.2.symm; subst hEq
        simp [partialApplyFn, RuntimeOp.signature]
    | closureApply _ _ => simp [FirTalos.Concrete.hostFn?] at hSel
    | closureMatches target arity fixed =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [closureMatchesFn, RuntimeOp.signature]
    | closureProj target arity fixed index result =>
        have h' := by simpa [FirTalos.Concrete.hostFn?] using hSel
        have hEq : f = closureProjFn target arity fixed index result := h'.2.symm; subst hEq
        simp [closureProjFn, RuntimeOp.signature]
    | reset count =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [resetFn, RuntimeOp.signature]
    | reuse info updateHeader fields result =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [reuseFn, RuntimeOp.signature]
    | box scalar result =>
        cases scalar with
        | uint8 => have hEq := selectedBoxFunction (kind := .uint8) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | uint16 => have hEq := selectedBoxFunction (kind := .uint16) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | uint32 => have hEq := selectedBoxFunction (kind := .uint32) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | uint64 => have hEq := selectedBoxFunction (kind := .uint64) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | usize => have hEq := selectedBoxFunction (kind := .usize) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | float32 => have hEq := selectedBoxFunction (kind := .float32) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | float => have hEq := selectedBoxFunction (kind := .float) hSel; subst hEq; simp [boxFn, RuntimeOp.signature]
        | object | tagged | tobject | erased | reuseToken =>
            cases (show (none : Option _) = some f from hSel)
    | unbox scalar =>
        cases scalar with
        | uint8 => have hEq := selectedUnboxFunction (kind := .uint8) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | uint16 => have hEq := selectedUnboxFunction (kind := .uint16) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | uint32 => have hEq := selectedUnboxFunction (kind := .uint32) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | uint64 => have hEq := selectedUnboxFunction (kind := .uint64) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | usize => have hEq := selectedUnboxFunction (kind := .usize) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | float32 => have hEq := selectedUnboxFunction (kind := .float32) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | float => have hEq := selectedUnboxFunction (kind := .float) hSel; subst hEq; simp [unboxFn, RuntimeOp.signature]
        | object | tagged | tobject | erased | reuseToken =>
            cases (show (none : Option _) = some f from hSel)
    | isShared =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [isSharedFn, RuntimeOp.signature]
    | objectSet index fieldKind =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [objectSetFn, RuntimeOp.signature]
    | usizeSet index =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [usizeSetFn, RuntimeOp.signature]
    | scalarSet width offset kind =>
        cases kind with
        | uint8 | uint16 | uint32 | uint64 | float32 | float =>
            have hEq := selectedScalarSetFunction (by simp) hSel; subst hEq
            simp [scalarSetFn, RuntimeOp.signature]
        | object | tagged | tobject | erased | reuseToken | usize =>
            cases (show (none : Option _) = some f from hSel)
    | setTag tag =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [setTagFn, RuntimeOp.signature]
    | inc amount check =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [incrementFn, RuntimeOp.signature]
    | dec amount check objectFields? =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [decrementFn, RuntimeOp.signature]
    | delete =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [deleteFn, RuntimeOp.signature]
    | getTag =>
        have hEq := (Option.some.inj hSel).symm; subst hEq; simp [getTagFn, RuntimeOp.signature]
  cases reuse with
  | frontier => exact hFrontier selected
  | lists guard =>
      obtain ⟨f, picked, rfl⟩ := Option.map_eq_some_iff.mp selected
      simp only [FirTalos.Concrete.reusingFn?, Option.map_eq_some_iff] at picked
      obtain ⟨baseFn, baseSelected, rfl⟩ := picked
      rw [← hFrontier baseSelected]
      cases reuseStep? op <;> rfl

/-- Every host table produced by `resolveHostsIn reuse source = .ok hosts`
satisfies `ImportResultsExact target.wasmModule hosts.env` unconditionally. -/
theorem resolvedImportResultsExact {reuse : FirTalos.Concrete.Hosting}
    {source : Fir.Wasm.Module} {spell : Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts) :
    ImportResultsExact target.wasmModule hosts.env := by
  obtain ⟨_, _, hImps⟩ := adapt_extract adapted
  intro id imp fn a a' args vs hImp hFn hRet
  have hInSource : id < source.imports.size := by
    have hLt := (List.getElem?_eq_some_iff.mp hImp).1
    rw [hImps] at hLt
    simpa using hLt
  let srcImp := source.imports[id]'hInSource
  have hSrcAt : source.imports[id]? = some srcImp := Array.getElem?_eq_getElem hInSource
  have hImpEq : imp = FirTalos.importDecl srcImp := by
    rw [hImps, List.getElem?_map, Array.getElem?_toList, hSrcAt] at hImp
    exact (Option.some.inj hImp).symm
  subst hImpEq
  obtain ⟨host, hHostAt, _⟩ := FirTalos.Concrete.resolveHosts_import_key_at resolved hSrcAt
  have hFnEq : fn = host.function := by
    have hFn' : some host.function = some fn := by
      simpa [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hHostAt] using hFn
    exact (Option.some.inj hFn').symm
  cases hKey : srcImp.key with
  | runtime op =>
      obtain ⟨selHost, hSelAt, hOpFn, hSigEq⟩ :=
        FirTalos.Concrete.resolveHostsIn_runtime_at resolved hSrcAt hKey
      have hSame : selHost = host := (Option.some.inj (hHostAt.symm.trans hSelAt)).symm
      rw [hSame] at hOpFn
      rw [hFnEq] at hRet
      have hLen := runtimeHostResultsExactIn reuse hOpFn hRet
      have hResLen := runtimeHost_results_len_eq hOpFn
      simpa [FirTalos.importDecl, hSigEq, ← hResLen] using hLen
  | external name =>
      obtain ⟨types, resKind?, selHost, _, hResEq, _, hSelAt, hExtFn⟩ :=
        FirTalos.Concrete.resolveHostsIn_external_at resolved hSrcAt hKey
      have hSame : selHost = host := (Option.some.inj (hHostAt.symm.trans hSelAt)).symm
      rw [hSame] at hExtFn
      rw [hFnEq, hExtFn] at hRet
      cases resKind? with
      | none =>
          simp [FirTalos.importDecl, hResEq]
      | some rk =>
          have hResLen : (FirTalos.importDecl srcImp).results.length = 1 := by
            simp [FirTalos.importDecl, hResEq]
          rw [hResLen]
          unfold externalFn externalStep at hRet
          dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp

/-! ## 6. Top-level `Linking.Supplied` theorems -/

/-- Starting in any function `f ∈ target.wasmModule.funcs` with empty operand stack
(`locals.values = []`) and empty frame stack satisfies `StateOk`. -/
theorem adapted_entry_stateOk {H : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule}
    {f : Wasm.Function} {store : Wasm.Store H} {locals : Wasm.Locals}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hMem : f ∈ target.wasmModule.funcs)
    (hEmpty : locals.values = []) :
    StateOk target.wasmModule f.results.length ⟨store, .running locals f.body, []⟩ := by
  obtain ⟨hOut, hBodyOk, hRetEq⟩ := adapted_funcsOk adapted f hMem
  exact .running (by simpa [hEmpty] using hBodyOk) (.nil hRetEq)

/-- Every state reachable by `StructuredWasmStep` from an entry of an adapted
module satisfies `Linking.Supplied`. -/
theorem supplied_of_adapted_reaches {H : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule} {env : Wasm.HostEnv H}
    {f : Wasm.Function} {store : Wasm.Store H} {locals : Wasm.Locals}
    {s : StructuredWasmState H}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hImportRes : ImportResultsExact target.wasmModule env)
    (hMem : f ∈ target.wasmModule.funcs)
    (hEmpty : locals.values = [])
    (hReach : FiniteReaches (StructuredWasmStep target.wasmModule env)
      ⟨store, .running locals f.body, []⟩ s) :
    Supplied target.wasmModule s :=
  ((adapted_entry_stateOk adapted hMem hEmpty).reaches
    (adapted_funcsOk adapted) hImportRes hReach).supplied

/-- Every state reached at any time `i` by `targetStepWithTerminal` from an entry
of an adapted module satisfies `Linking.Supplied`. -/
theorem supplied_of_adapted_run {H E R : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule} {env : Wasm.HostEnv H}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store H → Array E}
    {terminal : Wasm.Store H → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classify : Nat → Wasm.Store H → Behavior E R ExhaustionWitness}
    {f : Wasm.Function} {store : Wasm.Store H} {locals : Wasm.Locals}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hEmitted : ∀ {i}, isAtomic i = true → IsEmittedAtomicInstruction i)
    (hImportRes : ImportResultsExact target.wasmModule env)
    (hMem : f ∈ target.wasmModule.funcs)
    (hEmpty : locals.values = []) :
    ∀ i s,
      atTime (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule env)
        ⟨store, .running locals f.body, []⟩ i = .inr s →
      Supplied target.wasmModule s :=
  fun i s hAt =>
    ((adapted_entry_stateOk adapted hMem hEmpty).atTime_targetStep
      (adapted_funcsOk adapted) hImportRes hEmitted i s hAt).supplied

/-- Specialized corollary for `StructuredWasmState.functionEntry`. -/
theorem supplied_of_adapted_functionEntry {H E R : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule} {env : Wasm.HostEnv H}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store H → Array E}
    {terminal : Wasm.Store H → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classify : Nat → Wasm.Store H → Behavior E R ExhaustionWitness}
    {f : Wasm.Function} {store : Wasm.Store H} {args : List Wasm.Value}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hEmitted : ∀ {i}, isAtomic i = true → IsEmittedAtomicInstruction i)
    (hImportRes : ImportResultsExact target.wasmModule env)
    (hMem : f ∈ target.wasmModule.funcs) :
    ∀ i s,
      atTime (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule env)
        (StructuredWasmState.functionEntry f store args) i = .inr s →
      Supplied target.wasmModule s :=
  supplied_of_adapted_run adapted hEmitted hImportRes hMem rfl

/-- Direct Count 3b discharge for `Linking.Linked.runs` (`enough`) on the concrete
hosted `returnMachine` starting from `entryFrame store f init`, with ZERO extra
hypotheses beyond `resolveHostsIn reuse art.symbolic = .ok hosts` and
`f ∈ art.adapted.wasmModule.funcs`. -/
theorem supplied_of_hosted_run {reuse : FirTalos.Concrete.Hosting}
    {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {f : Wasm.Function} {store : Wasm.Store Host} {init : TargetInit}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (hMem : f ∈ art.adapted.wasmModule.funcs) :
    ∀ i s,
      atTime (returnMachine cache fallback art.adapted.wasmModule hosts.env)
        (entryFrame store f init) i = .inr s →
      Supplied art.adapted.wasmModule s :=
  supplied_of_adapted_run art.adaptedFromSource
    (fun {i} h => by cases i <;> simp [hostedAtomic] at h <;> trivial)
    (resolvedImportResultsExact art.adaptedFromSource resolved)
    hMem rfl

/-- The entry body's final stack has the declared height even when the
function returns no values. This is the height used by an outer call frame. -/
theorem halted_length_of_hosted_run {reuse : FirTalos.Concrete.Hosting}
    {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {f : Wasm.Function} {store final : Wasm.Store Host} {init : TargetInit}
    {i : Nat} {vs : List Wasm.Value}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (hMem : f ∈ art.adapted.wasmModule.funcs)
    (at_ : atTime (returnMachine cache fallback art.adapted.wasmModule hosts.env)
      (entryFrame store f init) i = .inr ⟨final, .halted vs, []⟩) :
    f.results.length = vs.length := by
  have start := adapted_entry_stateOk (store := store) (locals := entryLocals f init)
    art.adaptedFromSource hMem rfl
  have valid := start.atTime_targetStep (adapted_funcsOk art.adaptedFromSource)
    (resolvedImportResultsExact art.adaptedFromSource resolved)
    (isAtomic := hostedAtomic) (fun {j} h => by cases j <;> simp [hostedAtomic] at h <;> trivial)
    i _ at_
  cases valid with
  | halted eq => exact eq

/-- Starting at a synthetic top-level call `⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩`
(matching `Observer.start`) satisfies `StateOk` whenever `exp` resolves to a
defined function `f` with `f.numParams ≤ args.length`. -/
theorem topCall_stateOk {H : Type} {m : Wasm.Module}
    {exp : Nat} {f : Wasm.Function} {store : Wasm.Store H} {args : List Wasm.Value}
    (hNotImp : m.imports[exp]? = none)
    (hFunc : m.funcs[exp - m.imports.length]? = some f)
    (hArgs : f.numParams ≤ args.length) :
    StateOk m (args.length - f.numParams + f.results.length)
      ⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩ :=
  .running (.cons (.callFunc hNotImp hFunc hArgs) .nil) (.nil (fun _ eq => Option.some.inj eq))

/-- Every state reachable by `StructuredWasmStep` from a synthetic top-level
`.call exp` satisfies `Linking.Supplied`. -/
theorem supplied_of_adapted_topCall_reaches {H : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule} {env : Wasm.HostEnv H}
    {exp : Nat} {f : Wasm.Function} {store : Wasm.Store H} {args : List Wasm.Value}
    {s : StructuredWasmState H}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hImportRes : ImportResultsExact target.wasmModule env)
    (hNotImp : target.wasmModule.imports[exp]? = none)
    (hFunc : target.wasmModule.funcs[exp - target.wasmModule.imports.length]? = some f)
    (hArgs : f.numParams ≤ args.length)
    (hReach : FiniteReaches (StructuredWasmStep target.wasmModule env)
      ⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩ s) :
    Supplied target.wasmModule s :=
  ((topCall_stateOk hNotImp hFunc hArgs).reaches
    (adapted_funcsOk adapted) hImportRes hReach).supplied

/-- Every state reached at any time `i` by `targetStepWithTerminal` from a
synthetic top-level `.call exp` satisfies `Linking.Supplied`. -/
theorem supplied_of_adapted_topCall_run {H E R : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule} {env : Wasm.HostEnv H}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store H → Array E}
    {terminal : Wasm.Store H → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classify : Nat → Wasm.Store H → Behavior E R ExhaustionWitness}
    {exp : Nat} {f : Wasm.Function} {store : Wasm.Store H} {args : List Wasm.Value}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hEmitted : ∀ {i}, isAtomic i = true → IsEmittedAtomicInstruction i)
    (hImportRes : ImportResultsExact target.wasmModule env)
    (hNotImp : target.wasmModule.imports[exp]? = none)
    (hFunc : target.wasmModule.funcs[exp - target.wasmModule.imports.length]? = some f)
    (hArgs : f.numParams ≤ args.length) :
    ∀ i s,
      atTime (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule env)
        ⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩ i = .inr s →
      Supplied target.wasmModule s :=
  fun i s hAt =>
    ((topCall_stateOk hNotImp hFunc hArgs).atTime_targetStep
      (adapted_funcsOk adapted) hImportRes hEmitted i s hAt).supplied

/-- Direct `Linking.Ideal` Count 3b discharge (`enough`) starting from a synthetic
top-level `.call exp` (`⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩`),
matching `Linking.Linked.runs` verbatim. -/
theorem supplied_of_ideal_topCall_run {H E₀ R₀ : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule} {env : Wasm.HostEnv H}
    {p : Ideal H E₀ R₀}
    {exp : Nat} {f : Wasm.Function} {store : Wasm.Store H} {args : List Wasm.Value}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hEmitted : ∀ {i}, p.atomic i = true → IsEmittedAtomicInstruction i)
    (hImportRes : ImportResultsExact target.wasmModule env)
    (hNotImp : target.wasmModule.imports[exp]? = none)
    (hFunc : target.wasmModule.funcs[exp - target.wasmModule.imports.length]? = some f)
    (hArgs : f.numParams ≤ args.length) :
    ∀ i s,
      atTime (p.step target.wasmModule env)
        ⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩ i = .inr s →
      Supplied target.wasmModule s :=
  supplied_of_adapted_topCall_run adapted hEmitted hImportRes hNotImp hFunc hArgs

/-- Direct hosted Count 3b discharge (`enough`) on `returnMachine` starting from
a synthetic top-level `.call exp` (`⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩`),
with ZERO extra hypotheses beyond `resolveHostsIn reuse art.symbolic = .ok hosts`
and the export call typing (`hNotImp`, `hFunc`, `hArgs`). -/
theorem supplied_of_hosted_topCall_run {reuse : FirTalos.Concrete.Hosting}
    {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {exp : Nat} {f : Wasm.Function} {store : Wasm.Store Host} {args : List Wasm.Value}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (hNotImp : art.adapted.wasmModule.imports[exp]? = none)
    (hFunc : art.adapted.wasmModule.funcs[exp - art.adapted.wasmModule.imports.length]? = some f)
    (hArgs : f.numParams ≤ args.length) :
    ∀ i s,
      atTime (returnMachine cache fallback art.adapted.wasmModule hosts.env)
        ⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩ i = .inr s →
      Supplied art.adapted.wasmModule s :=
  supplied_of_adapted_topCall_run art.adaptedFromSource
    (fun {i} h => by cases i <;> simp [hostedAtomic] at h <;> trivial)
    (resolvedImportResultsExact art.adaptedFromSource resolved)
    hNotImp hFunc hArgs

end FirTalos.Linking
