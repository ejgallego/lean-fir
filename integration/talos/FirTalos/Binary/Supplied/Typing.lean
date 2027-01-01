module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.LinkedRuns
public import FirTalos.HostedModel
public import FirTalos.HostedRuntimeLaws
public import FirTalos.TailCallRefinementSim
import all Fir.Wasm.Validate

/-! Stack-height typing of adapted programs, and its preservation by steps. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.HostedRuntimeLaws

open private validateFunctionWithIndex from Fir.Wasm.Validate
open Fir.Wasm (checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical)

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

end FirTalos.Linking
