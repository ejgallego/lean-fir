module

public import FirTalos.HostedForward

/-!
# Source read progress

Local reads cannot cause an external refusal or panic. They either
continue or violate a data-shape requirement on the source side.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

/-- Reads whose destination is represented by one local. -/
inductive ReadBinding (d : LCNF.LetDecl .impure) : Prop where
  | object (i x) (rhs : d.value = .oproj i x)
      (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
  | usize (i x) (rhs : d.value = .uproj i x)
  | scalar (i off x) (rhs : d.value = .sproj i off x)
      (kind : ∃ t, ImpureType.ofExpr? d.type = some (.scalar t))
  | unbox (x) (rhs : d.value = .unbox x)
      (kind : ∃ t, ImpureType.ofExpr? d.type = some (.scalar t))
  | shared (x) (rhs : d.value = .isShared x)

namespace ReadSafety

open Spec

private def LocalCheck {α : Type} (x : Exec α) : Prop :=
  ∀ why, x ≠ .error (.failure why)

private theorem chain {α β : Type} {x : Exec α} {f : α → Exec β}
    (a : LocalCheck x) (b : ∀ y, LocalCheck (f y)) : LocalCheck (x >>= f) := by
  cases x with
  | ok y => exact b y
  | error e => intro why eq; cases eq; exact a why rfl

private theorem checkNeed {α : Type} (x : Option α) : LocalCheck (need x) := by
  cases x <;> intro _ eq <;> cases eq

private theorem checkGuard (g : Guard) (b : Bool) : LocalCheck (ensure g b) := by
  cases b <;> intro _ eq <;> cases eq

variable {a : WordSize} (h : Heap a) (v : Value a) (c : Constructor a)
  (slot off : Nat) (ty : ScalarType)

private theorem checkLive (l : Location) : LocalCheck (live h l) := by
  unfold live
  exact chain (checkNeed _) fun _ => chain (checkGuard _ _) fun _ => by intro _ eq; cases eq

private theorem checkCtor : LocalCheck (ctorAt h v) := by
  unfold ctorAt
  refine chain (checkNeed _) fun _ => chain (checkLive _ _) fun _ => ?_
  split <;> intro _ eq <;> cases eq

private theorem checkScalar : LocalCheck (c.read slot off ty) := by
  unfold Constructor.read Constructor.width
  refine chain (chain (checkGuard _ _) (fun _ => by intro _ eq; cases eq)) fun n => ?_
  dsimp only
  refine chain ?_ (fun _ => by intro _ eq; cases eq)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = is
  generalize (0 : Nat) = bits
  induction is generalizing bits with
  | nil => intro _ eq; cases eq
  | cons j js ih =>
    rw [List.forIn_cons]
    cases lookup : c.scalarBytes[off+j]? with
    | none => simp [need, LocalCheck, bind, Except.bind]
    | some b =>
      cases b with
      | none => simp [need, LocalCheck, bind, Except.bind]
      | some b =>
        simp only [need, bind, Except.bind, pure, Except.pure]
        exact ih _

private theorem checkUnbox : LocalCheck (unbox h v ty) := by
  unfold unbox
  repeat' first
    | exact checkLive _ _
    | exact checkGuard _ _
    | refine chain ?_ (fun _ => ?_)
    | split
    | (intro _ eq; cases eq)

private theorem checkContinue (st : State a) (sc : Scope a) (x : FVarId)
    (t : ImpureType) (k : Spec.Code) : LocalCheck (continueLet st sc x t k v) := by
  unfold continueLet checkedValue
  repeat' first
    | exact checkGuard _ _
    | refine chain ?_ (fun _ => ?_)
    | split
    | (intro _ eq; cases eq)

private theorem checkRead {d : LCNF.LetDecl .impure} (kind : ReadBinding d)
    (mod : Spec.Module) (p : ExclusivityPolicy a) (st : State a)
    (sc : Scope a) (tail : Spec.Code) : LocalCheck (evalLet mod p st sc d tail) := by
  unfold evalLet
  cases kind with
  | object i x rhs _ | usize i x rhs | scalar i off x rhs _ | unbox x rhs _ | shared x rhs =>
    simp only [rhs, Scope.get, Constructor.usizeIndex]
    repeat' first
      | exact checkNeed _
      | exact checkGuard _ _
      | exact checkLive _ _
      | exact checkCtor _ _
      | exact checkScalar _ _ _ _
      | exact checkUnbox _ _ _
      | exact checkContinue _ _ _ _ _ _
      | refine chain ?_ (fun _ => ?_)
      | split
      | (intro _ eq; cases eq)

variable {mod : Spec.Module} {entry : Name} {oracle : ExternalOracle .bits32}
  {input : SourceInput}

theorem read_progress (safe : NoLocalFault mod entry oracle input)
    {n : Nat} {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    (atRead : Spec.atTime mod (stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail),[],input.rt⟩)
    (kind : ReadBinding d) :
    ∃ next, evalLet mod (stickyRcPolicy .bits32)
      ⟨.code sc (.let d tail),[],input.rt⟩ sc d tail = .ok next := by
  by_contra failed
  push Not at failed
  have fault : evalLet mod (stickyRcPolicy .bits32) ⟨.code sc (.let d tail),[],input.rt⟩
      sc d tail = .error .invalid := by
    cases eval : evalLet mod (stickyRcPolicy .bits32) ⟨.code sc (.let d tail),[],input.rt⟩
        sc d tail with
    | ok next => exact False.elim (failed next eval)
    | error why =>
      cases why with
      | invalid => rfl
      | failure e => exact False.elim (checkRead kind _ _ _ _ _ e eval)
  have wrong : Spec.atTime mod (stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n+1) = .inl (.goesWrong input.rt.trace) := by
    rw [Spec.atTime, atRead]
    simp [Spec.step, advance, runCode, fault, bind, Except.bind]
  exact safe _ wrong

end ReadSafety

end FirTalos.HostedSteps
