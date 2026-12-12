import FirBlueprint.Targets.UnifiedKnownBox

/-! Follow a single scalar or its box through a basic block. The abstract
count bounds only heap representations. Tagged objects have no RC header.
All facts concern the most recent binding, never an ABI annotation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open private sameType_eq from FirBlueprint.Targets.UnifiedKnownBox

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

inductive Fact where
  | unknown
  | scalar (id : FVarId) (kind : BoxedScalarKind)
  | boxed (id : FVarId) (kind : BoxedScalarKind) (limit : Nat)

inductive BoxAt (rt : RuntimeState) (kind : BoxedScalarKind) (limit : Nat) : Value → Prop where
  | tagged : BoxAt rt kind limit (.object (.tagged word))
  | heap (cell : HeapCell) (scalar : BoxedScalar)
      (found : findCell? rt.heap loc = some cell)
      (live : cell.live = true)
      (stored : cell.object = .boxed ty scalar.semanticValue)
      (same : scalar.kind = kind)
      (small : cell.rc ≤ limit) : BoxAt rt kind limit (.object (.heap loc))

def Holds (rt : RuntimeState) (env : Env) : Fact → Prop
  | .unknown => True
  | .scalar id kind => ∃ s : BoxedScalar, lookup env id = some s.semanticValue ∧ s.kind = kind
  | .boxed id kind limit => ∃ v, lookup env id = some v ∧ BoxAt rt kind limit v

namespace BoxAt

variable {rt rt' : RuntimeState} {kind : BoxedScalarKind} {limit : Nat} {v : Value}

theorem compatible (h : BoxAt rt kind limit v) : SourceUnboxKindCompatible rt kind v := by
  cases h with
  | tagged => exact .tagged
  | heap cell scalar found live stored same _ => exact .heap _ scalar found live stored same

theorem bounded {l c} (h : BoxAt rt kind limit (.object (.heap l)))
    (found : findCell? rt.heap l = some c) : c.rc ≤ limit := by
  cases h with
  | heap _ _ got _ _ _ small =>
    rw [found] at got
    cases got
    exact small

theorem of_box (s : BoxedScalar)
    (ok : box rt s.kind.semanticType s.semanticValue = .ok (rt', v)) :
    BoxAt rt' s.kind 1 v := by
  rw [semanticBox_split] at ok
  split at ok
  · cases ok
    exact .tagged
  · cases ok
    exact .heap (semanticBoxCell s) s (by simp [semanticBoxResult, findCell?]) rfl rfl rfl
      (Nat.le_refl 1)

theorem weaken (h : BoxAt rt kind limit v) (amount : Nat) :
    BoxAt rt kind (limit + amount) v := by
  cases h with
  | tagged => exact .tagged
  | heap cell scalar found live stored same small =>
    exact .heap cell scalar found live stored same (Nat.le_add_right_of_le small)

theorem increase {amount check} (h : BoxAt rt kind limit v)
    (ok : incValue rt v amount check = .ok rt') : BoxAt rt' kind (limit + amount) v := by
  cases h with
  | tagged => exact .tagged
  | @heap l ty cell scalar found live stored same small =>
    have get : getLiveCell rt l = .ok cell := by simp [getLiveCell, found, live]
    simp only [incValue, incLocation, get, Bind.bind, Except.bind] at ok
    split at ok
    · cases ok
      exact .heap cell scalar found live stored same (Nat.le_add_right_of_le small)
    · obtain ⟨mid, step, post, _⟩ := Fir.LeanIR.Impure.setCell_spec_of_find rt l cell
        {cell with rc := cell.rc + amount} found
      rw [step] at ok
      cases ok
      exact .heap _ scalar post live stored same (Nat.add_le_add_right small amount)

end BoxAt

def literalFact (id : FVarId) : LCNF.LitValue → Fact
  | .uint8 _ => .scalar id .uint8
  | .uint16 _ => .scalar id .uint16
  | .uint32 _ => .scalar id .uint32
  | .uint64 _ => .scalar id .uint64
  | .usize _ => .scalar id .usize
  | _ => .unknown

def boxFact (id : FVarId) (ty : Expr) (source : FVarId) : Fact → Fact
  | .scalar x k =>
    if source == x && KnownBox.sameType ty k.semanticType then .boxed id k 1 else .unknown
  | _ => .unknown

def unboxOK (ty : Expr) (source : FVarId) : Fact → Bool
  | .boxed x k _ => source == x && KnownBox.sameType ty k.semanticType
  | _ => false

def checkLet (fact : Fact) (decl : LCNF.LetDecl .impure) : Bool :=
  match decl.value with
  | .unbox source => unboxOK decl.type source fact
  | other => Static.checkValue other

def afterLet (fact : Fact) (decl : LCNF.LetDecl .impure) : Fact :=
  match decl.value with
  | .lit v => literalFact decl.fvarId v
  | .box ty x => boxFact decl.fvarId ty x fact
  | .unbox _ => match fact with
    | .boxed _ k _ => .scalar decl.fvarId k
    | _ => .unknown
  | _ => .unknown

private theorem type_injective {a b : BoxedScalarKind}
    (h : a.semanticType = b.semanticType) : a = b := by
  have names := congrArg Expr.constName! h
  cases a <;> cases b <;> first | rfl | exact absurd names (by decide +kernel)

theorem letGuard {s : MachineState} {fact : Fact} {decl : LCNF.LetDecl .impure}
    (h : Holds s.runtime s.env fact) (ok : checkLet fact decl = true) : LetGuard s decl := by
  unfold checkLet at ok
  unfold LetGuard
  cases val : decl.value <;> try trivial
  case unbox x _ =>
    cases fact <;> simp only [val, unboxOK, Bool.and_eq_true, beq_iff_eq] at ok <;>
      try contradiction
    obtain ⟨rfl, typed⟩ := ok
    obtain ⟨object, found, bound⟩ := h
    intro v got kind eq
    rw [found] at got
    cases got
    cases type_injective ((sameType_eq typed).symm.trans eq)
    exact bound.compatible
  case fap =>
    simp only [val, Static.checkValue, Bool.and_eq_true, bne_iff_ne] at ok
    intro target data values found code operands
    exact ⟨fun eq => False.elim (ok.1 eq), fun eq => False.elim (ok.2 eq)⟩

private theorem literal_holds (id : FVarId) (rt : RuntimeState) (env : Env) (lit : LCNF.LitValue) :
    Holds (literal rt lit).1 (bind env id (literal rt lit).2) (literalFact id lit) := by
  cases lit with
  | uint8 v => exact ⟨.uint8 v, lookup_bind_self .., rfl⟩
  | uint16 v => exact ⟨.uint16 v, lookup_bind_self .., rfl⟩
  | uint32 v => exact ⟨.uint32 v, lookup_bind_self .., rfl⟩
  | uint64 v => exact ⟨.uint64 v, lookup_bind_self .., rfl⟩
  | usize v => exact ⟨.usize v, lookup_bind_self .., rfl⟩
  | _ => trivial

def Continues (rt : RuntimeState) (env : Env) (id : FVarId) (fact : Fact) : LetAction → Prop
  | .value v => Holds rt (bind env id v) fact
  | _ => fact = .unknown

private theorem forget (rt env id action) : Continues rt env id .unknown action := by
  cases action <;> trivial

theorem binding {s : MachineState} {fact : Fact} {decl : LCNF.LetDecl .impure} {rt action}
    (h : Holds s.runtime s.env fact) (ok : checkLet fact decl = true)
    (step : evalLetValue s decl = .ok (rt, action)) :
    Continues rt s.env decl.fvarId (afterLet fact decl) action := by
  unfold checkLet at ok
  unfold evalLetValue at step
  unfold afterLet
  cases val : decl.value <;> try exact forget ..
  case lit lit =>
    simp only [val, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
    exact literal_holds _ _ _ _
  case box ty x _ =>
    cases fact <;> try exact forget ..
    rename_i y k
    simp only [boxFact]
    split
    · rename_i passed
      simp only [Bool.and_eq_true, beq_iff_eq] at passed
      obtain ⟨rfl, typed⟩ := passed
      obtain ⟨scalar, found, rfl⟩ := h
      simp only [val, lookupValue, found, sameType_eq typed, Bind.bind, Except.bind] at step
      cases boxed : box s.runtime scalar.kind.semanticType scalar.semanticValue with
      | error => simp [boxed] at step
      | ok result =>
        obtain ⟨next, object⟩ := result
        simp only [boxed, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl⟩ := step
        exact ⟨object, lookup_bind_self .., BoxAt.of_box scalar boxed⟩
    · exact forget ..
  case unbox x _ =>
    cases fact <;> try exact forget ..
    simp only [val, unboxOK, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, typed⟩ := ok
    obtain ⟨object, found, bound⟩ := h
    simp only [val, lookupValue, found, sameType_eq typed, Bind.bind, Except.bind] at step
    rename_i k limit
    cases unboxed : unbox s.runtime k.semanticType object with
    | error => simp [unboxed] at step
    | ok value =>
      simp only [unboxed, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      obtain ⟨scalar, rfl, same⟩ := (unboxCompatible_iff unboxed).mp bound.compatible
      exact ⟨scalar, lookup_bind_self .., same⟩


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow
