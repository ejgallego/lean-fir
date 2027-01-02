module

public import Fir.Wasm.ValidateLaws
public import FirTalos.Binary.ExternalWordHandled
public import FirTalos.Binary.LinkerFixedWidth
public import FirTalos.Binary.ExternalArgumentBounds
import all Fir.Wasm.Emit.ResidentUSize
import all Fir.Wasm.Emit.ResidentFixedWidth

/-!
# Scalar primitive signatures from emitted helpers

The operation table and the emitter compute their signatures independently.
For the full-width declarations, recover the typed primitive directly from
the emitted parameter and result kinds.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords

open Lean (Name)
open Fir.LeanIR Fir.Compiler.Primitives Fir.Wasm
open FirTalos.Binary.LinkerFixedWidth

private theorem read8 : Reads UInt8 .uint8 := by
  intro v h
  cases v <;> first | contradiction | exact ⟨_, rfl⟩
private theorem read16 : Reads UInt16 .uint16 := by
  intro v h
  cases v <;> first | contradiction | exact ⟨_, rfl⟩
private theorem read32 : Reads UInt32 .uint32 := by
  intro v h
  cases v <;> first | contradiction | exact ⟨_, rfl⟩
private theorem read64 : Reads UInt64 .uint64 := by
  intro v h
  cases v <;> first | contradiction | exact ⟨_, rfl⟩
private theorem readWord : Reads Word .usize := by
  intro v h
  cases v <;> first | contradiction | exact ⟨_, rfl⟩

private theorem give8 : Gives UInt8 .uint8 := fun _ => ⟨_, rfl, rfl⟩
private theorem give16 : Gives UInt16 .uint16 := fun _ => ⟨_, rfl, rfl⟩
private theorem give32 : Gives UInt32 .uint32 := fun _ => ⟨_, rfl, rfl⟩
private theorem give64 : Gives UInt64 .uint64 := fun _ => ⟨_, rfl, rfl⟩
private theorem giveWord : Gives Word .usize := fun _ => ⟨_, rfl, rfl⟩
private theorem giveBool : Gives Bool .uint8 := fun _ => ⟨_, rfl, rfl⟩

def kind (t : ScalarType) := impureTypeToAbiKind? (.scalar t)

def ImplementsRow (n : Name) (f : Function) : Prop :=
  ∃ ts r, WordRow n ts r ∧ f.params.toList.map (fun p => some p.2) = ts.map kind ∧
    f.results.toList.map some = [kind r]

/-- Pure fixed-width declarations that have scalar inputs and a scalar result.
The exact excluded declarations are UInt8.toBitVec (object result), UInt8.toNat,
and UInt16.toNat (boxed Nat results). All other pure fixed-width declarations,
including the previous full-width rows, are supported. -/
def SupportedWidth (n : Name) : Prop :=
  PureFixedWidthExt n ∧ n ≠ `UInt8.toBitVec ∧ n ≠ `UInt8.toNat ∧ n ≠ `UInt16.toNat

private def MatchesRow (n : Name) : Prop :=
  SupportedWidth n → ∀ f, emittedHelper n = some f → ImplementsRow n f

private theorem matched {n : Name} {ts : List ScalarType} {r : ScalarType} {g : Function}
    (row : WordRow n ts r) (made : emittedHelper n = some g)
    (params : g.params.toList.map (fun p => some p.2) = ts.map kind)
    (results : g.results.toList.map some = [kind r]) : MatchesRow n := by
  intro _ f eq
  cases made.symm.trans eq
  exact ⟨ts, r, row, params, results⟩

set_option maxHeartbeats 1800000 in
theorem emitted_row {n : Name} (supported : SupportedWidth n)
    {f : Function} (made : emittedHelper n = some f) : ImplementsRow n f := by
  have rows : MatchesRow n := by
    apply pureFixedWidthExt_cases (P := MatchesRow) supported.1
    all_goals try (intro h; exact absurd h.2.1 (by decide_names))
    all_goals try (intro h; exact absurd h.2.2.1 (by decide_names))
    all_goals try (intro h; exact absurd h.2.2.2 (by decide_names))
    · exact matched (.unary UInt8.toUInt32 rfl read8 give32) rfl rfl rfl
    · exact matched (.unary UInt8.toUInt64 rfl read8 give64) rfl rfl rfl
    · exact matched (.unary (fun x : UInt8 => (x.toBitVec.setWidth 32 : Word)) rfl read8 giveWord) rfl rfl rfl
    · exact matched (.binary (fun x y : UInt8 => decide (x = y)) rfl read8 read8 giveBool) rfl rfl rfl
    · exact matched (.binary (fun x y : UInt8 => decide (x < y)) rfl read8 read8 giveBool) rfl rfl rfl
    · exact matched (.binary (fun x y : UInt8 => decide (x ≤ y)) rfl read8 read8 giveBool) rfl rfl rfl
    · exact matched (.binary UInt8.shiftRight rfl read8 read8 give8) rfl rfl rfl
    · exact matched (.binary UInt8.land rfl read8 read8 give8) rfl rfl rfl
    · exact matched (.binary UInt8.lor rfl read8 read8 give8) rfl rfl rfl
    · exact matched (.binary UInt16.shiftRight rfl read16 read16 give16) rfl rfl rfl
    · exact matched (.unary UInt16.toUInt8 rfl read16 give8) rfl rfl rfl
    · exact matched (.unary UInt16.toUInt32 rfl read16 give32) rfl rfl rfl
    · exact matched (.unary UInt16.toUInt64 rfl read16 give64) rfl rfl rfl
    · exact matched (.binary (fun x y : UInt16 => decide (x < y)) rfl read16 read16 giveBool) rfl rfl rfl
    · exact matched (.binary UInt16.land rfl read16 read16 give16) rfl rfl rfl
    · exact matched (.binary UInt16.xor rfl read16 read16 give16) rfl rfl rfl
    · exact matched (.binary UInt16.shiftLeft rfl read16 read16 give16) rfl rfl rfl
    · exact matched (.binary UInt16.lor rfl read16 read16 give16) rfl rfl rfl
    · exact matched (.unary UInt32.toUInt8 rfl read32 give8) rfl rfl rfl
    · exact matched (.unary UInt32.toUInt16 rfl read32 give16) rfl rfl rfl
    · exact matched (.unary UInt32.toUInt64 rfl read32 give64) rfl rfl rfl
    · exact matched (.unary (fun x : UInt32 => (x.toBitVec : Word)) rfl read32 giveWord) rfl rfl rfl
    · exact matched (.binary UInt32.add rfl read32 read32 give32) rfl rfl rfl
    · exact matched (.binary UInt32.sub rfl read32 read32 give32) rfl rfl rfl
    · exact matched (.binary UInt32.land rfl read32 read32 give32) rfl rfl rfl
    · exact matched (.binary UInt32.xor rfl read32 read32 give32) rfl rfl rfl
    · exact matched (.binary UInt32.shiftRight rfl read32 read32 give32) rfl rfl rfl
    · exact matched (.binary (fun x y : UInt32 => decide (x < y)) rfl read32 read32 giveBool) rfl rfl rfl
    · exact matched (.binary (fun x y : UInt32 => decide (x ≤ y)) rfl read32 read32 giveBool) rfl rfl rfl
    · exact matched (.binary UInt32.shiftLeft rfl read32 read32 give32) rfl rfl rfl
    · exact matched (.binary UInt32.lor rfl read32 read32 give32) rfl rfl rfl
    · exact matched (.binary UInt32.mul rfl read32 read32 give32) rfl rfl rfl
    · exact matched (.unary UInt64.toUInt8 rfl read64 give8) rfl rfl rfl
    · exact matched (.unary UInt64.toUInt16 rfl read64 give16) rfl rfl rfl
    · exact matched (.unary (fun x : UInt64 => (x.toBitVec.setWidth 32 : Word)) rfl read64 giveWord) rfl rfl rfl
    · exact matched (.binary UInt64.shiftLeft rfl read64 read64 give64) rfl rfl rfl
    · exact matched (.binary UInt64.shiftRight rfl read64 read64 give64) rfl rfl rfl
    · exact matched (.binary (fun x y : UInt64 => decide (x = y)) rfl read64 read64 giveBool) rfl rfl rfl
    · exact matched (.binary UInt64.add rfl read64 read64 give64) rfl rfl rfl
    · exact matched (.binary UInt64.sub rfl read64 read64 give64) rfl rfl rfl
    · exact matched (.binary UInt64.land rfl read64 read64 give64) rfl rfl rfl
    · exact matched (.binary UInt64.lor rfl read64 read64 give64) rfl rfl rfl
    · exact matched (.binary UInt64.xor rfl read64 read64 give64) rfl rfl rfl
    · exact matched (.unary UInt64.complement rfl read64 give64) rfl rfl rfl
    · exact matched (.binary (fun x y : UInt64 => decide (x < y)) rfl read64 read64 giveBool) rfl rfl rfl
    · exact matched (.binary UInt64.mul rfl read64 read64 give64) rfl rfl rfl
    · exact matched (.binary UInt64.mod rfl read64 read64 give64) rfl rfl rfl
    · exact matched (.binary (fun x y : Word => decide (x < y)) rfl readWord readWord giveBool) rfl rfl rfl
    · exact matched (.binary (fun x y : Word => x + y) rfl readWord readWord giveWord) rfl rfl rfl
    · exact matched (.binary (fun x y : Word => x - y) rfl readWord readWord giveWord) rfl rfl rfl
    · exact matched (.unary (fun x : Word => UInt32.ofBitVec x) rfl readWord give32) rfl rfl rfl
    · exact matched (.binary (fun x y : Word => x &&& y) rfl readWord readWord giveWord) rfl rfl rfl
    · exact matched (.binary (fun x y : Word => x <<< (y % 32#32)) rfl readWord readWord giveWord) rfl rfl rfl
    · exact matched (.binary (fun x y : Word => decide (x ≤ y)) rfl readWord readWord giveBool) rfl rfl rfl
    · exact matched (.binary (fun x y : Word => decide (x = y)) rfl readWord readWord giveBool) rfl rfl rfl
    · exact matched (.unary (fun x : Word => ~~~x) rfl readWord giveWord) rfl rfl rfl
    · exact matched (.binary (fun x y : Word => x >>> (y % 32#32)) rfl readWord readWord giveWord) rfl rfl rfl
    · exact matched (.binary (fun x y : Word => x % y) rfl readWord readWord giveWord) rfl rfl rfl
  exact rows supported f made


/-- Compare a source declaration with the parameter and result lanes of the
actual resident function. This is independent of the run and the heap. -/
def DeclSignature (d : Spec.Decl) (f : Function) : Prop :=
  d.params.toList.map (fun p => (ImpureType.ofExpr? p.type).bind impureTypeToAbiKind?) =
      f.params.toList.map (fun p => some p.2) ∧
    [(ImpureType.ofExpr? d.type).bind impureTypeToAbiKind?] = f.results.toList.map some

private theorem tag_eq {x : Option ImpureType} {t : ScalarType}
    (eq : x.bind impureTypeToAbiKind? = kind t) : x = some (.scalar t) := by
  cases x with
  | none => cases t <;> simp [kind, impureTypeToAbiKind?] at eq
  | some x =>
    cases x with
    | scalar u => cases u <;> cases t <;> first | rfl | simp [kind, impureTypeToAbiKind?] at eq
    | _ => cases t <;> simp [kind, impureTypeToAbiKind?] at eq

private theorem tags_eq {ps : List Spec.Param} {ts : List ScalarType}
    (eq : ps.map (fun p => (ImpureType.ofExpr? p.type).bind impureTypeToAbiKind?) =
      ts.map kind) :
    ps.map (fun p => ImpureType.ofExpr? p.type) = ts.map (fun t => some (.scalar t)) := by
  induction ps generalizing ts with
  | nil => cases ts <;> first | rfl | contradiction
  | cons p ps ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨one, more⟩ := List.cons.inj eq
      exact congrArg₂ List.cons (tag_eq one) (ih more)

theorem DeclSignature.row {n : Name} {f : Function} {d : Spec.Decl}
    (sig : DeclSignature d f) (supported : SupportedWidth n)
    (made : emittedHelper n = some f) :
    ∃ ts r, WordRow n ts r ∧
      d.params.toList.map (fun p => ImpureType.ofExpr? p.type) =
        ts.map (fun t => some (.scalar t)) ∧
      ImpureType.ofExpr? d.type = some (.scalar r) := by
  obtain ⟨ts, r, row, ps, result⟩ := emitted_row supported made
  exact ⟨ts, r, row, tags_eq (sig.1.trans ps), tag_eq (List.cons.inj (sig.2.trans result)).1⟩

/-- The imported names and scalar tags on actual source declarations. -/
def TypedWords (m : Spec.Module) : Prop :=
  ∀ n d, m.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    SupportedWidth n ∧ Spec.isPanicCore n attr = false ∧
      ∀ f, emittedHelper n = some f → DeclSignature d f

theorem TypedWords.declarations {m : Spec.Module} (typed : TypedWords m) :
    WordDeclarations m := by
  intro n d found attr ext
  obtain ⟨full, ordinary, sig⟩ := typed n d found attr ext
  obtain ⟨f, made⟩ := Option.isSome_iff_exists.mp (emittedHelper_isSome full.1)
  exact ⟨ordinary, (sig f made).row full made⟩

end FirTalos.Binary.ExternalWords
