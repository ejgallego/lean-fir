module

public import FirTalos.Binary.ClosurePending
public import FirTalos.Binary.ClosureMatchWalk
import all FirTalos.Binary.ClosureAppState
import all FirTalos.Binary.ClosureMatchWalk

/-! Entering and advancing an application change just its two globals in
the store obtained after accounting for the heap effects. -/

@[expose] public section
set_option autoImplicit false
namespace FirTalos.Linking.Joint
open Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Binary.BinaryModel
open Fir.Wasm.Emit.ResidentRuntime (projectedCaptureCount)
open private nextClosureGlobals_getElem?_ne from FirTalos.Binary.ClosureAppState
open private projectedCaptures_eq_projectedCaptureCount projectedCaptures_le_size
  from FirTalos.Binary.ClosureMatchWalk

variable {T : Table} {sm : Fir.Wasm.Module} {g obj rem : Nat}
  {R : Store Host → Store Unit → Prop} {a a' : Store Host} {b b' : Store Unit}

/-- The state required by both modes of the joint closure entry. -/
def AppState (sm : Fir.Wasm.Module) (T : Table) (g obj rem : Nat)
    (R : Store Host → Store Unit → Prop) (a : Store Host) (b : Store Unit) : Prop :=
  R a b ∧ (Idle T g obj rem a b ∨ (CellsApart T g obj rem a b ∧ Pending sm obj rem a b))

/-- The frame for the two globals supplied by the joint entry. -/
def SetApplication (T : Table) (g obj rem : Nat) (R : Store Host → Store Unit → Prop) : Prop :=
  ∀ {a b} app left globals, R a b → CellsApart T g obj rem a b →
    globals.length = b.globals.globals.length →
    (∀ x, x ≠ obj → x ≠ rem → globals[x]? = b.globals.globals[x]?) →
    R { a with host := { a.host with closureApplication? := app, closureRemaining := left } }
      { b with globals := { globals := globals } }

theorem CellsApart.change (parts : CellsApart T g obj rem a b)
    (prog : a'.globals = a.globals) (len : b'.globals.globals.length = b.globals.globals.length) :
    CellsApart T g obj rem a' b' :=
  ⟨len ▸ parts.objIn, len ▸ parts.remIn, parts.objFront, parts.remFront, parts.distinct,
    fun i live lt => parts.program i live (by rw [← prog]; exact lt)⟩

theorem projectedCount_word {kinds : Array Fir.Wasm.AbiKind} {hdr : Header}
    (size : kinds.size = hdr.aux2.toNat) :
    (UInt32.ofNat (projectedCaptureCount kinds)).toNat =
      projectedCaptures kinds := by
  rw [← projectedCaptures_eq_projectedCaptureCount]
  exact UInt32.toNat_ofNat_of_lt' ((projectedCaptures_le_size _).trans_lt
    (size ▸ hdr.aux2.toNat_lt))

theorem SetApplication.start {bits count : UInt32} {app : ClosureApplication} {left : Nat}
    (update : SetApplication T g obj rem R) (rel : R a b) (parts : CellsApart T g obj rem a b)
    (num : count.toNat = left) (word : app.object = Word32.ofUInt32 bits)
    (live : count ≠ 0 → ∃ hdr, app.captureKinds.size = hdr.aux2.toNat ∧
        ClosureRegion a.host.runtime.heap app.object hdr) :
    AppState sm T g obj rem R
      { a with host := { a.host with closureApplication? := some app, closureRemaining := left } }
      (if count == 0 then
        { b with globals := { globals := (b.globals.globals.set obj (.i32 0)).set rem (.i32 0) } }
      else
        { b with globals := { globals := (b.globals.globals.set obj (.i32 bits)).set rem (.i32 count) } }) := by
  have advance := fun (x y : UInt32) =>
    update (some app) left ((b.globals.globals.set obj (.i32 x)).set rem (.i32 y)) rel parts
      (by simp) (fun i ho hr => by rw [List.getElem?_set_ne hr.symm, List.getElem?_set_ne ho.symm])
  split
  · next zero =>
    have eq := beq_iff_eq.mp zero
    refine ⟨advance 0 0, .inl ⟨parts.change rfl (by simp), ?_, ?_⟩⟩
    · change left = 0
      rw [← num, eq]; rfl
    · exact (List.getElem?_set_ne parts.distinct.symm).trans (List.getElem?_set_self parts.objIn)
  · next nz =>
    have ne : count ≠ 0 := fun h => nz (by simp [h])
    obtain ⟨hdr, size, region⟩ := live ne
    exact ⟨advance bits count, .inr ⟨parts.change rfl (by simp), app, bits, count, hdr, rfl,
      (List.getElem?_set_ne parts.distinct.symm).trans (List.getElem?_set_self parts.objIn),
      List.getElem?_set_self (by simpa using parts.remIn), ne, num, word, size, region⟩⟩

theorem SetApplication.project {count : UInt32} {left : Nat}
    (update : SetApplication T g obj rem R) (rel : R a b) (parts : CellsApart T g obj rem a b)
    (num : (count - 1).toNat = left)
    (live : count - 1 ≠ 0 → ∃ (app : ClosureApplication) (bits : UInt32) (hdr : Header),
      a.host.closureApplication? = some app ∧ b.globals.globals[obj]? = some (.i32 bits) ∧
      app.object = Word32.ofUInt32 bits ∧ app.captureKinds.size = hdr.aux2.toNat ∧
      ClosureRegion a.host.runtime.heap app.object hdr) :
    AppState sm T g obj rem R { a with host := { a.host with closureRemaining := left } }
      { b with globals := { globals := nextClosureGlobals obj rem b.globals.globals count } } := by
  have len : (nextClosureGlobals obj rem b.globals.globals count).length = b.globals.globals.length := by
    unfold nextClosureGlobals; split <;> simp
  refine ⟨update a.host.closureApplication? left _ rel parts len
    (fun _ x y => nextClosureGlobals_getElem?_ne x y), ?_⟩
  by_cases done : count - 1 = 0
  · refine .inl ⟨parts.change rfl len, ?_, ?_⟩
    · change left = 0
      rw [← num, done]; rfl
    · show (nextClosureGlobals obj rem b.globals.globals count)[obj]? = some (.i32 0)
      simp only [nextClosureGlobals, done, ↓reduceIte]
      rw [List.getElem?_set_ne parts.distinct.symm, List.getElem?_set_self (by simpa using parts.objIn)]
  · obtain ⟨app, bits, hdr, cur, one, word, size, region⟩ := live done
    refine .inr ⟨parts.change rfl len, app, bits, count - 1, hdr, cur, ?_, ?_,
      done, num, word, size, region⟩
    · show (nextClosureGlobals obj rem b.globals.globals count)[obj]? = some (.i32 bits)
      simp only [nextClosureGlobals, done, ↓reduceIte]
      rw [List.getElem?_set_ne parts.distinct.symm]; exact one
    · show (nextClosureGlobals obj rem b.globals.globals count)[rem]? = some (.i32 (count - 1))
      simp only [nextClosureGlobals, done, ↓reduceIte]
      exact List.getElem?_set_self parts.remIn

end FirTalos.Linking.Joint
