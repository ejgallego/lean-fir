import FirTalos.Binary.BinaryModel

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open FirTalos.Resident.Reuse (entryAt inSlot word)
open Lean.Compiler.LCNF

def par (n : Name) (t : Expr) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := false }
def ld (n : Name) (t : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }
def fn (n : Name) (ps : Array (Param .impure)) (c : Code .impure) : Decl .impure :=
  { name := n, levelParams := [], type := ImpureType.object, params := ps, value := .code c, inlineAttr? := none }
def info : CtorInfo := { name := `Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }

/-- `entry x` returns the pair of `x` and 0. -/
def program : ImpureProgram := { decls := #[
  fn `entry #[par `x ImpureType.tobject] <|
    .let (ld `z ImpureType.tagged (.lit (.nat 0))) <|
    .let (ld `p ImpureType.object (.ctor info #[.fvar ⟨`x⟩, .fvar ⟨`z⟩])) (.return ⟨`p⟩)] }

def m : Spec.Module := Spec.Module.ofProgram program fun _ => {}

/-- An empty heap whose frontier is `base`. Every byte below it is `b`. -/
def mem (base : Nat) (b : UInt8) : MemoryState := { memory := Array.replicate base b, heapCursor := base }

def start (base : Nat) (b : UInt8) : TargetInit :=
  { args := #[.word32 (Word32.ofUInt32 1)], hostAddrs := [], state := { mem := mem base b, caches := [] }, world := 0 }

/-- With zeros below the frontier the start is related. Its free lists are empty. -/
theorem zero_related (art : BinaryArtifact) :
    binaryHeapRel art #[] (mem (linkedReportFinish art.linked) 0) AddrMap.empty := by
  refine ⟨[], ⟨⟨⟨linkedReportFinish_mod art.linked, by simp [mem], ?_⟩, linkedReportFinish_pos art.linked, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x low high; simp [mem] at low high; omega
  · intro _ _ h; simp [AddrMap.empty] at h
  · intro _ _ h; simp at h
  · intro _ _ _ _ _ _ _ _ _ h; simp at h
  · intro _ _ h; simp [AddrMap.empty] at h
  · intro fits
    refine ⟨Nat.le_refl _, by simp only [mem]; omega, by simp only [mem, Array.size_replicate]; omega, ?_,
      .empty (by simp only [mem]; omega) fun n lt => ?_, ⟨Nat.zero_le _, fun _ _ _ _ h => by simp at h⟩,
      fun _ _ _ _ h => by simp at h⟩
    · intro _ _ h; simp [AddrMap.empty] at h
    · have low := linkedReportFinish_ge_heapBase art.linked
      simp only [mem]
      rw [Array.getElem?_replicate, ite_eq_left (by omega)]

/-- With ones below the frontier the start is not related, whatever the heap is. The first word
of the table would be the address of a released block, but such an address is a multiple of 8. -/
theorem ones_not_related (art : BinaryArtifact) (fits : linkedReportFinish art.linked + floorBytes < wordModulus)
    (h : Spec.Heap .bits32) (addrMap : AddrMap) :
    ¬ binaryHeapRel art h (mem (linkedReportFinish art.linked) 1) addrMap := by
  rintro ⟨blocks, related⟩
  obtain ⟨_, _, _, _, free, _⟩ := related.2 fits
  have low : 1024 ≤ linkedReportFinish art.linked := linkedReportFinish_ge_heapBase art.linked
  have one : ∀ n < 1024, (image (mem (linkedReportFinish art.linked) 1)).bytes n = 1 := by
    intro n lt
    simp only [image, mem]
    rw [Array.getElem?_replicate, ite_eq_left (by omega)]
    rfl
  have head : (image (mem (linkedReportFinish art.linked) 1)).read32 (entryAt 0) = 0x01010101 := by
    have entry : (entryAt 0).toNat = 0 := rfl
    simp only [Wasm.Mem.read32, entry, one 0 (by decide), one (0 + 1) (by decide), one (0 + 2) (by decide),
      one (0 + 3) (by decide)]
    decide
  have chain := free.lists.chain 0 (by decide)
  rw [head] at chain
  cases list : inSlot blocks 0 with
  | nil =>
    rw [list] at chain
    have zero : (0x01010101 : UInt32) = 0 := chain
    exact absurd zero (by decide)
  | cons b rest =>
    rw [list] at chain
    have member : b ∈ blocks := (List.mem_filter.mp (list ▸ List.mem_cons_self .. : b ∈ inSlot blocks 0)).1
    have aligned := (free.lists.dead b member).aligned
    have value := congrArg UInt32.toNat chain.1
    rw [word, UInt32.toNat_ofNat_of_lt' b.address.isLt] at value
    have number : (0x01010101 : UInt32).toNat = 16843009 := rfl
    omega

def acc {e : Type} [Repr e] : Except e Unit → String | .ok _ => "accepted" | .error e => s!"refused: {repr e}"

def report : IO Unit := do
  IO.println s!"tier 1: {acc (Spec.checkTier1Ownership .bits32 m `entry)}, strict: {acc (Spec.checkOwnership .bits32 m `entry)}"
  match typedBinaryBackend.compile program #[`entry] with
  | .error _ => IO.println "not compiled"
  | .ok art =>
    IO.println s!"report range ends at {linkedReportFinish art.linked}"
    match typedBinaryBackend.lookupExport art `entry, decodeWasmModule art.bytes with
    | some (i, _), .ok d =>
      let base := linkedReportFinish art.linked
      for b in [(0 : UInt8), 1] do
        match Wasm.run 4000 d i (binaryInitialStore d (binarySlots art) (start base b)) (binaryEntryArgs (start base b)) {} with
        | .OutOfFuel => IO.println s!"low bytes {b}: still running"
        | .Trap last e => IO.println s!"low bytes {b}: trap {e}; read as {match trappedBehavior d (start base b) 1 last with | .exhausted .. => "exhausted" | .goesWrong _ => "goes wrong" | _ => "other"}"
        | .Success vs _ => IO.println s!"low bytes {b}: returns {repr vs}"
        | _ => IO.println "other"
    | _, _ => IO.println "no export"
#eval report
#print axioms zero_related
#print axioms ones_not_related
