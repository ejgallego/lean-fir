import FirTalos.Binary.HostedView
import FirTalos.Binary.LinkerCall
import FirTalos.Resident.FreeListsCode
import FirTalos.ConcreteReuse

/-!
# Shared bare-block allocation over `StoreView` for the linking theorem

Every allocating resident helper (`allocCtor`, `box`, `partialApply`, literals)
first calls `ResidentAllocator.allocateFunction` and then initializes the returned
block `[addr, addr + bytes)`. This module factors out the bare-block allocation
and `StoreView start g a b` preservation once for all allocating operations:

- `atFrontier_of_storeView`: extracts `AtFrontier b g s.heapCursor` from
  `StoreView start g a b` and `heapBase ≤ s.heapCursor`.
- `allocBlock_storeView_reuse`: when `s.released.takeExact bytes = some (blk, rest)`,
  runs `allocateFunction` via `Reuse.alloc_reuse`, returning `blk.address` and a
  clean `FreeLists` invariant for `rest` plus disjointness from `blk`.
- `storeView_after_block_reuse`: restores `StoreView start g (setHeap a (s.moveTo tInit aInit blk) rest)`
  after initializing `[blk.address.value, blk.address.value + bytes)`.
- `allocBlock_storeView_bump`: when `s.released.takeExact bytes = none` and memory
  has room, runs `allocateFunction` via `Reuse.alloc_bump`, returning `s.heapCursor`.
- `storeView_after_block_bump`: restores `StoreView start g (setHeap a s' s.released)`
  after initializing `[s.heapCursor, s.heapCursor + bytes)`.
- `allocBlock_storeView_oom`: when `s.released.takeExact bytes = none` and either
  `UInt32.size ≤ s.heapCursor + bytes` or `memory.grow` hits `memoryCap`, runs
  `allocateFunction` via `Reuse.alloc_oom`, trapping in `setFrontierStore b g oomFrontierMark`.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Resident.Reuse FirTalos.Correctness FirTalos.ExecSteps
open FirTalos.Binary.Endless
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator

/-! ## 1. General adapter, WP, and byte-level memory helpers -/

theorem adapted_body_eq {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    {prog : Wasm.Program} (adapted : FirTalos.function sm f = .ok g)
    (body : FirTalos.instructions sm f [] f.body = .ok prog) :
    g.body = prog ++ FirTalos.functionTerminal sm f := by
  unfold FirTalos.function at adapted
  simp only [body, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at adapted
  subst g
  rfl

theorem instructions_append_ok {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {xs ys : List Fir.Wasm.Instruction} {a b : Wasm.Program}
    (hx : FirTalos.instructions sm f labels xs = .ok a)
    (hy : FirTalos.instructions sm f labels ys = .ok b) :
    FirTalos.instructions sm f labels (xs ++ ys) = .ok (a ++ b) :=
  FirTalos.Correctness.instructions_append sm f labels xs ys ▸ by
    simp [hx, hy, Bind.bind, Except.bind, pure, Except.pure]

theorem wp_call_trap {n : Wasm.Module} {id : Nat} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st st' : Store Unit} {s : Wasm.Locals} {msg : String}
    (hTrap : ∃ N, ∀ fuel ≥ N, Wasm.run fuel n id st s.values {} = .Trap st' msg)
    (hQ : Q (.Trap st' msg)) :
    Wasm.wp n (.call id :: rest) Q st s {} := by
  unfold Wasm.wp
  obtain ⟨N, hN⟩ := hTrap
  refine ⟨N + 1, fun fuel hle => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [Wasm.exec_call_cons, hN f (by omega)]
  exact hQ

theorem u32_add_toNat {a b : Nat} (h : a + b < UInt32.size) :
    (UInt32.ofNat a + UInt32.ofNat b).toNat = a + b := by
  rw [← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' h]

theorem mem_write32_byte_outside {mem : Wasm.Mem} {a v : UInt32} {x : Nat}
    (out : x < a.toNat ∨ a.toNat + 4 ≤ x) :
    (mem.write32 a v).bytes x = mem.bytes x := by
  simp only [Wasm.Mem.write32]
  have h0 : x ≠ a.toNat := by omega
  have h1 : x ≠ a.toNat + 1 := by omega
  have h2 : x ≠ a.toNat + 2 := by omega
  have h3 : x ≠ a.toNat + 3 := by omega
  simp [h0, h1, h2, h3]

theorem mem_write32_byte_inside {mem : Wasm.Mem} {a v : UInt32} {r : Nat}
    (hr : r < 4) :
    (mem.write32 a v).bytes (a.toNat + r) = LinearMemory.byte32 v (8 * r) := by
  interval_cases r
  · simp only [Wasm.Mem.write32, LinearMemory.byte32, Nat.add_zero, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight]
    have hAnd : v.toNat &&& (0xFF : UInt32).toNat = v.toNat % 256 :=
      Nat.and_two_pow_sub_one_eq_mod _ 8
    rw [hAnd]; simp
  · simp only [Wasm.Mem.write32, LinearMemory.byte32,
      show a.toNat + 1 ≠ a.toNat by omega, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      UInt32.toNat_shiftRight]
    have hAnd : (v.toNat >>> 8) &&& 255 = (v.toNat >>> 8) % 256 :=
      Nat.and_two_pow_sub_one_eq_mod _ 8
    change ((v.toNat >>> 8) &&& 255) % 256 = (v.toNat >>> 8) % 256
    rw [hAnd]; simp
  · simp only [Wasm.Mem.write32, LinearMemory.byte32,
      show a.toNat + 2 ≠ a.toNat by omega, show a.toNat + 2 ≠ a.toNat + 1 by omega, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      UInt32.toNat_shiftRight]
    have hAnd : (v.toNat >>> 16) &&& 255 = (v.toNat >>> 16) % 256 :=
      Nat.and_two_pow_sub_one_eq_mod _ 8
    change ((v.toNat >>> 16) &&& 255) % 256 = (v.toNat >>> 16) % 256
    rw [hAnd]; simp
  · simp only [Wasm.Mem.write32, LinearMemory.byte32,
      show a.toNat + 3 ≠ a.toNat by omega, show a.toNat + 3 ≠ a.toNat + 1 by omega,
      show a.toNat + 3 ≠ a.toNat + 2 by omega, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      UInt32.toNat_shiftRight]
    have hAnd : (v.toNat >>> 24) &&& 255 = (v.toNat >>> 24) % 256 :=
      Nat.and_two_pow_sub_one_eq_mod _ 8
    change ((v.toNat >>> 24) &&& 255) % 256 = (v.toNat >>> 24) % 256
    rw [hAnd]; simp

theorem mem_write64_byte_outside {mem : Wasm.Mem} {a : UInt32} {v : UInt64} {x : Nat}
    (out : x < a.toNat ∨ a.toNat + 8 ≤ x) :
    (mem.write64 a v).bytes x = mem.bytes x := by
  simp only [Wasm.Mem.write64]
  have h0 : x ≠ a.toNat := by omega
  have h1 : x ≠ a.toNat + 1 := by omega
  have h2 : x ≠ a.toNat + 2 := by omega
  have h3 : x ≠ a.toNat + 3 := by omega
  have h4 : x ≠ a.toNat + 4 := by omega
  have h5 : x ≠ a.toNat + 5 := by omega
  have h6 : x ≠ a.toNat + 6 := by omega
  have h7 : x ≠ a.toNat + 7 := by omega
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

theorem mem_write64_byte_inside {mem : Wasm.Mem} {a : UInt32} {v : UInt64} {r : Nat}
    (hr : r < 8) :
    (mem.write64 a v).bytes (a.toNat + r) =
      if r < 4 then LinearMemory.byte32 v.toUInt32 (8 * r)
      else LinearMemory.byte32 (v >>> (32 : UInt64)).toUInt32 (8 * (r - 4)) := by
  have hAnd255 : ∀ n : Nat, (n &&& 255) % 256 = n % 256 := fun n => by
    have h := Nat.and_two_pow_sub_one_eq_mod n 8
    have h' : n &&& 255 = n % 256 := by simpa using h
    rw [h', Nat.mod_mod]
  have hShiftMod : ∀ (n k : Nat), k < 4 →
      (n % 4294967296 / 2 ^ (8 * k)) % 256 = (n / 2 ^ (8 * k)) % 256 := by
    intro n k hk
    interval_cases k <;> omega
  have hHighMod : ∀ (n k : Nat), k < 4 →
      ((n / 2 ^ 32) % 4294967296 / 2 ^ (8 * k)) % 256 = (n / 2 ^ (32 + 8 * k)) % 256 := by
    intro n k hk
    interval_cases k <;> omega
  have hShift : ∀ (n s : Nat), n >>> s = n / 2 ^ s := Nat.shiftRight_eq_div_pow
  interval_cases r
  · simp only [Wasm.Mem.write64, LinearMemory.byte32, Nat.add_zero, show 0 < 4 by decide, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt32.toNat_toUInt8, UInt64.toNat_and, UInt32.toNat_shiftRight,
      UInt64.toNat_toUInt32]
    change (v.toNat &&& 255) % 256 = ((v.toNat % 4294967296) >>> 0) % 256
    rw [hAnd255, hShift, hShiftMod v.toNat 0 (by decide)]; simp
  · simp only [Wasm.Mem.write64, LinearMemory.byte32,
      show a.toNat + 1 ≠ a.toNat by omega, show 1 < 4 by decide, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt32.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      UInt32.toNat_shiftRight, UInt64.toNat_toUInt32]
    change ((v.toNat >>> 8) &&& 255) % 256 = ((v.toNat % 4294967296) >>> 8) % 256
    rw [hAnd255, hShift, hShift, hShiftMod v.toNat 1 (by decide)]
  · simp only [Wasm.Mem.write64, LinearMemory.byte32,
      show a.toNat + 2 ≠ a.toNat by omega, show a.toNat + 2 ≠ a.toNat + 1 by omega,
      show 2 < 4 by decide, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt32.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      UInt32.toNat_shiftRight, UInt64.toNat_toUInt32]
    change ((v.toNat >>> 16) &&& 255) % 256 = ((v.toNat % 4294967296) >>> 16) % 256
    rw [hAnd255, hShift, hShift, hShiftMod v.toNat 2 (by decide)]
  · simp only [Wasm.Mem.write64, LinearMemory.byte32,
      show a.toNat + 3 ≠ a.toNat by omega, show a.toNat + 3 ≠ a.toNat + 1 by omega,
      show a.toNat + 3 ≠ a.toNat + 2 by omega, show 3 < 4 by decide, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt32.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      UInt32.toNat_shiftRight, UInt64.toNat_toUInt32]
    change ((v.toNat >>> 24) &&& 255) % 256 = ((v.toNat % 4294967296) >>> 24) % 256
    rw [hAnd255, hShift, hShift, hShiftMod v.toNat 3 (by decide)]
  · simp only [Wasm.Mem.write64, LinearMemory.byte32,
      show a.toNat + 4 ≠ a.toNat by omega, show a.toNat + 4 ≠ a.toNat + 1 by omega,
      show a.toNat + 4 ≠ a.toNat + 2 by omega, show a.toNat + 4 ≠ a.toNat + 3 by omega,
      show ¬ (4 < 4) by decide, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt32.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      UInt32.toNat_shiftRight, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
    change ((v.toNat >>> 32) &&& 255) % 256 = (((v.toNat >>> 32) % 4294967296) >>> 0) % 256
    rw [hAnd255, hShift, hShift, hHighMod v.toNat 0 (by decide)]
  · simp only [Wasm.Mem.write64, LinearMemory.byte32,
      show a.toNat + 5 ≠ a.toNat by omega, show a.toNat + 5 ≠ a.toNat + 1 by omega,
      show a.toNat + 5 ≠ a.toNat + 2 by omega, show a.toNat + 5 ≠ a.toNat + 3 by omega,
      show a.toNat + 5 ≠ a.toNat + 4 by omega, show ¬ (5 < 4) by decide, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt32.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      UInt32.toNat_shiftRight, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
    change ((v.toNat >>> 40) &&& 255) % 256 = (((v.toNat >>> 32) % 4294967296) >>> 8) % 256
    rw [hAnd255, hShift, hShift, hShift, hHighMod v.toNat 1 (by decide)]
  · simp only [Wasm.Mem.write64, LinearMemory.byte32,
      show a.toNat + 6 ≠ a.toNat by omega, show a.toNat + 6 ≠ a.toNat + 1 by omega,
      show a.toNat + 6 ≠ a.toNat + 2 by omega, show a.toNat + 6 ≠ a.toNat + 3 by omega,
      show a.toNat + 6 ≠ a.toNat + 4 by omega, show a.toNat + 6 ≠ a.toNat + 5 by omega,
      show ¬ (6 < 4) by decide, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt32.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      UInt32.toNat_shiftRight, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
    change ((v.toNat >>> 48) &&& 255) % 256 = (((v.toNat >>> 32) % 4294967296) >>> 16) % 256
    rw [hAnd255, hShift, hShift, hShift, hHighMod v.toNat 2 (by decide)]
  · simp only [Wasm.Mem.write64, LinearMemory.byte32,
      show a.toNat + 7 ≠ a.toNat by omega, show a.toNat + 7 ≠ a.toNat + 1 by omega,
      show a.toNat + 7 ≠ a.toNat + 2 by omega, show a.toNat + 7 ≠ a.toNat + 3 by omega,
      show a.toNat + 7 ≠ a.toNat + 4 by omega, show a.toNat + 7 ≠ a.toNat + 5 by omega,
      show a.toNat + 7 ≠ a.toNat + 6 by omega, show ¬ (7 < 4) by decide, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt32.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      UInt32.toNat_shiftRight, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
    change ((v.toNat >>> 56) &&& 255) % 256 = (((v.toNat >>> 32) % 4294967296) >>> 24) % 256
    rw [hAnd255, hShift, hShift, hShift, hHighMod v.toNat 3 (by decide)]

theorem writeUInt32s_facts {m m' : LinearMemory} {base : Nat} {ws : List UInt32}
    (hWr : m.writeUInt32s base ws = .ok m') :
    m'.size = m.size ∧
    (∀ x, x < base ∨ base + 4 * ws.length ≤ x → m'[x]? = m[x]?) ∧
    (∀ j (hj : j < ws.length) r, r < 4 →
      m'[base + 4 * j + r]? = some (LinearMemory.byte32 ws[j] (8 * r))) := by
  induction ws generalizing m base with
  | nil =>
      cases hWr
      exact ⟨rfl, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons w ws ih =>
      unfold LinearMemory.writeUInt32s at hWr
      cases hOne : m.writeUInt32 base w with
      | error e => rw [hOne] at hWr; cases hWr
      | ok m1 =>
          rw [hOne] at hWr
          simp only [Bind.bind, Except.bind] at hWr
          have hIn : base + 3 < m.size := by
            unfold LinearMemory.writeUInt32 at hOne
            have hStep : ∀ {mA mB : LinearMemory} {a : Nat} {v : UInt8},
                mA.writeByte a v = .ok mB → a < mA.size ∧ mB.size = mA.size := by
              intro mA mB a v h
              unfold LinearMemory.writeByte at h
              split at h
              · cases h; exact ⟨by assumption, by simp⟩
              · cases h
            cases h0 : m.writeByte base (LinearMemory.byte32 w 0) with
            | error _ => rw [h0] at hOne; cases hOne
            | ok m0 =>
                rw [h0] at hOne; simp only [Bind.bind, Except.bind] at hOne
                cases h1 : m0.writeByte (base + 1) (LinearMemory.byte32 w 8) with
                | error _ => rw [h1] at hOne; cases hOne
                | ok m1' =>
                    rw [h1] at hOne; dsimp only [Bind.bind, Except.bind] at hOne
                    cases h2 : m1'.writeByte (base + 2) (LinearMemory.byte32 w 16) with
                    | error _ => rw [h2] at hOne; cases hOne
                    | ok m2 =>
                        rw [h2] at hOne; dsimp only [Bind.bind, Except.bind] at hOne
                        have s0 := (hStep h0).2
                        have s1 := (hStep h1).2
                        have s2 := (hStep h2).2
                        have s3 := (hStep hOne).1
                        omega
          obtain ⟨m1', hSpec, hSz1, hB0, hB1, hB2, hB3, hFr1⟩ :=
            LinearMemory.writeUInt32_spec m base w hIn
          rw [hSpec] at hOne
          cases hOne
          obtain ⟨hSz2, hOut2, hIn2⟩ := ih hWr
          refine ⟨hSz2.trans hSz1, ?_, ?_⟩
          · intro x hOut
            simp only [List.length_cons] at hOut
            rw [hOut2 x (by omega)]
            have hEq := hFr1 x (by omega) (by omega) (by omega) (by omega)
            by_cases hLt : x < m.size
            · simp [LinearMemory.readByte, hLt, hSz1] at hEq
              rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hLt, hEq]
            · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
          · intro j hj r hr
            cases j with
            | zero =>
                rw [hOut2 (base + 4 * 0 + r) (by omega)]
                have hLt1 : base + r < m1.size := by omega
                rw [show base + 4 * 0 + r = base + r by omega, Array.getElem?_eq_getElem hLt1]
                interval_cases r
                · simp [LinearMemory.readByte, Array.getElem?_eq_getElem (by omega : base < m1.size)] at hB0
                  exact congrArg some hB0
                · simp [LinearMemory.readByte, Array.getElem?_eq_getElem (by omega : base + 1 < m1.size)] at hB1
                  exact congrArg some hB1
                · simp [LinearMemory.readByte, Array.getElem?_eq_getElem (by omega : base + 2 < m1.size)] at hB2
                  exact congrArg some hB2
                · simp [LinearMemory.readByte, Array.getElem?_eq_getElem (by omega : base + 3 < m1.size)] at hB3
                  exact congrArg some hB3
            | succ j =>
                have hRec := hIn2 j (by simpa using hj) r hr
                simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRec

theorem growToFit_byte {m : LinearMemory} {req x : Nat}
    (hLt : x < (m.growToFit req).size) :
    (m.growToFit req)[x]? = if x < m.size then m[x]? else some 0 := by
  unfold LinearMemory.growToFit at hLt
  unfold LinearMemory.growToFit
  split at hLt
  · next hLe =>
      simp [hLe, hLt]
  · next hGt =>
      simp only [hGt, ↓reduceIte, Array.getElem?_append]
      by_cases hx : x < m.size
      · simp [hx]
      · simp only [hx, ↓reduceIte, Array.getElem?_replicate]
        simp only [Array.size_append, Array.size_replicate] at hLt
        have hIn : x - m.size <
            ((req - m.size + wasmPageBytes - 1) / wasmPageBytes) * wasmPageBytes := by omega
        simp [hIn]

theorem memoryState_initial_frontierInvariant : MemoryState.initial.FrontierInvariant := by
  refine {
    cursorAligned := by decide
    cursorInBounds := by
      change heapBase ≤ (Array.replicate wasmPageBytes (0 : UInt8)).size
      simp [heapBase, wasmPageBytes]
    unusedZero := fun x _ hLt => ?_ }
  change x < (Array.replicate wasmPageBytes (0 : UInt8)).size at hLt
  change (Array.replicate wasmPageBytes (0 : UInt8))[x]? = some 0
  simp only [Array.size_replicate] at hLt
  simp [hLt]

/-- Construct the linked-side `MemoryState` matching a `Wasm.Mem` with `mem.pages * wasmPageBytes ≤ UInt32.size`. -/
def memStateOfWasm (mem : Wasm.Mem) (cursor : Nat) (released : ReleasedBlockIndex) :
    MemoryState :=
  { memory := Array.ofFn (n := mem.pages * wasmPageBytes) fun i => mem.bytes i.val
    heapCursor := cursor
    released := released }

theorem memStateOfWasm_rel (mem : Wasm.Mem) (cursor : Nat) (released : ReleasedBlockIndex)
    (hCap : mem.pages * wasmPageBytes ≤ UInt32.size) :
    ResidentMemoryRel (memStateOfWasm mem cursor released) mem := by
  refine ⟨by simp [memStateOfWasm], by simpa [memStateOfWasm] using hCap, ?_⟩
  intro x hx
  simp [memStateOfWasm]

/-! ## 2. Bare-block allocation and `StoreView` transport -/

/-- Extract `AtFrontier` from `StoreView` and `heapBase ≤ a.host.runtime.heap.heapCursor`. -/
theorem atFrontier_of_storeView {start g : Nat} {a : Store Host} {b : Store Unit}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor) :
    AtFrontier b g a.host.runtime.heap.heapCursor := by
  obtain ⟨t, hRel, hMir⟩ := sv.memory
  have hCurEq : t.heapCursor = a.host.runtime.heap.heapCursor := hMir.cursor
  have hSzEq : t.memory.size = b.mem.pages * wasmPageBytes := hRel.size_eq
  have hSzLe : t.memory.size ≤ UInt32.size := hRel.size_le
  refine {
    global := sv.frontier
    base := hBase
    aligned := by rw [← hCurEq]; exact hMir.frontier.cursorAligned
    inside := by rw [← hCurEq, ← hSzEq]; exact hMir.frontier.cursorInBounds
    pages := by
      rw [hSzEq] at hSzLe
      unfold wasmPageBytes UInt32.size at hSzLe
      omega }

/-- Bare-block reuse step over `StoreView`: runs `ResidentAllocator.allocateFunction`
when `s.released.takeExact bytes = some (blk, rest)`. -/
theorem allocBlock_storeView_reuse {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g allocFnIdx bytes : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit} {blk : ReleasedBlock} {rest : ReleasedBlockIndex}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released bytes = some (blk, rest)) :
    ∃ place value,
      (place = entryAt (slot bytes) ∨ ∃ y ∈ rest, place = linkAt y) ∧
      blk.bytes = bytes ∧
      heapBase ≤ blk.address.value ∧
      blk.address.value + bytes ≤ a.host.runtime.heap.heapCursor ∧
      (∀ y ∈ rest, SpecHeap.Apart blk y) ∧
      AtFrontier { b with mem := b.mem.write32 place value } g a.host.runtime.heap.heapCursor ∧
      FreeLists (b.mem.write32 place value) a.host.runtime.heap.heapCursor rest ∧
      TerminatesWith {} n allocFnIdx b [.i32 (UInt32.ofNat bytes)]
        (fun st' values =>
          st' = { b with mem := b.mem.write32 place value } ∧
          values = [.i32 (UInt32.ofNat blk.address.value)]) := by
  have hHere := atFrontier_of_storeView sv hBase
  obtain ⟨place, value, hPlace, hLists1, hRuns⟩ :=
    alloc_reuse (env := {}) (m := n) (sourceModule := sm) allocAdapted allocNotImport allocFound
      hHere sv.lists hTake
  obtain ⟨before, after, hBlocksEq, hRestEq, _, hBlkBytes⟩ := takeExact_split hTake
  have hBlkMem : blk ∈ a.host.runtime.heap.released := by simp [hBlocksEq]
  have hDead := sv.lists.dead blk hBlkMem
  have hApartRest : ∀ y ∈ rest, SpecHeap.Apart blk y := by
    have hPair := sv.lists.apart
    rw [hBlocksEq, List.pairwise_append] at hPair
    intro y hy
    rw [hRestEq, List.mem_append] at hy
    rcases hy with hy | hy
    · exact Apart.symm (hPair.2.2 y hy blk (List.mem_cons_self ..))
    · exact (List.pairwise_cons.mp hPair.2.1).1 y hy
  exact ⟨place, value, hPlace, hBlkBytes, hDead.base, by rw [← hBlkBytes]; exact hDead.limit,
    hApartRest, hHere.write (by simp [Wasm.Mem.write32]), hLists1, hRuns⟩

/-- Restore `StoreView start g` after initializing a reused block `[blk.address.value, blk.address.value + bytes)`. -/
theorem storeView_after_block_reuse {start g bytes : Nat} {a : Store Host} {b : Store Unit}
    {tInit : MemoryState} {aInit : Word32} {blk : ReleasedBlock} {rest : ReleasedBlockIndex}
    {place value : UInt32} {mem2 : Wasm.Mem}
    (sv : StoreView start g a b)
    (hStartBase : heapBase ≤ start)
    (hBlkStart : start ≤ blk.address.value)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released bytes = some (blk, rest))
    (hPlace : place = entryAt (slot bytes) ∨ ∃ y ∈ rest, place = linkAt y)
    (hLists1 : FreeLists (b.mem.write32 place value) a.host.runtime.heap.heapCursor rest)
    (hMem2Pages : mem2.pages = b.mem.pages)
    (hMem2Out : ∀ x, x < blk.address.value ∨ blk.address.value + bytes ≤ x →
      mem2.bytes x = (b.mem.write32 place value).bytes x)
    (hInitBound : aInit.value + bytes ≤ tInit.memory.size)
    (hMem2In : ∀ off, off < bytes →
      tInit.memory[aInit.value + off]? = some (mem2.bytes (blk.address.value + off))) :
    StoreView start g
      (setHeap a (a.host.runtime.heap.moveTo tInit aInit blk) rest)
      { b with mem := mem2 } := by
  let s := a.host.runtime.heap
  let frontier := s.heapCursor
  obtain ⟨t, hRelMem, hMir⟩ := sv.memory
  obtain ⟨before, after, hBlocksEq, hRestEq, _, hBlkBytes⟩ := takeExact_split hTake
  have hBlkMem : blk ∈ s.released := by simp [s, hBlocksEq]
  have hDead := sv.lists.dead blk hBlkMem
  have hBlkBase := hDead.base
  have hBlkLimit := hDead.limit
  have hFits := sv.lists.fits
  have hApartRest : ∀ y ∈ rest, SpecHeap.Apart blk y := by
    have hPair := sv.lists.apart
    rw [hBlocksEq, List.pairwise_append] at hPair
    intro y hy
    rw [hRestEq, List.mem_append] at hy
    rcases hy with hy | hy
    · exact Apart.symm (hPair.2.2 y hy blk (List.mem_cons_self ..))
    · exact (List.pairwise_cons.mp hPair.2.1).1 y hy
  have hLists2 : FreeLists mem2 frontier rest := by
    refine free_lists_frame hLists1 (Nat.le_refl _) hFits fun x hx => ?_
    refine hMem2Out x ?_
    rcases hx with hLow | ⟨y, hy, hLo, hHi⟩
    · left; omega
    · have hYLeast := hLists1.least y hy
      rcases hApartRest y hy with hLe | hLe
      · right; rw [← hBlkBytes]; exact Nat.le_trans hLe hLo
      · left; omega
  have hCap : mem2.pages * wasmPageBytes ≤ UInt32.size := by
    rw [hMem2Pages, ← hRelMem.size_eq]; exact hRelMem.size_le
  have hFrontierT : t.heapCursor = frontier := hMir.cursor
  have hSizeEq : (memStateOfWasm mem2 frontier rest).memory.size = t.memory.size := by
    simp [memStateOfWasm, hMem2Pages, hRelMem.size_eq]
  have hPlaceOutsideOwn : ∀ x, Own start rest x → x < place.toNat ∨ place.toNat + 4 ≤ x := by
    intro x hOwn
    rcases hPlace with rfl | ⟨y, hy, rfl⟩
    · have hSlotLt := slot_lt bytes
      have hEnt := entry_toNat hSlotLt
      unfold Own at hOwn; unfold heapBase at hStartBase; omega
    · have hYMem : y ∈ s.released := by
        rw [show s.released = before ++ blk :: after from hBlocksEq]
        rw [hRestEq, List.mem_append] at hy
        rcases hy with hy | hy <;> simp [hy]
      have hYDead := sv.lists.dead y hYMem
      have hYLim := hYDead.limit
      have hYComp := hYDead.complete
      have hLinkNat : (linkAt y).toNat = y.address.value + headerBytes := by
        unfold linkAt; exact UInt32.toNat_ofNat_of_lt' (by omega)
      have hNotInY := hOwn.2 y hy
      rw [hLinkNat]; unfold leastReusable at hNotInY; omega
  have hPlaceBelowFrontier : place.toNat + 4 ≤ frontier := by
    rcases hPlace with rfl | ⟨y, hy, rfl⟩
    · have hSlotLt := slot_lt bytes
      have hEnt := entry_toNat hSlotLt
      have hFBase : heapBase ≤ frontier := Nat.le_trans hBlkBase (by dsimp only [frontier, s]; omega)
      unfold heapBase at hFBase; omega
    · have hYMem : y ∈ s.released := by
        rw [show s.released = before ++ blk :: after from hBlocksEq]
        rw [hRestEq, List.mem_append] at hy
        rcases hy with hy | hy <;> simp [hy]
      have hYDead := sv.lists.dead y hYMem
      have hYLim := hYDead.limit
      have hYLeast := sv.lists.least y hYMem
      have hLinkNat : (linkAt y).toNat = y.address.value + headerBytes := by
        unfold linkAt; exact UInt32.toNat_ofNat_of_lt' (by unfold leastReusable at hYLeast; omega)
      rw [hLinkNat]; unfold leastReusable at hYLeast; dsimp only [frontier, s]; omega
  refine {
    memory := ⟨memStateOfWasm mem2 frontier rest, memStateOfWasm_rel mem2 frontier rest hCap, ?_⟩
    lists := by simpa [setHeap, replaceHeap, clearFailure, MemoryState.moveTo] using hLists2
    frontier := by simpa [setHeap, replaceHeap, clearFailure, MemoryState.moveTo] using sv.frontier }
  simp only [setHeap, replaceHeap, clearFailure]
  refine {
    bytes := fun x hOwn hLt => ?_
    size := by
      simp only [MemoryState.moveTo, LinearMemory.paste_size]
      rw [hSizeEq]; exact hMir.size
    cursor := by simp [memStateOfWasm, MemoryState.moveTo, frontier, s]
    frontier := {
      cursorAligned := by rw [← hFrontierT]; exact hMir.frontier.cursorAligned
      cursorInBounds := by
        simp only [memStateOfWasm, Array.size_ofFn, hMem2Pages, ← hRelMem.size_eq, ← hFrontierT]
        exact hMir.frontier.cursorInBounds
      unusedZero := fun x hGe hLt => by
        simp only [memStateOfWasm, Array.size_ofFn] at hLt
        simp only [memStateOfWasm, Array.getElem?_ofFn, hLt, ↓reduceDIte]
        have hGeF : frontier ≤ x := hGe
        rw [hMem2Out x (by dsimp only [frontier, s] at hGeF; omega),
          mem_write32_byte_outside (by omega)]
        have hLtT : x < t.memory.size := by rwa [hRelMem.size_eq, ← hMem2Pages]
        have hOrig := hMir.frontier.unusedZero x (by rwa [hFrontierT]) hLtT
        rw [Array.getElem?_eq_getElem hLtT] at hOrig
        rw [hRelMem.byte_eq x hLtT]
        exact hOrig }
    low := fun x hLtLow v hAt => by
      simp only [MemoryState.moveTo] at hAt
      rw [LinearMemory.paste_other _ _ (Or.inl (Nat.lt_of_lt_of_le hLtLow hBlkStart))] at hAt
      exact hMir.low x hLtLow v hAt
    aligned := hMir.aligned
    least := fun y hy => by
      have hYMem : y ∈ s.released := by
        rw [show s.released = before ++ blk :: after from hBlocksEq]
        rw [hRestEq, List.mem_append] at hy
        rcases hy with hy | hy <;> simp [hy]
      exact hMir.least y hYMem }
  simp only [MemoryState.moveTo, LinearMemory.paste_size] at hLt ⊢
  have hLtT' : x < (memStateOfWasm mem2 frontier rest).memory.size :=
    Nat.lt_of_lt_of_le hLt (by rw [hSizeEq]; exact hMir.size)
  have hLtMem2 : x < mem2.pages * wasmPageBytes := by simpa [memStateOfWasm] using hLtT'
  simp only [memStateOfWasm, Array.getElem?_ofFn, hLtMem2, ↓reduceDIte]
  by_cases hInBlk : blk.address.value ≤ x ∧ x < blk.address.value + bytes
  · have hOff : x - blk.address.value < bytes := by omega
    have hExtSz : (tInit.memory.extract aInit.value (aInit.value + blk.bytes)).size = bytes := by
      simp only [Array.size_extract, hBlkBytes]; omega
    have hPaste := LinearMemory.paste_byte a.host.runtime.heap.memory (a := blk.address.value)
      (off := x - blk.address.value) (bs := tInit.memory.extract aInit.value (aInit.value + blk.bytes))
      (by omega) (by omega)
    rw [show blk.address.value + (x - blk.address.value) = x by omega] at hPaste
    rw [hPaste]
    have hInExt : x - blk.address.value < (tInit.memory.extract aInit.value (aInit.value + blk.bytes)).size := by
      omega
    rw [Array.getElem?_eq_getElem hInExt, Array.getElem_extract]
    have hInTInit : aInit.value + (x - blk.address.value) < tInit.memory.size := by omega
    rw [← Array.getElem?_eq_getElem hInTInit]
    have hByteEq := hMem2In (x - blk.address.value) hOff
    rw [show blk.address.value + (x - blk.address.value) = x by omega] at hByteEq
    exact hByteEq.symm
  · have hOut : x < blk.address.value ∨ blk.address.value + bytes ≤ x := by omega
    rw [LinearMemory.paste_other _ _ (by simp only [Array.size_extract, hBlkBytes]; omega)]
    rw [hMem2Out x hOut, mem_write32_byte_outside (hPlaceOutsideOwn x hOwn)]
    have hOwnOld : Own start s.released x := by
      refine ⟨hOwn.1, fun y hy => ?_⟩
      rw [show s.released = before ++ blk :: after from hBlocksEq,
        List.mem_append, List.mem_cons] at hy
      rcases hy with hy | hEq | hy
      · exact hOwn.2 y (by rw [hRestEq, List.mem_append]; exact .inl hy)
      · subst hEq
        have hLeast := sv.lists.least y hBlkMem
        omega
      · exact hOwn.2 y (by rw [hRestEq, List.mem_append]; exact .inr hy)
    have hMirEq := hMir.bytes x hOwnOld hLt
    have hLtT : x < t.memory.size := Nat.lt_of_lt_of_le hLt hMir.size
    rw [← hMirEq, Array.getElem?_eq_getElem hLtT, hRelMem.byte_eq x hLtT]

/-- Bare-block bump step over `StoreView`: runs `ResidentAllocator.allocateFunction`
when `s.released.takeExact bytes = none` and memory has room. -/
theorem allocBlock_storeView_bump {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g allocFnIdx bytes : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (hCap : b.mem.pages ≤ b.memoryCap n 0)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released bytes = none)
    (hLeast : headerBytes ≤ bytes)
    (hAligned : bytes % 8 = 0)
    (hFits : a.host.runtime.heap.heapCursor + bytes < UInt32.size)
    (hRoom : pagesFor (a.host.runtime.heap.heapCursor + bytes) ≤ b.memoryCap n 0) :
    let frontier := a.host.runtime.heap.heapCursor
    let b1 := bumped b g (frontier + bytes)
    AtFrontier b1 g (frontier + bytes) ∧
    FreeLists b1.mem (frontier + bytes) a.host.runtime.heap.released ∧
    b1.mem.pages ≤ b1.memoryCap n 0 ∧
    TerminatesWith {} n allocFnIdx b [.i32 (UInt32.ofNat bytes)]
      (fun st' values => st' = b1 ∧ values = [.i32 (UInt32.ofNat frontier)]) := by
  have hHere := atFrontier_of_storeView sv hBase
  obtain ⟨hAt, hLists, hRuns⟩ :=
    alloc_bump (env := {}) (m := n) (sourceModule := sm) allocAdapted allocNotImport allocFound
      memory32 hHere sv.lists hTake hLeast hAligned hFits hRoom
  have hCap' : (bumped b g (a.host.runtime.heap.heapCursor + bytes)).mem.pages ≤
      (bumped b g (a.host.runtime.heap.heapCursor + bytes)).memoryCap n 0 := by
    change max b.mem.pages (pagesFor (a.host.runtime.heap.heapCursor + bytes)) ≤ b.memoryCap n 0
    exact Nat.max_le.mpr ⟨hCap, hRoom⟩
  exact ⟨hAt, hLists, hCap', hRuns⟩

/-- Every byte of `b.mem` at or above its active linear-memory byte size is `0`.
Together with `StoreView start g a b` and `a.host.runtime.heap.FrontierInvariant`,
this is equivalent (`zeroTail_iff_above_host_size`) to every byte of `b.mem` at or
above `a.host.runtime.heap.memory.size` being `0`. -/
def ZeroTail (b : Store Unit) : Prop :=
  ∀ x, b.mem.pages * wasmPageBytes ≤ x → b.mem.bytes x = 0

theorem zeroTail_iff_above_host_size {start g : Nat} {a : Store Host} {b : Store Unit}
    (sv : StoreView start g a b)
    (hInv : a.host.runtime.heap.FrontierInvariant) :
    ZeroTail b ↔ ∀ x, a.host.runtime.heap.memory.size ≤ x → b.mem.bytes x = 0 := by
  obtain ⟨t, hRel, hMir⟩ := sv.memory
  have hSzLe : a.host.runtime.heap.memory.size ≤ b.mem.pages * wasmPageBytes := by
    rw [← hRel.size_eq]; exact hMir.size
  constructor
  · intro hTail x hGe
    by_cases hLt : x < b.mem.pages * wasmPageBytes
    · have hLtT : x < t.memory.size := by rwa [hRel.size_eq]
      have hGeCur : t.heapCursor ≤ x := by
        rw [hMir.cursor]; exact Nat.le_trans hInv.cursorInBounds hGe
      have hZ := hMir.frontier.unusedZero x hGeCur hLtT
      rw [Array.getElem?_eq_getElem hLtT] at hZ
      rw [hRel.byte_eq x hLtT]
      exact Option.some.inj hZ
    · exact hTail x (Nat.le_of_not_lt hLt)
  · intro hAbove x hGe
    exact hAbove x (Nat.le_trans hSzLe hGe)

/-- Restore `StoreView start g` and `ZeroTail` after initializing a bumped block
`[s.heapCursor, s.heapCursor + bytes)`. -/
theorem storeView_after_block_bump {start g bytes : Nat} {a : Store Host} {b : Store Unit}
    {s' : MemoryState} {mem2 : Wasm.Mem}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (hStartLe : start ≤ a.host.runtime.heap.heapCursor)
    (hInvS : a.host.runtime.heap.FrontierInvariant)
    (hPageAligned : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZeroAbove : ZeroTail b)
    (hAligned : bytes % 8 = 0)
    (hFits : a.host.runtime.heap.heapCursor + bytes < UInt32.size)
    (hHere1 : AtFrontier (bumped b g (a.host.runtime.heap.heapCursor + bytes)) g
      (a.host.runtime.heap.heapCursor + bytes))
    (hLists1 : FreeLists (bumped b g (a.host.runtime.heap.heapCursor + bytes)).mem
      (a.host.runtime.heap.heapCursor + bytes) a.host.runtime.heap.released)
    (hMem2Pages : mem2.pages = (bumped b g (a.host.runtime.heap.heapCursor + bytes)).mem.pages)
    (hMem2Out : ∀ x, x < a.host.runtime.heap.heapCursor ∨ a.host.runtime.heap.heapCursor + bytes ≤ x →
      mem2.bytes x = b.mem.bytes x)
    (hCur' : s'.heapCursor = a.host.runtime.heap.heapCursor + bytes)
    (hSz' : s'.memory.size = (a.host.runtime.heap.memory.growToFit
      (a.host.runtime.heap.heapCursor + bytes)).size)
    (hBelow' : ∀ x, x < a.host.runtime.heap.heapCursor →
      s'.memory[x]? = a.host.runtime.heap.memory[x]?)
    (hAbove' : ∀ x, a.host.runtime.heap.heapCursor + bytes ≤ x → x < s'.memory.size →
      s'.memory[x]? = some 0)
    (hIn' : ∀ off, off < bytes →
      s'.memory[a.host.runtime.heap.heapCursor + off]? =
        some (mem2.bytes (a.host.runtime.heap.heapCursor + off))) :
    s'.memory.size % wasmPageBytes = 0 ∧
    ZeroTail { bumped b g (a.host.runtime.heap.heapCursor + bytes) with mem := mem2 } ∧
    StoreView start g
      (setHeap a s' a.host.runtime.heap.released)
      { bumped b g (a.host.runtime.heap.heapCursor + bytes) with mem := mem2 } := by
  let s := a.host.runtime.heap
  let frontier := s.heapCursor
  let b1 := bumped b g (frontier + bytes)
  obtain ⟨t, hRelMem, hMir⟩ := sv.memory
  have hBumpedPages : b1.mem.pages = max b.mem.pages (pagesFor (frontier + bytes)) := rfl
  have hCap : mem2.pages * wasmPageBytes ≤ UInt32.size := by
    rw [hMem2Pages]; have := hHere1.pages; unfold wasmPageBytes UInt32.size; omega
  have hEndInMem2 : frontier + bytes ≤ mem2.pages * wasmPageBytes := by
    rw [hMem2Pages]; exact hHere1.inside
  have hPageAligned' : s'.memory.size % wasmPageBytes = 0 := by
    rw [hSz']
    unfold LinearMemory.growToFit
    split
    · exact hPageAligned
    · simp only [Array.size_append, Array.size_replicate]
      unfold wasmPageBytes at hPageAligned ⊢
      omega
  have hZeroAbove' : ∀ x, mem2.pages * wasmPageBytes ≤ x → mem2.bytes x = 0 := by
    intro x hGe
    have hGe' : a.host.runtime.heap.heapCursor + bytes ≤ x := by
      exact Nat.le_trans hEndInMem2 hGe
    rw [hMem2Out x (Or.inr hGe')]
    have hPagesLe : b.mem.pages ≤ mem2.pages := by
      rw [hMem2Pages, hBumpedPages]; exact Nat.le_max_left ..
    exact hZeroAbove x (Nat.le_trans (Nat.mul_le_mul_right _ hPagesLe) hGe)
  have hSizeLe : s'.memory.size ≤ mem2.pages * wasmPageBytes := by
    rw [hSz']
    unfold LinearMemory.growToFit
    split
    · have h1 : s.memory.size ≤ b.mem.pages * wasmPageBytes := by
        rw [← hRelMem.size_eq]; exact hMir.size
      have h2 : b.mem.pages ≤ mem2.pages := by
        rw [hMem2Pages, hBumpedPages]; exact Nat.le_max_left ..
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
    · next hGt =>
        simp only [Array.size_append, Array.size_replicate]
        have hPageLe : pagesFor (frontier + bytes) ≤ mem2.pages := by
          rw [hMem2Pages, hBumpedPages]; exact Nat.le_max_right ..
        have hPageMul : pagesFor (frontier + bytes) * wasmPageBytes ≤
            mem2.pages * wasmPageBytes := Nat.mul_le_mul_right _ hPageLe
        have hPageDef : pagesFor (frontier + bytes) =
            (frontier + bytes - 1) / wasmPageBytes + 1 := rfl
        have hP : ∃ p, s.memory.size = p * wasmPageBytes :=
          ⟨s.memory.size / wasmPageBytes, by
            dsimp only [s]; unfold wasmPageBytes at hPageAligned ⊢; omega⟩
        obtain ⟨p, hp⟩ := hP
        have hEq : s.memory.size +
            ((frontier + bytes - s.memory.size + wasmPageBytes - 1) / wasmPageBytes) *
              wasmPageBytes =
            pagesFor (frontier + bytes) * wasmPageBytes := by
          rw [hp, hPageDef]
          have hPos : 0 < frontier + bytes := by unfold heapBase at hBase; dsimp only [frontier, s]; omega
          have hSub : p * wasmPageBytes < frontier + bytes := by rw [← hp]; exact Nat.lt_of_not_ge hGt
          unfold wasmPageBytes at hPos hSub ⊢
          omega
        exact Nat.le_trans (Nat.le_of_eq hEq) hPageMul
  have hLists2 : FreeLists mem2 (frontier + bytes) s.released := by
    refine free_lists_frame hLists1 (Nat.le_refl _) hFits fun x hx => ?_
    have hB1Bytes : b1.mem.bytes x = b.mem.bytes x := rfl
    rw [hB1Bytes]
    refine hMem2Out x ?_
    rcases hx with hLow | ⟨y, hy, _, hHi⟩
    · left; exact Nat.lt_of_lt_of_le hLow hBase
    · have hYDead := sv.lists.dead y hy
      have hYLim := hYDead.limit
      have hYLeast := sv.lists.least y hy
      left; omega
  have hFrontierT : t.heapCursor = frontier := hMir.cursor
  have hMem2ZeroAbove : ∀ x, frontier + bytes ≤ x → x < mem2.pages * wasmPageBytes →
      mem2.bytes x = 0 := by
    intro x hGe hLt
    rw [hMem2Out x (Or.inr hGe)]
    by_cases hOld : x < b.mem.pages * wasmPageBytes
    · have hLtT : x < t.memory.size := by rwa [hRelMem.size_eq]
      have hOrig := hMir.frontier.unusedZero x (by rw [hFrontierT]; omega) hLtT
      rw [Array.getElem?_eq_getElem hLtT] at hOrig
      rw [hRelMem.byte_eq x hLtT]
      exact Option.some.inj hOrig
    · exact hZeroAbove x (by omega)
  let t' := memStateOfWasm mem2 (frontier + bytes) s.released
  refine ⟨hPageAligned', hZeroAbove', {
    memory := ⟨t', memStateOfWasm_rel mem2 (frontier + bytes) s.released hCap, ?_⟩
    lists := by simpa [setHeap, replaceHeap, clearFailure, hCur'] using hLists2
    frontier := by simpa [setHeap, replaceHeap, clearFailure, hCur'] using hHere1.global }⟩
  simp only [setHeap, replaceHeap, clearFailure]
  refine {
    bytes := fun x hOwn hLt => ?_
    size := by simpa [t', memStateOfWasm] using hSizeLe
    cursor := by simp [t', memStateOfWasm, hCur', frontier, s]
    frontier := {
      cursorAligned := by
        simp only [t', memStateOfWasm]
        have hCA := hMir.frontier.cursorAligned
        rw [hFrontierT] at hCA
        change (frontier + bytes) % 8 = 0
        change frontier % 8 = 0 at hCA
        omega
      cursorInBounds := by simpa [t', memStateOfWasm] using hEndInMem2
      unusedZero := fun x hGe hLt => by
        simp only [t', memStateOfWasm, Array.size_ofFn] at hLt
        simp only [t', memStateOfWasm, Array.getElem?_ofFn, hLt, ↓reduceDIte]
        exact congrArg some (hMem2ZeroAbove x hGe hLt) }
    low := fun x hLtLow v hAt => by
      rw [hBelow' x (Nat.lt_of_lt_of_le hLtLow hStartLe)] at hAt
      exact hMir.low x hLtLow v hAt
    aligned := hMir.aligned
    least := hMir.least }
  have hLtT' : x < t'.memory.size := Nat.lt_of_lt_of_le hLt (by simpa [t', memStateOfWasm] using hSizeLe)
  have hLtMem2 : x < mem2.pages * wasmPageBytes := by simpa [t', memStateOfWasm] using hLtT'
  simp only [t', memStateOfWasm, Array.getElem?_ofFn, hLtMem2, ↓reduceDIte]
  by_cases hBelow : x < frontier
  · rw [hBelow' x hBelow, hMem2Out x (Or.inl hBelow)]
    have hLtS : x < s.memory.size := Nat.lt_of_lt_of_le hBelow hInvS.cursorInBounds
    have hMirEq := hMir.bytes x hOwn hLtS
    have hLtT : x < t.memory.size := Nat.lt_of_lt_of_le hLtS hMir.size
    rw [← hMirEq, Array.getElem?_eq_getElem hLtT, hRelMem.byte_eq x hLtT]
  · by_cases hInBlk : x < frontier + bytes
    · have hOff : x - frontier < bytes := by omega
      have hByte := hIn' (x - frontier) hOff
      rw [show frontier + (x - frontier) = x by omega] at hByte
      exact hByte.symm
    · rw [hAbove' x (Nat.le_of_not_lt hInBlk) hLt]
      exact congrArg some (hMem2ZeroAbove x (Nat.le_of_not_lt hInBlk) hLtMem2)

/-- Bare-block OOM step over `StoreView`: runs `ResidentAllocator.allocateFunction`
via `Reuse.alloc_oom`, trapping in `setFrontierStore b g oomFrontierMark`. -/
theorem allocBlock_storeView_oom {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g allocFnIdx bytes : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released bytes = none)
    (hLeast : headerBytes ≤ bytes)
    (hAligned : bytes % 8 = 0)
    (hFits : bytes < UInt32.size)
    (hOom : UInt32.size ≤ a.host.runtime.heap.heapCursor + bytes ∨
      b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + bytes) ∧
        b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + bytes)) :
    ∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n allocFnIdx b [.i32 (UInt32.ofNat bytes)] {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have hHere := atFrontier_of_storeView sv hBase
  exact alloc_oom (env := {}) (m := n) (sourceModule := sm) allocAdapted allocNotImport allocFound
    memory32 hHere sv.lists hTake hLeast hAligned hFits hOom

/-- Reusing a block at `≥ start` (with all released blocks at `≥ start` and free-list
head table below `heapBase`) preserves all panic-report bytes in `[heapBase, start)`. -/
theorem reportBytes_after_block_reuse {start bytes frontier : Nat} {b : Store Unit}
    {blk : ReleasedBlock} {rest : ReleasedBlockIndex} {place value : UInt32} {mem2 : Wasm.Mem}
    (_hStartBase : heapBase ≤ start)
    (hBlkStart : start ≤ blk.address.value)
    (hPlace : place = entryAt (slot bytes) ∨ ∃ y ∈ rest, place = linkAt y)
    (hRestStart : ∀ y ∈ rest, start ≤ y.address.value)
    (hRestDead : ∀ y ∈ rest, y.address.value + y.bytes ≤ frontier)
    (hRestLeast : ∀ y ∈ rest, leastReusable ≤ y.bytes)
    (hFits : frontier < UInt32.size)
    (hMem2Out : ∀ x, x < blk.address.value ∨ blk.address.value + bytes ≤ x →
      mem2.bytes x = (b.mem.write32 place value).bytes x) :
    ∀ x, heapBase ≤ x → x < start → mem2.bytes x = b.mem.bytes x := by
  intro x hLo hHi
  rw [hMem2Out x (Or.inl (Nat.lt_of_lt_of_le hHi hBlkStart))]
  apply mem_write32_byte_outside
  rcases hPlace with rfl | ⟨y, hy, rfl⟩
  · have hSL := slot_lt bytes
    have hEnt := entry_toNat hSL
    unfold heapBase at hLo
    omega
  · have hYStart := hRestStart y hy
    have hYLim := hRestDead y hy
    have hYLeast := hRestLeast y hy
    have hLink : (linkAt y).toNat = y.address.value + headerBytes := by
      unfold linkAt
      exact UInt32.toNat_ofNat_of_lt' (by unfold leastReusable headerBytes at hYLeast; unfold headerBytes; omega)
    rw [hLink]
    omega

/-- Frame lemmas for a bumped store whose memory is subsequently overwritten by `mem2`:
all non-`mem`/`globals` fields are unchanged, `globals.globals.length` is unchanged,
and every non-frontier global `j ≠ g` is unchanged. -/
theorem bumped_globals_frame (b : Store Unit) (g frontier' : Nat) (mem2 : Wasm.Mem) :
    let b' : Store Unit := { bumped b g frontier' with mem := mem2 }
    b' = { b with mem := b'.mem, globals := b'.globals } ∧
    b'.globals.globals.length = b.globals.globals.length ∧
    (∀ j, j ≠ g → b'.globals.globals[j]? = b.globals.globals[j]?) := by
  refine ⟨rfl, ?_, fun j hj => ?_⟩
  · simp [bumped, setFrontierStore]
  · simp [bumped, setFrontierStore, List.getElem?_set_ne hj.symm]

/-! ## 3. Shared `Allocating` interface for all allocating resident operations -/

/-- Shared store-relation interface for all allocating resident helpers
(`allocCtor`, `partialApply`, `box`, `literal`) over `StoreView start g` and `ZeroTail`.
Proved once for the concrete store relation `R`, and consumed directly by every
allocating `Linking.Operation` proof under `CallGuard.strict.wrap`. -/
structure Allocating {V : Type} (n : Wasm.Module)
    (R : Store Host → Store Unit → Prop) (view : Store Unit → V)
    (full : Store Unit → Prop) (ends : Store Host → Prop) (start g : Nat) : Prop where
  store : ∀ {a b}, R a b → StoreView start g a b
  startBase : heapBase ≤ start
  startLe : ∀ {a b}, R a b → start ≤ a.host.runtime.heap.heapCursor
  releasedAbove : ∀ {a b}, R a b → ∀ blk ∈ a.host.runtime.heap.released, start ≤ blk.address.value
  frontier : ∀ {a b}, R a b → a.host.runtime.heap.FrontierInvariant
  pageAlign : ∀ {a b}, R a b → a.host.runtime.heap.memory.size % wasmPageBytes = 0
  zeroTail : ∀ {a b}, R a b → ZeroTail b
  cap : ∀ {a b}, R a b → b.mem.pages ≤ b.memoryCap n 0
  clear : ∀ {a b}, R a b → R (clearFailure a) b
  keep : ∀ {a b b'} {heap : MemoryState} {blocks : ReleasedBlockIndex}, R a b →
    StoreView start g (setHeap (clearFailure a) heap blocks) b' →
    start ≤ heap.heapCursor →
    (∀ blk ∈ blocks, start ≤ blk.address.value) →
    ({ heap with released := blocks } : MemoryState).FrontierInvariant →
    heap.memory.size % wasmPageBytes = 0 →
    ZeroTail b' →
    b'.mem.pages ≤ b'.memoryCap n 0 →
    b' = { b with mem := b'.mem, globals := b'.globals } →
    b'.globals.globals.length = b.globals.globals.length →
    (∀ j, j ≠ g → b'.globals.globals[j]? = b.globals.globals[j]?) →
    (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) →
    R (setHeap (clearFailure a) heap blocks) b'
  oom : ∀ {a b}, R a b →
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b
  /-- On the ideal side, `ends` holds only for genuine exhaustion traps
  (`addressSpaceExhausted` or `hostExhausted`), ruling out guard refusals,
  arity/lane mismatches, and closure/constructor metadata errors. -/
  endsIsOom : ∀ {a : Store Host}, ends a →
    (∃ requestedEnd, a.host.failure? =
      some (.runtime (.target (.memory (.addressSpaceExhausted requestedEnd))))) ∨
    (∃ witness, a.host.failure? =
      some (.runtime (.target (.hostExhausted witness))))

theorem Allocating.not_ends_refused {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (alloc : Allocating n R view full ends start g) (a : Store Host) :
    ¬ ends (refused a) := by
  intro h
  rcases alloc.endsIsOom h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;>
    simp [refused, ConcreteError.toTrap] at hEq

/-- Lift a helper-call proof where the call site pushes two `i32` constants
before calling `i` (`[.const c1, .const c2, .call i]`, as emitted by
`ResidentClosureAllocation` for `.partialApply`) to `Linking.Operation`. -/
theorem operation_push2_call {H V : Type} {m n : Wasm.Module} {env : HostEnv H}
    {R : Store H → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store H → Prop}
    {z : Shape} {k i : Nat} {c1 c2 : UInt32}
    {imp : ImportDecl} {hf : HostFn H}
    (closed : n.imports = []) (emitted : Emitted n)
    (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some hf)
    (returns : ∀ {a a' : Store H} {b : Store Unit} {args vs tail : List Value},
      R a b → hf.invoke a args = .Return vs a' →
      TerminatesWith {} n i b (.i32 c2 :: .i32 c1 :: args.reverse ++ tail)
        (fun b' out => out = vs.take imp.results.length ++ tail ∧ R a' b') ∨
      ∃ fuel b' msg,
        Wasm.run fuel n i b (.i32 c2 :: .i32 c1 :: args.reverse ++ tail) {} = .Trap b' msg ∧
        full b' ∧ view b' = view b)
    (traps : ∀ {a a' : Store H} {b : Store Unit} {args tail : List Value} {msg : String},
      R a b → hf.invoke a args = .Trap a' msg → ends a' →
      ∃ fuel b' msg',
        Wasm.run fuel n i b (.i32 c2 :: .i32 c1 :: args.reverse ++ tail) {} = .Trap b' msg' ∧
        full b' ∧ view b' = view b) :
    Operation m n env R view full ends z k [.const c1, .const c2, .call i] where
  returns {a a' b s s' t fuel} rel more done := by
    obtain ⟨vs, invoked, rfl⟩ := execOne_host imported host done
    have hSplit : (s.values.take imp.params.length).reverse.reverse ++ s.values.drop imp.params.length =
        t.values := by
      rw [List.reverse_reverse, List.take_append_drop, more.values]
    have hExecConst : ∀ (l : Locals) (c : UInt32),
        execOne 1 n b l (.const c) {} = .Fallthrough b { l with values := .i32 c :: l.values } :=
      fun _ _ => by rw [execOne.eq_def]
    have hStep1 : ∀ rest frames,
        StructuredWasmStep n {}
          ⟨b, .running t (.const c1 :: .const c2 :: .call i :: rest), frames⟩
          ⟨b, .running { t with values := .i32 c1 :: t.values } (.const c2 :: .call i :: rest), frames⟩ :=
      fun rest frames => .atomic (by trivial) (hExecConst t c1)
    have hStep2 : ∀ rest frames,
        StructuredWasmStep n {}
          ⟨b, .running { t with values := .i32 c1 :: t.values } (.const c2 :: .call i :: rest), frames⟩
          ⟨b, .running { t with values := .i32 c2 :: .i32 c1 :: t.values } (.call i :: rest), frames⟩ :=
      fun rest frames => .atomic (by trivial) (hExecConst _ c2)
    rcases returns (tail := s.values.drop imp.params.length) rel invoked with hTerm | hOom
    · obtain ⟨N, hTerm⟩ := hTerm
      obtain ⟨out, b', ran', rfl, rel'⟩ := hTerm N (Nat.le_refl _)
      rw [List.cons_append, List.cons_append, hSplit] at ran'
      refine .inl ⟨b', { t with values := vs.take imp.results.length ++ s.values.drop imp.params.length },
        rel', more.withValues _, fun rest frames => ?_⟩
      let s2 : Locals := { t with values := .i32 c2 :: .i32 c1 :: t.values }
      have hCallWalk : ∀ (l : Locals) (hEq : l = s2),
          Walk n (Quiet view (callDepth frames) b') (Quiet view (callDepth frames) b)
            ⟨b, .running l (.call i :: rest), frames⟩
            ⟨b', .running { l with values := vs.take imp.results.length ++ s.values.drop imp.params.length } rest, frames⟩ := by
        intro l hEq
        have ran'' : Wasm.run N n i b l.values {} =
            .Success (vs.take imp.results.length ++ s.values.drop imp.params.length) b' := by
          rw [hEq]; exact ran'
        obtain ⟨count, path⟩ := run_steps (s := l) (rest := []) (frames := []) emitted ran''
        generalize e :
          (⟨b', .running { l with values := vs.take imp.results.length ++ s.values.drop imp.params.length } [], []⟩ :
            StructuredWasmState Unit) = y at path
        have hSt : y.store = b' := by rw [← e]
        cases path with
        | refl => exact absurd (congrArg StructuredWasmState.control e) (by simp)
        | cons first tail =>
          cases first with
          | atomic atom => exact atom.elim
          | importedCall imp' => rw [closed] at imp'; simp at imp'
          | enterCall none' found' =>
            have hLift := lift_path tail (by rw [← e]) rest frames
              (old := Quiet view (callDepth frames) b)
              (new := Quiet view (callDepth frames) b') (fun z h => .inl h) (fs := []) rfl
            rw [hSt] at hLift
            exact .before (.enterCall none' found') (.inl (by simp [callDepth])) hLift
      exact .before (hStep1 rest frames) (.inr rfl)
        (.before (hStep2 rest frames) (.inr rfl) (hCallWalk s2 rfl))
    · obtain ⟨N, b', msg, ran', full', same⟩ := hOom
      rw [List.cons_append, List.cons_append, hSplit] at ran'
      refine .inr fun rest frames => ?_
      obtain ⟨last, ⟨count, path⟩, trap⟩ := run_traps
        (s := { t with values := .i32 c2 :: .i32 c1 :: t.values }) (rest := rest) (frames := frames)
        emitted ran'
      exact ⟨last, b', msg, ⟨count + 2, .cons (hStep1 rest frames) (.cons (hStep2 rest frames) path)⟩,
        trap, full', same⟩
  traps {a a' b s t fuel msg} rel more done ended rest frames := by
    have invoked := execOne_host_trap imported host done
    have hSplit : (s.values.take imp.params.length).reverse.reverse ++ s.values.drop imp.params.length =
        t.values := by
      rw [List.reverse_reverse, List.take_append_drop, more.values]
    obtain ⟨N, b', msg', ran', full', same⟩ := traps (tail := s.values.drop imp.params.length) rel invoked ended
    rw [List.cons_append, List.cons_append, hSplit] at ran'
    have hExecConst : ∀ (l : Locals) (c : UInt32),
        execOne 1 n b l (.const c) {} = .Fallthrough b { l with values := .i32 c :: l.values } :=
      fun _ _ => by rw [execOne.eq_def]
    have hStep1 :
        StructuredWasmStep n {}
          ⟨b, .running t (.const c1 :: .const c2 :: .call i :: rest), frames⟩
          ⟨b, .running { t with values := .i32 c1 :: t.values } (.const c2 :: .call i :: rest), frames⟩ :=
      .atomic (by trivial) (hExecConst t c1)
    have hStep2 :
        StructuredWasmStep n {}
          ⟨b, .running { t with values := .i32 c1 :: t.values } (.const c2 :: .call i :: rest), frames⟩
          ⟨b, .running { t with values := .i32 c2 :: .i32 c1 :: t.values } (.call i :: rest), frames⟩ :=
      .atomic (by trivial) (hExecConst _ c2)
    obtain ⟨last, ⟨count, path⟩, trap⟩ := run_traps
      (s := { t with values := .i32 c2 :: .i32 c1 :: t.values }) (rest := rest) (frames := frames)
      emitted ran'
    exact ⟨last, b', msg', ⟨count + 2, .cons hStep1 (.cons hStep2 path)⟩, trap, full', same⟩

end FirTalos.Linking
