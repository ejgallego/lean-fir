module

public import FirTalos.Binary.ContainerTail

/-!
# Array allocation tail memory

This module specializes the shared container-tail relation to the Array
header boundary. The interval beginning after the 32-byte header includes
both spare capacity and trailing alignment bytes.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayTail

open Wasm Fir.Wasm Fir.Wasm.Concrete

/-- Finish an Array allocation by zeroing every byte after its fixed header
through the allocated extent. -/
def afterHeader (mem : Wasm.Mem) (addr : UInt32) (allocationBytes : Nat) : Wasm.Mem :=
  ContainerTail.zeroTailFill mem addr (UInt32.ofNat headerBytes)
    (UInt32.ofNat allocationBytes)

/-- Finish a nonempty Array allocation by clearing spare slots and trailing
alignment bytes after its `size` initialized elements. -/
def afterUsedSlots (mem : Wasm.Mem) (addr size endOffset : UInt32) : Wasm.Mem :=
  ContainerTail.zeroTailFill mem addr
    (UInt32.ofNat (headerBytes + 4 * size.toNat)) endOffset

@[simp] theorem afterHeader_pages (mem : Wasm.Mem) (addr : UInt32)
    (allocationBytes : Nat) :
    (afterHeader mem addr allocationBytes).pages = mem.pages := by
  simp [afterHeader]

@[simp] theorem afterUsedSlots_pages (mem : Wasm.Mem) (addr size endOffset : UInt32) :
    (afterUsedSlots mem addr size endOffset).pages = mem.pages := by
  simp [afterUsedSlots]

private theorem afterHeader_bytes (mem : Wasm.Mem) (addr : UInt32) (allocationBytes x : Nat) :
    (afterHeader mem addr allocationBytes).bytes x =
      if addr.toNat + headerBytes ≤ x ∧ x < addr.toNat + allocationBytes % UInt32.size
      then 0 else mem.bytes x := by
  unfold afterHeader
  rw [ContainerTail.zeroTailFill_bytes]
  rfl

theorem afterHeader_header_preserved {mem : Wasm.Mem} {addr : UInt32}
    {allocationBytes x : Nat} (beforeTail : x < addr.toNat + headerBytes) :
    (afterHeader mem addr allocationBytes).bytes x = mem.bytes x := by
  rw [afterHeader_bytes, ite_eq_right (by omega)]

theorem afterHeader_tail_zero {mem : Wasm.Mem} {addr : UInt32}
    {allocationBytes off : Nat} (allocationFits : allocationBytes < UInt32.size)
    (inTail : headerBytes ≤ off ∧ off < allocationBytes) :
    (afterHeader mem addr allocationBytes).bytes (addr.toNat + off) = 0 := by
  rw [afterHeader_bytes, Nat.mod_eq_of_lt allocationFits, ite_eq_left (by omega)]

theorem afterHeader_outside {mem : Wasm.Mem} {addr : UInt32}
    {allocationBytes x : Nat}
    (outside : x < addr.toNat ∨ addr.toNat + allocationBytes ≤ x) :
    (afterHeader mem addr allocationBytes).bytes x = mem.bytes x := by
  have := Nat.mod_le allocationBytes UInt32.size
  rw [afterHeader_bytes, ite_eq_right (by omega)]

/-- **Program-instance / retain-control:** the actual Array words32 tail body
has no 32-bit prefix store when its cursor is at the 8-byte-aligned end of the
fixed header. Its remaining program is the shared aligned64 loop, so the exact
post-state is the full post-header fill relation, for arbitrary initial bytes. -/
theorem wp_zeroTailWords32AtHeader {host : Type} {module : Wasm.Module}
    {env : Wasm.HostEnv host} {initial : Wasm.Store host} {locals : Wasm.Locals}
    {addressIndex cursorIndex endIndex : Nat} {address endOffset : UInt32}
    (addressGet : locals.get addressIndex = some (.i32 address))
    (cursorGet : locals.get cursorIndex = some (.i32 (UInt32.ofNat headerBytes)))
    (endGet : locals.get endIndex = some (.i32 endOffset))
    (indicesDistinct : addressIndex ≠ cursorIndex ∧
      addressIndex ≠ endIndex ∧ cursorIndex ≠ endIndex)
    (emptyStack : locals.values = [])
    {nextLocals : Wasm.Locals}
    (setCursor : locals.set? cursorIndex (.i32 endOffset) = some nextLocals)
    (headerLeEnd : headerBytes ≤ endOffset.toNat)
    (endAligned : endOffset.toNat % 8 = 0)
    (addressNoWrap : address.toNat + endOffset.toNat ≤ UInt32.size)
    (memoryBound : address.toNat + endOffset.toNat ≤ initial.mem.pages * wasmPageBytes) :
    Wasm.wp module (ContainerTail.zeroTailWords32Program addressIndex cursorIndex endIndex)
      (fun result => result = .Fallthrough
        { initial with mem :=
            (ContainerTail.zeroTailFill initial.mem address (UInt32.ofNat headerBytes) endOffset) }
        nextLocals) initial locals env := by
  have headerToNat : (UInt32.ofNat headerBytes).toNat = headerBytes := by
    rw [UInt32.toNat_ofNat_of_lt' (by unfold headerBytes UInt32.size; omega)]
  have cursorAligned : (UInt32.ofNat headerBytes).toNat % 8 = 0 := by
    rw [headerToNat]
    norm_num [headerBytes]
  have cursorLeEnd : (UInt32.ofNat headerBytes).toNat ≤ endOffset.toNat := by
    rw [headerToNat]
    exact headerLeEnd
  have hPrefixWp : Wasm.wp module
      [.localGet cursorIndex, .const 4, .and,
        .iff 0 0 [.localGet addressIndex, .localGet cursorIndex, .add,
          .const 0, .store32 0, .localGet cursorIndex, .const 4, .add,
          .localSet cursorIndex] []]
      (fun result => result = .Fallthrough initial locals) initial locals env := by
    have hMask : (UInt32.ofNat headerBytes &&& (4 : UInt32)) = 0 := by decide
    simp only [Wasm.wp_localGet_cons, cursorGet, Wasm.wp_const_cons, Wasm.wp_and_cons]
    rw [UInt32.and_comm, hMask]
    apply Wasm.wp_iff_cons rfl
    simp [Wasm.wp_nil]
  have aligned := ContainerTail.wp_zeroTailAligned64Body
      (module := module) (env := env) (initial := initial) (locals := locals)
      (addressIndex := addressIndex) (cursorIndex := cursorIndex) (endIndex := endIndex)
      (address := address) (cursor := UInt32.ofNat headerBytes) (endOffset := endOffset)
      addressGet cursorGet endGet indicesDistinct emptyStack cursorLeEnd
      cursorAligned endAligned addressNoWrap memoryBound
  refine Wasm.wp.conseq ?_ (ContainerTail.wp_append_exact_fallthrough hPrefixWp aligned)
  intro result hPost
  unfold ContainerTail.zeroTailPost at hPost
  obtain ⟨actualLocals, hSet, hResult⟩ := hPost
  have hLocalsEq : actualLocals = nextLocals := by
    have hEq : some actualLocals = some nextLocals := hSet.symm.trans setCursor
    exact Option.some.inj hEq
  simpa [hLocalsEq] using hResult

end FirTalos.Binary.ArrayTail
