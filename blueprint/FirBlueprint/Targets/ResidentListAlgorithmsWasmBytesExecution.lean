import FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesMemory
import FirTalos.ConcreteResidentNat
import Interpreter.Wasm.Wp.Call

/-! Store-preserving execution of the resident entry bodies. -/

namespace FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes

open Fir.Wasm.Concrete FirTalos.Correctness Wasm
open FirTalos.Concrete.ResidentNat

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

private def tagDispatch : Wasm.Program :=
  [.localGet 0, .localSet 6, .localGet 6, .const 1, .and,
    .iff 0 0 [.localGet 6, .const 1, .shrU, .extendUI32, .localSet 7]
      [.localGet 6, .load32 0, .const 1, .eq,
        .iff 0 0 [.localGet 6, .load32 16, .extendUI32, .localSet 7]
          [.localGet 6, .call 1, .localSet 7]],
    .localGet 7]

def Algorithm.nilLiteral : Algorithm → Nat
  | .length => 8
  | .sum => 9

private def Algorithm.consPrefix : Algorithm → Wasm.Program
  | .length => [.localGet 0, .call 2, .localSet 2, .localGet 2, .call 0, .localSet 3,
      .call 9, .localSet 4, .localGet 3, .localGet 4]
  | .sum => [.localGet 0, .call 2, .localSet 2, .localGet 0, .call 3, .localSet 3,
      .localGet 3, .call 0, .localSet 4, .localGet 2, .localGet 4]

private def Algorithm.recursiveLocal : Algorithm → Nat
  | .length => 3
  | .sum => 4

def Algorithm.entryFunction (a : Algorithm) : Wasm.Function := {
  params := [.i32]
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i64]
  results := [.i32]
  body := tagDispatch ++ [.constI64 0, .eqI64,
    .iff 0 0 [.call a.nilLiteral, .localSet 1, .localGet 1, .ret]
      (tagDispatch ++ [.constI64 1, .eqI64,
        .iff 0 0 (a.consPrefix ++ [.call 19, .localSet 5, .localGet a.recursiveLocal,
          .call 12, .localGet 5, .ret]) [.unreachable]]), .unreachable] }

def projectionFunction (offset : UInt32) : Wasm.Function := {
  params := [.i32], locals := [.i32], results := [.i32]
  body := [.localGet 0, .const 0, .eq,
    .iff 0 0 [.unreachable] [.localGet 0, .const 7, .and, .const 0, .eq,
      .iff 0 0 [.localGet 0, .load32 4, .const 2, .and, .const 2, .eq,
        .iff 0 0 [.localGet 0, .load32 0, .const 1, .eq,
          .iff 0 0 [.localGet 0, .load32 offset, .localSet 1] [.unreachable]] [.unreachable]]
        [.unreachable]],
    .localGet 1, .ret] }

def literalFunction (word : UInt32) : Wasm.Function :=
  { params := [], locals := [], results := [.i32], body := [.const word, .ret] }

def releaseFunction : Wasm.Function := {
  params := [.i32], locals := [], results := []
  body := [.localGet 0, .eqz, .localGet 0, .const 1, .and, .or,
    .iff 0 0 [] [.localGet 0, .const 1, .call 11], .ret] }

def validateNaturalFunction (heap : Wasm.Program) : Wasm.Function :=
  { params := [.i32], locals := [], results := []
    body := [.localGet 0, .const 1, .and, .iff 0 0 [.ret] heap, .unreachable] }

def naturalLowFunction : Wasm.Function :=
  { params := [.i32], locals := [], results := [.i32]
    body := [.localGet 0, .const 1, .and,
      .iff 0 0 [.localGet 0, .const 1, .shrU, .ret] [.localGet 0, .load32 32, .ret], .unreachable] }

def naturalHighFunction : Wasm.Function :=
  { params := [.i32], locals := [], results := [.i32]
    body := [.localGet 0, .const 1, .and,
      .iff 0 0 [.const 0, .ret] [.localGet 0, .load32 36, .ret], .unreachable] }

def natAddFunction : Wasm.Function :=
  { params := [.i32, .i32], locals := List.replicate 8 .i32, results := [.i32]
    body := [.localGet 0, .call 14, .localGet 1, .call 14,
      .localGet 0, .call 15, .localSet 5, .localGet 0, .call 16, .localSet 6,
      .localGet 1, .call 15, .localSet 7, .localGet 1, .call 16, .localSet 8,
      .localGet 5, .localGet 6, .localGet 7, .localGet 8, .call 18] ++
      retypeRawObjectResultProgram 2 3 4 }

private abbrev Returns (m : Wasm.Module) (idx : Nat) (s : Wasm.Store α)
    (args values : List Wasm.Value) : Prop :=
  Wasm.TerminatesWith Wasm.HostEnv.empty m idx s args (fun final out => final = s ∧ out = values)

/-- The immediate specification of the installed two-limb natural-sum helper. -/
abbrev ImmediateNaturalSum (m : Wasm.Module) :=
  ∀ {α : Type} (s : Wasm.Store α) (left right : Nat), left + right ≤ maxImmediatePayload →
    Returns m 18 s [.i32 0, .i32 (UInt32.ofNat right), .i32 0, .i32 (UInt32.ofNat left)]
      [.i32 (natWord (left + right))]

/-- Defined function rows executed by one of the two adapted list programs. -/
structure ListInstallation (a : Algorithm) (m : Wasm.Module) : Prop where
  closed : m.imports = []
  entry : m.funcs[0]? = some a.entryFunction
  nilLiteral : m.funcs[a.nilLiteral]? = some (literalFunction 1)
  tailLength : a = .length → m.funcs[2]? = some (projectionFunction 40)
  oneLength : a = .length → m.funcs[9]? = some (literalFunction 3)
  headSum : a = .sum → m.funcs[2]? = some (projectionFunction 32)
  tailSum : a = .sum → m.funcs[3]? = some (projectionFunction 40)
  release : m.funcs[12]? = some releaseFunction
  validateNat : ∃ heap, m.funcs[14]? = some (validateNaturalFunction heap)
  low : m.funcs[15]? = some naturalLowFunction
  high : m.funcs[16]? = some naturalHighFunction
  add : m.funcs[19]? = some natAddFunction
  naturalSum : ImmediateNaturalSum m

private theorem bodyAt {m : Wasm.Module} (closed : m.imports = [])
    {idx : Nat} {f : Wasm.Function} (found : m.funcs[idx]? = some f)
    {s : Wasm.Store α} {args values : List Wasm.Value}
    (body : Wasm.wp m f.body (FunctionBodyPost f args (fun final out => final = s ∧ out = values))
      s (f.toLocals (args.take f.numParams).reverse) Wasm.HostEnv.empty) :
    Returns m idx s args values := by
  apply terminatesWith_of_wp_body_at (by simp [closed])
    (by simpa only [closed, List.length_nil, Nat.sub_zero] using found)
  exact body

private theorem natWord_low (n : Nat) (fits : n ≤ maxImmediatePayload) : 1 &&& natWord n = 1 := by
  simpa only [natWord, Word32.encodeImmediate, UInt32.and_comm] using
    Word32.encodeImmediate_and_one n fits

private theorem natWord_shr (n : Nat) (fits : n ≤ maxImmediatePayload) :
    natWord n >>> 1 = UInt32.ofNat n := by
  simpa only [natWord, Word32.encodeImmediate] using Word32.encodeImmediate_shr_one n fits

private theorem ConsCell.mask {mem : Wasm.Mem} {addr head tail : UInt32}
    (cell : ConsCell mem addr head tail) : (7 : UInt32) &&& addr = 0 := by
  rw [UInt32.and_comm]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  change addr.toNat &&& 7 = 0
  rw [show 7 = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact cell.aligned

private theorem ConsCell.low {mem : Wasm.Mem} {addr head tail : UInt32}
    (cell : ConsCell mem addr head tail) : (1 : UInt32) &&& addr = 0 := by
  rw [UInt32.and_comm]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  change addr.toNat &&& 1 = 0
  rw [show 1 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have aligned := cell.aligned
  omega

private theorem ConsCell.nonzero {mem : Wasm.Mem} {addr head tail : UInt32}
    (cell : ConsCell mem addr head tail) : addr ≠ 0 := by
  intro h
  have base := cell.base
  rw [h] at base
  contradiction

private theorem literalRun {m : Wasm.Module} {idx : Nat} {s : Wasm.Store α} {w : UInt32}
    (closed : m.imports = []) (found : m.funcs[idx]? = some (literalFunction w)) :
    Returns m idx s [] [.i32 w] := by
  apply bodyAt closed found
  simp [literalFunction, Wasm.Function.toLocals, FunctionBodyPost, Wasm.Function.numParams]

private theorem projectionRun {m : Wasm.Module} {idx : Nat} {s : Wasm.Store α}
    {addr head tail offset result : UInt32} (cell : ConsCell s.mem addr head tail)
    (closed : m.imports = []) (found : m.funcs[idx]? = some (projectionFunction offset))
    (off : offset.toNat ≤ 40) (read : s.mem.read32 (addr + offset) = result) :
    Returns m idx s [.i32 addr] [.i32 result] := by
  have extent := cell.extent
  have bound0 : ¬ addr.toNat + 4 > s.mem.pages * 65536 := by omega
  have bound4 : ¬ addr.toNat + 4 + 4 > s.mem.pages * 65536 := by omega
  have boundOff : ¬ addr.toNat + offset.toNat + 4 > s.mem.pages * 65536 := by omega
  have kind : s.mem.read32 addr = 1 := cell.kind
  have live : 2 &&& s.mem.read32 (addr + 4) = 2 := by rw [UInt32.and_comm]; exact cell.live
  apply bodyAt closed found
  simp [projectionFunction, Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.ValueType.zero,
    Wasm.Locals.get, cell.nonzero]
  repeat' (apply Wasm.wp_iff_cons rfl
           simp [Wasm.Locals.get, Wasm.Locals.set?, bound0, bound4, boundOff, kind, live, read,
             cell.mask, FunctionBodyPost, Wasm.Function.numParams])

/-- The immediate fast path of the production checked release wrapper. -/
private theorem releaseRun {m : Wasm.Module} {s : Wasm.Store α}
    (closed : m.imports = []) (found : m.funcs[12]? = some releaseFunction)
    (n : Nat) (fits : n ≤ maxImmediatePayload) :
    Returns m 12 s [.i32 (natWord n)] [] := by
  have low := natWord_low n fits
  have ne : natWord n ≠ 0 := by intro h; rw [h] at low; contradiction
  apply bodyAt closed found
  simp [releaseFunction, Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.Locals.get, ne, low]
  apply Wasm.wp_iff_cons rfl
  simp [FunctionBodyPost, Wasm.Function.numParams]

/-- The installed decrement helper also returns on the checked tagged arm. -/
theorem checkedDecOnceRun {m : Wasm.Module} {s : Wasm.Store α}
    (closed : m.imports = []) {heap rest : Wasm.Program}
    (found : m.funcs[11]? = some {
      params := [.i32, .i32], locals := List.replicate 10 .i32, results := []
      body := [.localGet 0, .const 1, .and,
        .iff 0 0 [.localGet 1, .iff 0 0 [.ret] [.unreachable]] heap] ++ rest })
    (n : Nat) (fits : n ≤ maxImmediatePayload) :
    Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv α) m 11 s [.i32 1, .i32 (natWord n)]
      (fun final out => final = s ∧ out = []) := by
  apply bodyAt closed found
  simp [Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.ValueType.zero,
    Wasm.Locals.get, natWord_low n fits]
  apply Wasm.wp_iff_cons rfl
  simp [Wasm.Locals.get]
  apply Wasm.wp_iff_cons rfl
  simp [FunctionBodyPost, Wasm.Function.numParams]

private theorem validateNaturalRun {m : Wasm.Module} {s : Wasm.Store α}
    (closed : m.imports = []) {heap : Wasm.Program}
    (found : m.funcs[14]? = some (validateNaturalFunction heap))
    (n : Nat) (fits : n ≤ maxImmediatePayload) :
    Returns m 14 s [.i32 (natWord n)] [] := by
  apply bodyAt closed found
  simp [validateNaturalFunction, Wasm.Function.toLocals, Wasm.Function.numParams,
    Wasm.Locals.get, natWord_low n fits]
  apply Wasm.wp_iff_cons rfl
  simp [FunctionBodyPost, Wasm.Function.numParams]

private theorem naturalLowRun {m : Wasm.Module} {s : Wasm.Store α}
    (closed : m.imports = []) (found : m.funcs[15]? = some naturalLowFunction)
    (n : Nat) (fits : n ≤ maxImmediatePayload) :
    Returns m 15 s [.i32 (natWord n)] [.i32 (UInt32.ofNat n)] := by
  apply bodyAt closed found
  simp [naturalLowFunction, Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.Locals.get,
    natWord_low n fits]
  apply Wasm.wp_iff_cons rfl
  simp [Wasm.Locals.get, natWord_shr n fits, FunctionBodyPost, Wasm.Function.numParams]

private theorem naturalHighRun {m : Wasm.Module} {s : Wasm.Store α}
    (closed : m.imports = []) (found : m.funcs[16]? = some naturalHighFunction)
    (n : Nat) (fits : n ≤ maxImmediatePayload) :
    Returns m 16 s [.i32 (natWord n)] [.i32 0] := by
  apply bodyAt closed found
  simp [naturalHighFunction, Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.Locals.get,
    natWord_low n fits]
  apply Wasm.wp_iff_cons rfl
  simp [FunctionBodyPost, Wasm.Function.numParams]

private theorem natAddRun {a : Algorithm} {m : Wasm.Module} {s : Wasm.Store α}
    (installed : ListInstallation a m) (pages : 0 < s.mem.pages)
    (left right : Nat) (fits : left + right ≤ maxImmediatePayload) :
    Returns m 19 s [.i32 (natWord right), .i32 (natWord left)] [.i32 (natWord (left + right))] := by
  have leftFits : left ≤ maxImmediatePayload := by omega
  have rightFits : right ≤ maxImmediatePayload := by omega
  obtain ⟨_, validator⟩ := installed.validateNat
  apply bodyAt installed.closed installed.add
  simp [natAddFunction, Wasm.Function.toLocals, Wasm.Function.numParams,
    Wasm.ValueType.zero, Wasm.Locals.get]
  apply Wasm.wp_call_tw (validateNaturalRun installed.closed validator left leftFits)
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.get]
  apply Wasm.wp_call_tw (validateNaturalRun installed.closed validator right rightFits)
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.get]
  apply Wasm.wp_call_tw (naturalLowRun installed.closed installed.low left leftFits)
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.get, Wasm.Locals.set?]
  apply Wasm.wp_call_tw (naturalHighRun installed.closed installed.high left leftFits)
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.get, Wasm.Locals.set?]
  apply Wasm.wp_call_tw (naturalLowRun installed.closed installed.low right rightFits)
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.get, Wasm.Locals.set?]
  apply Wasm.wp_call_tw (naturalHighRun installed.closed installed.high right rightFits)
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.get, Wasm.Locals.set?]
  apply Wasm.wp_call_tw (installed.naturalSum _ left right fits)
  rintro _ _ ⟨rfl, rfl⟩
  apply wp_retypeRawObjectResultProgram pages (by decide) (by decide) rfl rfl rfl
  simp [FunctionBodyPost, Wasm.Function.numParams]

private theorem lengthRun {m : Wasm.Module} (installed : ListInstallation .length m)
    {s : Wasm.Store α} {word : UInt32} {xs : List Nat}
    (list : ResidentImmediateNatList s.mem word xs) (fits : xs.length ≤ maxImmediatePayload) :
    Returns m 0 s [.i32 word] [.i32 (natWord xs.length)] := by
  induction list with
  | nil =>
    apply bodyAt installed.closed installed.entry
    simp [Algorithm.entryFunction, tagDispatch, Algorithm.nilLiteral, Wasm.Function.toLocals,
      Wasm.Function.numParams, Wasm.ValueType.zero, Wasm.Locals.get, Wasm.Locals.set?]
    apply Wasm.wp_iff_cons rfl
    simp [Wasm.Locals.get, Wasm.Locals.set?]
    apply Wasm.wp_iff_cons rfl
    apply Wasm.wp_call_tw (literalRun installed.closed installed.nilLiteral)
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.get, Wasm.Locals.set?, FunctionBodyPost, Wasm.Function.numParams, natWord]
  | @cons addr tail n ns small cell rest ih =>
    have tailFits : ns.length ≤ maxImmediatePayload := by simp only [List.length_cons] at fits; omega
    have extent := cell.extent
    have pages : 0 < s.mem.pages := by omega
    have bound0 : ¬ addr.toNat + 4 > s.mem.pages * 65536 := by omega
    have bound16 : ¬ addr.toNat + 16 + 4 > s.mem.pages * 65536 := by omega
    have kind : s.mem.read32 addr = 1 := cell.kind
    have added : ns.length + 1 ≤ maxImmediatePayload := fits
    have tag := cell.low
    have tailCall := projectionRun cell installed.closed (installed.tailLength rfl)
      (by decide) cell.tailSlot
    have oneCall := literalRun (s := s) installed.closed (installed.oneLength rfl)
    apply bodyAt installed.closed installed.entry
    simp [Algorithm.entryFunction, tagDispatch, Algorithm.nilLiteral, Algorithm.consPrefix,
      Algorithm.recursiveLocal, Wasm.Function.toLocals, Wasm.Function.numParams,
      Wasm.ValueType.zero, Wasm.Locals.get, Wasm.Locals.set?, tag]
    repeat' (apply Wasm.wp_iff_cons rfl
             simp [Wasm.Locals.get, Wasm.Locals.set?, tag, bound0, bound16, kind, cell.tag])
    apply Wasm.wp_call_tw tailCall
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.get, Wasm.Locals.set?]
    apply Wasm.wp_call_tw (ih tailFits)
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.set?]
    apply Wasm.wp_call_tw oneCall
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.get, Wasm.Locals.set?]
    apply Wasm.wp_call_tw (natAddRun installed pages ns.length 1 added)
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.get, Wasm.Locals.set?]
    apply Wasm.wp_call_tw (releaseRun installed.closed installed.release ns.length tailFits)
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.get, FunctionBodyPost, Wasm.Function.numParams, List.length_cons]

private theorem sumRun {m : Wasm.Module} (installed : ListInstallation .sum m)
    {s : Wasm.Store α} {word : UInt32} {xs : List Nat}
    (list : ResidentImmediateNatList s.mem word xs) (fits : xs.sum ≤ maxImmediatePayload) :
    Returns m 0 s [.i32 word] [.i32 (natWord xs.sum)] := by
  induction list with
  | nil =>
    apply bodyAt installed.closed installed.entry
    simp [Algorithm.entryFunction, tagDispatch, Algorithm.nilLiteral, Wasm.Function.toLocals,
      Wasm.Function.numParams, Wasm.ValueType.zero, Wasm.Locals.get, Wasm.Locals.set?]
    apply Wasm.wp_iff_cons rfl
    simp [Wasm.Locals.get, Wasm.Locals.set?]
    apply Wasm.wp_iff_cons rfl
    apply Wasm.wp_call_tw (literalRun installed.closed installed.nilLiteral)
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.get, Wasm.Locals.set?, FunctionBodyPost, Wasm.Function.numParams, natWord]
  | @cons addr tail n ns small cell rest ih =>
    have added : n + ns.sum ≤ maxImmediatePayload := fits
    have tailFits : ns.sum ≤ maxImmediatePayload := by omega
    have extent := cell.extent
    have pages : 0 < s.mem.pages := by omega
    have bound0 : ¬ addr.toNat + 4 > s.mem.pages * 65536 := by omega
    have bound16 : ¬ addr.toNat + 16 + 4 > s.mem.pages * 65536 := by omega
    have kind : s.mem.read32 addr = 1 := cell.kind
    have tag := cell.low
    have headCall := projectionRun cell installed.closed (installed.headSum rfl)
      (by decide) cell.headSlot
    have tailCall := projectionRun cell installed.closed (installed.tailSum rfl)
      (by decide) cell.tailSlot
    apply bodyAt installed.closed installed.entry
    simp [Algorithm.entryFunction, tagDispatch, Algorithm.nilLiteral, Algorithm.consPrefix,
      Algorithm.recursiveLocal, Wasm.Function.toLocals, Wasm.Function.numParams,
      Wasm.ValueType.zero, Wasm.Locals.get, Wasm.Locals.set?, tag]
    repeat' (apply Wasm.wp_iff_cons rfl
             simp [Wasm.Locals.get, Wasm.Locals.set?, tag, bound0, bound16, kind, cell.tag])
    apply Wasm.wp_call_tw headCall
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.get, Wasm.Locals.set?]
    apply Wasm.wp_call_tw tailCall
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.get, Wasm.Locals.set?]
    apply Wasm.wp_call_tw (ih tailFits)
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.get, Wasm.Locals.set?]
    apply Wasm.wp_call_tw (natAddRun installed pages n ns.sum added)
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.get, Wasm.Locals.set?]
    apply Wasm.wp_call_tw (releaseRun installed.closed installed.release ns.sum tailFits)
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.Locals.get, FunctionBodyPost, Wasm.Function.numParams]

/-- Every admitted list follows the immediate path through the adapted entry,
recursively returning its mathematical length or sum and the original store. -/
theorem ListInstallation.terminates {a : Algorithm} {m : Wasm.Module}
    (installed : ListInstallation a m) {s : Wasm.Store α} {word : UInt32} {xs : List Nat}
    (list : ResidentImmediateNatList s.mem word xs) (fits : a.result xs ≤ maxImmediatePayload) :
    Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv α) m 0 s [.i32 word]
      (fun final out => final = s ∧ out = [.i32 (natWord (a.result xs))]) := by
  cases a
  · exact lengthRun installed list fits
  · exact sumRun installed list fits

end FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes
