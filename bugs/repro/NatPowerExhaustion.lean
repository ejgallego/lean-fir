import NatHeadroomBinary

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.BinaryModel FirTalos.Binary
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode

/-!
# Replay the remaining generic power failure

A `program-instance` diagnostic (`retain-control`) for the wide arithmetic bug. The same Boolean passed to the
soundness theorem runs the Tier 3 compiler, decoder and Talos interpreter.
The replay uses no patched code, public imports, or replacement semantics.
-/

namespace NatHeadroom.PowTrap

set_option autoImplicit false

private theorem got {α : Type} {opt : Option α} {u : α} (h : opt = some u) (msg : String) :
    Spec.RC.get opt msg = .ok ⟨u, h⟩ := by cases h; rfl

open private Fir.LeanIR.Spec.RC.checkLet from Fir.LeanIR.Spec.OwnershipCheck
attribute [local cbv_opaque] Fir.LeanIR.Spec.RC.checkLet
set_option maxHeartbeats 3200000 in
private theorem accepted : Accepted pow `zero := by
  let names := [``Nat.pow, `zero]
  have yes : Spec.checkModule .bits32 pow = true := by cbv
  have reached : Spec.RC.reach pow (pow.program.decls.size + 1) [`zero] [`zero] = names := by
    change Spec.RC.reach pow 3 [`zero] [`zero] = names
    rw [Spec.RC.reach]
    cbv
  have callee : (Spec.RC.checkDecl true .bits32 pow names ``Nat.pow).isOk = true := by cbv
  have entry : (Spec.RC.checkDecl true .bits32 pow names `zero).isOk = true := by
    cbv
    rw [Spec.RC.checkCode.eq_def]
    cbv
    delta Fir.LeanIR.Spec.RC.checkLet
    cbv
    rw [Spec.RC.checkCode.eq_def]
    cbv
  have all : (Spec.RC.checkAll true .bits32 pow names names).isOk = true := by
    cases c : Spec.RC.checkDecl true .bits32 pow names ``Nat.pow with
    | error => rw [c] at callee; cases callee
    | ok =>
      cases e : Spec.RC.checkDecl true .bits32 pow names `zero with
      | error => rw [e] at entry; cases entry
      | ok =>
        change (Spec.RC.checkAll _ _ _ names [``Nat.pow, `zero]).isOk = true
        simp only [Spec.RC.checkAll, c, e, Bind.bind, Except.bind, pure, Except.pure]
        rfl
  have found : pow.program.findDecl? `zero = some pow.program.decls[0] := rfl
  have ty : ImpureType.ofExpr? pow.program.decls[0].type = some .tobject := rfl
  have ne : pow.program.decls[0].params.isEmpty = false := rfl
  have mem : `zero ∈ names := by simp [names]
  have ini : pow.initOrder = [] := rfl
  cases a : Spec.RC.checkAll true .bits32 pow names names with
  | error => rw [a] at all; cases all
  | ok =>
    have checked : ∃ p, Spec.RC.checkAll true .bits32 pow
        (Spec.RC.reach pow (pow.program.decls.size + 1) [`zero] [`zero])
        (Spec.RC.reach pow (pow.program.decls.size + 1) [`zero] [`zero]) = .ok p := by
      rw [reached]; exact ⟨_, a⟩
    obtain ⟨_, checked⟩ := checked
    simp only [Accepted, Spec.checkTier1Ownership, Spec.checkWith, yes, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Spec.RC.certify, Spec.RC.require, ini, ne, ↓reduceDIte, Bind.bind, Except.bind, pure,
      Except.pure, got found, got ty, checked, reached, mem]

def frontier := wordModulus - 64

/-- Specialize the arithmetic boundary to an all-zero image. The single
source cell is dead and the parameters are the tagged 3 and 41. -/
private def inputAt (bytes : Nat) : TargetInit where
  args := #[.word32 (.encodeImmediate 3 (by decide)), .word32 (.encodeImmediate 41 (by decide))]
  world := 0
  hostAddrs := []
  state := { mem := { memory := Array.replicate bytes 0, heapCursor := frontier } }

private theorem related (bytes : Nat) (eq : bytes = wordModulus)
    (art : CompiledArtifact typedBinaryBackend pow.program #[`zero] `zero)
    (low : linkedReportFinish art.artifact.linked + floorBytes ≤ frontier) :
    RelatedStart (binaryHeapRel art.artifact) art powWide (inputAt bytes) := by
  let s := (inputAt bytes).state.mem
  have last : frontier < wordModulus := by decide
  have zero (i) (hi : i < wordModulus) : s.memory[i]? = some 0 := by
    change (Array.replicate bytes (0 : UInt8))[i]? = some 0
    rw [Array.getElem?_replicate, ite_eq_left (show i < bytes by omega)]
  have size : s.memory.size = wordModulus := (Array.size_replicate).trans eq
  have deadOnly (l : Nat) (c : Spec.HeapCell .bits32) (at_ : powWide.rt.heap[l]? = some c)
      (live : c.live = true) : False := by
    cases l with
    | zero =>
      change some (dead _) = some c at at_
      cases at_
      cases live
    | succ i =>
      rw [Array.getElem?_eq_none (show powWide.rt.heap.size ≤ i+1 from Nat.succ_le_succ (Nat.zero_le _))] at at_
      cases at_
  have valid : s.FrontierInvariant :=
    ⟨by change frontier % 8 = 0; decide, by rw [size]; exact Nat.le_of_lt last,
     fun i _ bound => zero i (size ▸ bound)⟩
  have rel : HeapRel (ClosureTables.ofModule art.artifact.source) powWide.rt.heap s AddrMap.empty := by
    refine ⟨valid, by change 0 < frontier; decide, fun _ _ e => (nomatch e), ?_, ?_⟩
    · exact fun l c at_ live => (deadOnly l c at_ live).elim
    · exact fun l _ c _ _ _ _ _ _ at_ live => (deadOnly l c at_ live).elim
  have heap : binaryHeapRel art.artifact powWide.rt.heap s AddrMap.empty := by
    refine ⟨[], ⟨rel, fun _ _ e => (nomatch e)⟩, fun _ =>
      ⟨le_trans (Nat.le_add_right ..) low, last, le_of_eq size, fun _ _ e => (nomatch e),
       .empty last (fun n lt => zero n (lt_of_lt_of_le lt (by decide : heapBase ≤ wordModulus))),
       ⟨Nat.zero_le _, fun l c _ _ at_ live => (deadOnly l c at_ live).elim⟩,
       fun l c _ _ at_ live => (deadOnly l c at_ live).elim⟩⟩
  refine ⟨rfl, AddrMap.empty, ⟨heap, ⟨rfl, fun i h => (Nat.not_lt_zero i h).elim⟩,
    ⟨rfl, fun i h => (Nat.not_lt_zero i h).elim⟩⟩, rfl, ?_⟩
  intro i hi _
  rcases i with _|_|k
  · exact .tagged 3 (by decide)
  · exact .tagged 41 (by decide)
  · change k + 2 < 2 at hi
    omega

def initial (m : Wasm.Module) (slots : List Name) : Wasm.Store Unit :=
  let base : Wasm.Store Unit := m.initialStore
  let mem := resetReportHeader
    {pages := max base.mem.pages ((wordModulus + wasmPageBytes - 1) / wasmPageBytes)
     bytes := fun i => if i < wordModulus then 0 else base.mem.bytes i} (reportDescriptor m)
  installCaches slots [] (syncInitialFrontier m { base with mem } frontier)

/-- Talos represents memory by a byte function. Do not construct a 4 GiB
Lean array to run the check. Prove the byte function, the page count, the
report reset and the frontier update agree with the real initialization. -/
private theorem initial_eq (bytes : Nat) (eq : bytes = wordModulus)
    (m : Wasm.Module) (slots : List Name) :
    binaryInitialStore m slots (inputAt bytes) = initial m slots := by
  have mem (base : Wasm.Mem) : loadMemory base (inputAt bytes).state.mem =
      { pages := max base.pages ((wordModulus + wasmPageBytes - 1) / wasmPageBytes)
        bytes := fun i => if i < wordModulus then 0 else base.bytes i } := by
    simp only [loadMemory, inputAt, Array.size_replicate, Array.getElem?_replicate, eq]
    congr 1
    funext i
    by_cases hi : i < wordModulus <;> simp [hi]
  rw [binaryInitialStore, initial]
  dsimp only
  rw [mem]
  rfl

def replay (fuel : Nat) (m : Wasm.Module) (slots : List Name) (idx : Nat) : Bool :=
  match Wasm.run fuel m idx (initial m slots) [.i32 83, .i32 7] {} with
  | .Trap s _ =>
    match readPanicReports s.mem (reportDescriptor m) with
    | .ok (_, false) => readFrontier m s 0 == exhaustedFrontier
    | _ => false
  | _ => false

/-- Check compilation, the exported signature and index, the decoded module,
the report boundary, the emitted code and a marked trap. -/
def test (fuel : Nat) : Bool :=
  match typedBinaryBackend.compile pow.program #[`zero] with
  | .error _ => false
  | .ok art =>
    match typedBinaryBackend.lookupExport art `zero, decodeWasmModule art.bytes with
    | some (idx, _), .ok m =>
      decide (linkedReportFinish art.linked + floorBytes ≤ frontier) &&
      m.imports.isEmpty && m.funcs.all (fun fn => FirTalos.ExecSteps.fits 0 fn.body) &&
      replay fuel m (binarySlots art) idx
    | _, _ => false

private theorem exhausted {fuel idx : Nat} {m : Wasm.Module} {slots : List Name}
    (bytes : Nat) (eq : bytes = wordModulus) (emitted : FirTalos.ExecSteps.Emitted m)
    (closed : m.imports = []) (hit : replay fuel m slots idx = true) :
    ∃ tr ev, moduleRuns m slots idx (inputAt bytes) (.exhausted tr 0 ev) := by
  unfold replay at hit
  split at hit
  next st msg run =>
    split at hit
    next reports read =>
      have exec : Wasm.run fuel m idx (binaryInitialStore m slots (inputAt bytes))
          (binaryEntryArgs (inputAt bytes)) {} = .Trap st msg := by
        rw [initial_eq bytes eq]
        exact run
      obtain ⟨step, actual⟩ := moduleRuns_of_run_exhausted emitted closed exec read hit
      exact ⟨reports, heapExhaustionWitness step, actual⟩
    · contradiction
  · contradiction

open private ops from NatHeadroomBinary in
private theorem refutes {a : BinaryArtifact} {m : Wasm.Module}
    {idx : Nat} {abi : FirTalos.HostedAbi} {fuel : Nat}
    (bytes : Nat) (eq : bytes = wordModulus)
    (compiled : typedBinaryBackend.compile pow.program #[`zero] = .ok a)
    (exported : typedBinaryBackend.lookupExport a `zero = some (idx, abi))
    (decoded : decodeWasmModule a.bytes = .ok m)
    (low : linkedReportFinish a.linked + floorBytes ≤ frontier)
    (emitted : FirTalos.ExecSteps.Emitted m) (closed : m.imports = [])
    (hit : replay fuel m (binarySlots a) idx = true) :
    ¬ Correct binaryModel scalarPrimitives := by
  let art : CompiledArtifact typedBinaryBackend pow.program #[`zero] `zero :=
    ⟨a, idx, abi, compiled, exported⟩
  have room := Nat.lt_of_le_of_lt low (by decide : frontier < wordModulus)
  have machines : NatHost.PrivateNat pow := ops Nat.pow false rfl
  have hosts := NatHost.hosts (art := a) machines room
  have bound : binaryHeadroom a (NatHost.host pow) pow `zero powWide (inputAt bytes) :=
    ⟨⟨wordModulus - floorBytes - 8, by decide, by
      change frontier ≤ wordModulus - floorBytes - 8 + heapBytes powWide.rt.heap
      rw [pow_wide_charge]; decide⟩,
      scalarPrimitives, scalarPrimitives.meaning, hosts, NatHost.frugal machines room, pow_wide_small.1⟩
  obtain ⟨tr, ev, actual⟩ := exhausted bytes eq emitted closed hit
  have run : binaryRuns (NatHost.host pow) a idx (inputAt bytes) (.exhausted tr 0 ev) := by
    rw [binaryRuns, decoded]
    exact actual
  intro correct
  have meets := correct pow `zero #[`zero] accepted (by simp) art
    (private_call _ _ _) _ _ hosts
  exact meets.2.1 powWide (inputAt bytes) (pow_wide_legal binaryModel art accepted _)
    (related bytes eq art low) bound tr 0 ev ⟨_, run, rfl⟩

/-- Kernel-checked implication from the entire executable trial. The trial
itself is evaluated independently below. The proof uses the actual typed
export and the `NoExhaustionWithinHeadroom` conjunct of `Correct`. -/
theorem not_correct_of_replay {fuel : Nat} (witness : test fuel = true) :
    ¬ Correct binaryModel scalarPrimitives := by
  unfold test at witness
  split at witness
  · contradiction
  next a compiled =>
    split at witness
    next idx abi m exported decoded =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true] at witness
      exact refutes wordModulus rfl compiled exported decoded
        witness.1.1.1 witness.1.2 witness.1.1.2 witness.2
    · contradiction

-- Reproduction only. A successful fix should make this diagnostic false.
#guard test 64

end NatHeadroom.PowTrap
