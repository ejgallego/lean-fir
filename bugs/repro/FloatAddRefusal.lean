import FirTalos.Binary.BinaryModel
import Fir.Compiler.ContractProbes
import Fir.Compiler.PrimitiveHost

/-!
# A private floating-point call returns where the scalar oracle refuses

This `program-instance` is a `retain-control` diagnostic. The theorem uses the
closed Boolean evaluated by `#guard` as a hypothesis. The kernel checks the
implication without evaluating the compiler and interpreter.
-/

open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.ContractProbes Fir.Compiler.Primitives
open Lean.Compiler.LCNF.ImpureType (float)

namespace FloatProbe

def source : Spec.Module :=
  Spec.Module.ofProgram (externCall `Float.add [float, float] float)
    (fun _ => {publicIO := false})

theorem private_imports (imports : List Name) : PublicImported source imports := by
  intro _ _ _ _ _ pub
  cases pub

def request : Spec.Request .bits32 :=
  { name := `Float.add
    params := source.program.decls[1]!.params
    result := .scalar .float
    args := #[.scalar (.float 0x3ff0000000000000), .scalar (.float 0x4000000000000000)]
    publicIO := false
    attr := ⟨[]⟩
    resultMode := .owned }

#guard !residentExtern source.program.decls[1]!
#guard request.typed #[]
#guard match scalarPrimitives.meaning request #[] 0 with
  | .refuse "unsupported arguments" => true
  | _ => false

open Fir.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.BinaryModel FirTalos.Binary
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode

def input : SourceInput := ⟨request.args, [], {}⟩

def outcome := Spec.atTime source (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
      (Spec.start source `zero input.args input.rt) 7

#guard match outcome with
  | .inl (.definedFail #[] 0 (.externalRefusal `Float.add "unsupported arguments")) => true
  | _ => false

def rejected : Bool :=
  match outcome with
  | .inl (.definedFail _ _ _) => true
  | _ => false

def start := 2 * wasmPageBytes

def init : TargetInit where
  args := #[.float64 0x3ff0000000000000, .float64 0x4000000000000000]
  hostAddrs := []
  world := 0
  state := { mem := {memory := Array.replicate start 0, heapCursor := start} }

def returned (m : Wasm.Module) (slots : List Name) (idx fuel : Nat) : Bool :=
  match Wasm.run fuel m idx (binaryInitialStore m slots init) (binaryEntryArgs init) {} with
  | .Success [.f64 u] s =>
    match readPanicReports s.mem (reportDescriptor m) with
    | .ok (_, false) => u == 0x4008000000000000
    | _ => false
  | _ => false

def test (fuel : Nat) : Bool :=
  match typedBinaryBackend.compile source.program #[`zero] with
  | .ok art =>
    match typedBinaryBackend.lookupExport art `zero, decodeWasmModule art.bytes with
    | some (idx, _), .ok m =>
      decide (linkedReportFinish art.linked ≤ start) &&
      m.imports.isEmpty && m.funcs.all (fun fn => FirTalos.ExecSteps.fits 0 fn.body) &&
      returned m (binarySlots art) idx fuel
    | _, _ => false
  | _ => false

def empty : MemoryState := init.state.mem

private theorem blank (art : BinaryArtifact)
    (low : linkedReportFinish art.linked ≤ start) :
    binaryHeapRel art #[] empty AddrMap.empty := by
  have pos : 0 < start := by decide
  have fits : start < wordModulus := by decide
  have size : empty.memory.size = start := Array.size_replicate
  have zero (i) (hi : i < start) : empty.memory[i]? = some 0 := by
    change (Array.replicate start (0 : UInt8))[i]? = some 0
    rw [Array.getElem?_replicate, ite_eq_left hi]
  have deadOnly (l : Nat) (c : Spec.HeapCell .bits32) (at_ : #[][l]? = some c)
      (live : c.live = true) : False := by
    simp at at_
  have valid : empty.FrontierInvariant :=
    ⟨by change start % 8 = 0; decide, Nat.le_of_eq size.symm,
     fun i _ bound => zero i (size ▸ bound)⟩
  have rel : HeapRel (ClosureTables.ofModule art.source) #[] empty AddrMap.empty := by
    refine ⟨valid, pos, fun _ _ e => (nomatch e), ?_, ?_⟩
    · exact fun l c at_ live => (deadOnly l c at_ live).elim
    · exact fun l _ c _ _ _ _ _ _ at_ live => (deadOnly l c at_ live).elim
  exact ⟨[], ⟨rel, fun _ _ e => (nomatch e)⟩, fun _ =>
    ⟨low, fits, le_trans (Nat.le_of_eq size) (Nat.le_of_lt fits), fun _ _ e => (nomatch e),
     .empty fits (fun n lt => zero n (lt_of_lt_of_le lt (by decide : heapBase ≤ start))),
     ⟨Nat.zero_le _, fun l c _ _ at_ live => (deadOnly l c at_ live).elim⟩,
     fun l c _ _ at_ live => (deadOnly l c at_ live).elim⟩⟩

private theorem related (art : CompiledArtifact typedBinaryBackend source.program #[`zero] `zero)
    (low : linkedReportFinish art.artifact.linked ≤ start) :
    RelatedStart (binaryHeapRel art.artifact) art input init := by
  refine ⟨rfl, AddrMap.empty, ⟨blank art.artifact low, ⟨rfl, fun i h => (Nat.not_lt_zero i h).elim⟩,
    ⟨rfl, fun i h => (Nat.not_lt_zero i h).elim⟩⟩, rfl, ?_⟩
  intro i hi _
  rcases i with _|_|k
  · exact .float 0x3ff0000000000000
  · exact .float 0x4000000000000000
  · change k + 2 < 2 at hi
    omega

private theorem roots : Spec.Roots.arguments {} source `zero input.args = {} := by
  have valid : 0 < source.program.decls.size := Nat.zero_lt_succ 1
  have decl : source.program.findDecl? `zero = some source.program.decls[0] := rfl
  unfold Spec.Roots.arguments
  rw [decl]
  change ((#[(⟨⟨.num `x 0⟩, `x, float, false⟩ : Spec.Param), ⟨⟨.num `x 1⟩, `x, float, false⟩].zip
    input.args).foldl (fun r p => Spec.Roots.add r p.2 p.1.borrow) {}) = {}
  rw [← Array.foldl_toList, Array.toList_zip]
  rfl

private theorem args : Spec.EntryArgs source `zero input.args input.base := by
  constructor
  · refine ⟨_, rfl, ?_⟩
    refine .cons (t := .scalar .float) ?_ ?_ (.cons (t := .scalar .float) ?_ ?_ .nil) <;> rfl
  · intro l h
    change l ∈ (Spec.Roots.arguments {} source `zero input.args).borrowed at h
    rw [roots] at h
    cases h

private theorem owned :
    Spec.Owned source (Spec.start source `zero input.args input.rt) [] Spec.noSlots input.base := by
  refine ⟨rfl, ?_⟩
  change Spec.Ownership source input.rt (Spec.Roots.arguments {} source `zero input.args) _
  rw [roots]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨fun _ => 0, ?_⟩⟩
  · intro l h; cases h
  · intro l h; cases h
  · intro g h; cases h
  · intro l c f; change (#[] : Spec.Heap .bits32)[l]? = some c at f; simp at f
  · intro l j h; cases h
  · intro l c _ _ _ f; change (#[] : Spec.Heap .bits32)[l]? = some c at f; simp at f

/-- The wrapper has just one external declaration. Every well-formed request
to it is refused by both oracles, so no successful host step needs a new heap. -/
private theorem hosts {H : HeapRelation} {tables : ClosureTables}
    (get : ∀ {h s am}, H h s am → HeapRel tables h s am) :
    Hosts source scalarPrimitives H scalarPrimitives.meaning (leafHost source scalarTable) := by
  refine ⟨scalarPrimitives.admissible _, fun _ _ _ _ _ => rfl, ?_⟩
  intro q h s am argv w wf typed live rel vals
  rcases leafHost_agrees source scalarTable w wf live (get rel) vals with
    ⟨r, refused, e⟩ | ⟨c, _, success, _⟩
  · change scalarPrimitives.meaning q h w = .refuse r at refused
    rw [refused]
    exact e
  · obtain ⟨_, d, found, ext, _⟩ := wf
    have name : q.name = `Float.add := by
      unfold Program.findDecl? at found
      have mem := Array.mem_of_find?_eq_some found
      have eq := Array.find?_some found
      simp only [source, Spec.Module.ofProgram, externCall, Array.mem_def, List.mem_cons,
        List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · cases ext
      · exact (eq_of_beq eq).symm
    have no : scalarTable q.name = (fun _ => none) := by rw [name]; funext xs; rfl
    change leafMeaning (scalarTable q.name) q h w = _ at success
    rw [no] at success
    simp [leafMeaning] at success
    split at success <;> contradiction

private theorem actual {m : Wasm.Module} {idx fuel : Nat} {slots : List Name}
    (emitted : FirTalos.ExecSteps.Emitted m)
    (hit : returned m slots idx fuel = true) :
    ∃ tr w v, moduleRuns m slots idx init (.terminates tr w v) := by
  unfold returned at hit
  split at hit
  next u s run =>
    split at hit
    next reports read =>
      exact ⟨_, _, _, moduleRuns_of_run_success emitted run read (concreteVal := .float64 u) rfl⟩
    · contradiction
  · contradiction

private theorem refutes {a : BinaryArtifact} {m : Wasm.Module}
    {idx fuel : Nat} {abi : FirTalos.HostedAbi}
    (accepted : Accepted source `zero) (wf : Spec.checkModule .bits32 source)
    (failed : rejected = true)
    (compiled : typedBinaryBackend.compile source.program #[`zero] = .ok a)
    (exported : typedBinaryBackend.lookupExport a `zero = some (idx, abi))
    (decoded : decodeWasmModule a.bytes = .ok m)
    (low : linkedReportFinish a.linked ≤ start)
    (emitted : FirTalos.ExecSteps.Emitted m)
    (hit : returned m (binarySlots a) idx fuel = true) :
    ¬ Correct binaryModel scalarPrimitives := by
  let art : CompiledArtifact typedBinaryBackend source.program #[`zero] `zero :=
    ⟨a, idx, abi, compiled, exported⟩
  have law := hosts (H := binaryHeapRel a) (tables := ClosureTables.ofModule a.source)
    (fun ⟨_, h⟩ => h.1.1)
  obtain ⟨tr, w, v, result⟩ := actual emitted hit
  have run : binaryRuns (leafHost source scalarTable) a idx init (.terminates tr w v) := by
    rw [binaryRuns, decoded]
    exact result
  intro correct
  have meets := correct source `zero #[`zero] accepted (by simp) art (private_imports _) _ _ law
  obtain ⟨b, ⟨_, raw, runs, post⟩, refines⟩ := meets.1.allRelatedRefine input init
    ⟨binaryModel.abi art wf, rfl, args, owned, (fun _ h => by cases h), .inl rfl,
      ⟨_, _, blank a low⟩⟩ (related art low) _ ⟨_, run, rfl⟩
  unfold rejected at failed
  split at failed
  next trace world failure eq =>
    have early : Spec.Runs source (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        (Spec.start source `zero input.args input.rt)
        (.definedFail trace world failure) := .finite (n := 7) eq
    cases early.unique runs
    change b = .definedFail _ _ _ at post
    subst b
    exact refines
  · contradiction

def replay : Bool :=
  (Spec.checkTier1Ownership .bits32 source `zero).isOk &&
    Spec.checkModule .bits32 source && rejected && test 128

#guard replay

/-- All related starts must refine the source, independently of headroom. -/
theorem not_correct (hit : replay = true) : ¬ Correct binaryModel scalarPrimitives := by
  simp only [replay, Bool.and_eq_true] at hit
  obtain ⟨⟨⟨ok, wf⟩, fail⟩, witness⟩ := hit
  have accepted : Accepted source `zero := by
    cases e : Spec.checkTier1Ownership .bits32 source `zero with
    | ok _ => exact e
    | error _ => rw [e] at ok; cases ok
  unfold test at witness
  split at witness
  next a compiled =>
    split at witness
    next idx abi m exported decoded =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at witness
      exact refutes accepted wf fail compiled exported decoded witness.1.1.1 witness.1.2 witness.2
    · contradiction
  · contradiction

#print axioms not_correct
end FloatProbe

/-- Emit the same artifact for the independent engine check. -/
def main : IO Unit := do
  let .ok art := FirTalos.Binary.BinaryModel.typedBinaryBackend.compile FloatProbe.source.program #[`zero]
    | throw (IO.userError "Float.add compilation failed")
  IO.FS.writeBinFile ".deps/FloatAddRefusal.wasm" art.bytes
