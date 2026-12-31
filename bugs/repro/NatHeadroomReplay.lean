import NatHeadroomBinary

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.BinaryModel FirTalos.Binary
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode

/-!
# Replay the remaining private arithmetic failures

Each `program-instance` here is a `retain-control` diagnostic. The same
Boolean given to the soundness theorem runs the Tier 3 compiler, decoder
and Talos interpreter. The replay uses the real export and initial bytes.
-/

namespace NatHeadroom.Replay

set_option autoImplicit false

/-- Only the prefix containing the arguments is materialized by the test.
In the logical initial state it is followed by zeros up to 2³². -/
-- Leave room for both the ordinary report and the experimental prefix.
def start := 34 * wasmPageBytes

def empty : MemoryState where
  memory := Array.replicate start 0
  heapCursor := start

def immediates (x y : Nat) (hx : x ≤ WordSize.bits32.maxTaggedPayload := by decide)
    (hy : y ≤ WordSize.bits32.maxTaggedPayload := by decide) : TargetInit where
  args := #[.word32 (.encodeImmediate x hx), .word32 (.encodeImmediate y hy)]
  world := 0
  hostAddrs := []
  state := { mem := empty }

def tagged := immediates 3 41
def intSeed := immediates (2^30) 1
def shiftSeed := immediates 1 31

def lent (s : MemoryState) (x y : Word32) : TargetInit where
  args := #[.word32 x, .word32 y]
  world := 0
  hostAddrs := [x, y]
  state := { mem := s }

def prepare (init : MemoryState) : Except ConcreteError TargetInit := do
  let (s, x) ← allocateLeaf init (.natural dividend)
  let (t, y) ← allocateLeaf (NatHost.pad s) (.natural (2^64+1))
  return lent t x y

def operands := prepare empty

def fill (seed : TargetInit) (bytes cursor : Nat) : TargetInit :=
  { seed with state := { seed.state with mem := NatHost.extend seed.state.mem bytes cursor } }

def initial (m : Wasm.Module) (slots : List Name) (seed : TargetInit) (cursor : Nat) : Wasm.Store Unit :=
  let base : Wasm.Store Unit := m.initialStore
  let mem := resetReportHeader
    {pages := max base.mem.pages ((wordModulus + wasmPageBytes - 1) / wasmPageBytes)
     bytes := fun i =>
       if i < wordModulus then (seed.state.mem.memory[i]?).getD 0 else base.mem.bytes i}
    (reportDescriptor m)
  installCaches slots seed.state.caches (syncInitialFrontier m { base with mem } cursor)

/-- Talos represents memory by a byte function. Do not construct a 4 GiB
Lean array to run the check. Prove the byte function, the page count, the
report reset and the frontier update agree with real initialization. -/
private theorem initial_eq {seed : TargetInit} {bytes : Nat}
    (eq : bytes = wordModulus) (fits : seed.state.mem.memory.size ≤ bytes)
    (m : Wasm.Module) (slots : List Name) (cursor : Nat) :
    binaryInitialStore m slots (fill seed bytes cursor) = initial m slots seed cursor := by
  have mem (base : Wasm.Mem) : loadMemory base (NatHost.extend seed.state.mem bytes cursor) =
      { pages := max base.pages ((wordModulus + wasmPageBytes - 1) / wasmPageBytes)
        bytes := fun i =>
          if i < wordModulus then (seed.state.mem.memory[i]?).getD 0 else base.bytes i } := by
    rw [loadMemory, NatHost.extend_size fits, ← eq]
    dsimp only
    congr 1
    funext i
    by_cases inPrefix : i < seed.state.mem.memory.size
    · simp [NatHost.extend, Array.getElem?_append, inPrefix, show i < bytes by omega]
    · have off : i - seed.state.mem.memory.size < bytes - seed.state.mem.memory.size ↔
          i < bytes := by omega
      simp only [NatHost.extend, Array.getElem?_append, ite_eq_right inPrefix,
        Array.getElem?_replicate, off, Array.getElem?_eq_none (Nat.le_of_not_gt inPrefix)]
      by_cases h : i < bytes <;> simp [h]
  rw [binaryInitialStore, initial]
  dsimp only [fill]
  rw [mem]
  rfl

def replay (fuel : Nat) (m : Wasm.Module) (slots : List Name)
    (idx : Nat) (seed : TargetInit) (cursor : Nat) : Bool :=
  match Wasm.run fuel m idx (initial m slots seed cursor) (binaryEntryArgs seed) {} with
  | .Trap s _ =>
    match readPanicReports s.mem (reportDescriptor m) with
    | .ok (_, false) => readFrontier m s 0 == exhaustedFrontier
    | _ => false
  | _ => false

/-- Compile and decode the unmodified artifact. The two size checks
justify placing the seed before the high frontier on this compilation. -/
def test (source : Spec.Module) (data : Except ConcreteError TargetInit) (left fuel : Nat) : Bool :=
  match typedBinaryBackend.compile source.program #[`zero], data with
  | .ok art, .ok seed =>
    match typedBinaryBackend.lookupExport art `zero, decodeWasmModule art.bytes with
    | some (idx, _), .ok m =>
      decide (linkedReportFinish art.linked ≤ start) &&
      decide (seed.state.mem.memory.size ≤ wordModulus - left) &&
      m.imports.isEmpty && m.funcs.all (fun fn => FirTalos.ExecSteps.fits 0 fn.body) &&
      replay fuel m (binarySlots art) idx seed (wordModulus - left)
    | _, _ => false
  | _, _ => false

private theorem exhausted {fuel idx cursor : Nat} {m : Wasm.Module} {slots : List Name}
    {seed : TargetInit} {bytes : Nat} (eq : bytes = wordModulus)
    (fits : seed.state.mem.memory.size ≤ bytes)
    (emitted : FirTalos.ExecSteps.Emitted m) (closed : m.imports = [])
    (hit : replay fuel m slots idx seed cursor = true) :
    ∃ tr ev, moduleRuns m slots idx (fill seed bytes cursor) (.exhausted tr seed.world ev) := by
  unfold replay at hit
  split at hit
  next st msg run =>
    split at hit
    next reports read =>
      have exec : Wasm.run fuel m idx (binaryInitialStore m slots (fill seed bytes cursor))
          (binaryEntryArgs (fill seed bytes cursor)) {} = .Trap st msg := by
        rw [initial_eq eq fits]
        exact run
      obtain ⟨step, actual⟩ := moduleRuns_of_run_exhausted emitted closed exec read hit
      exact ⟨reports, heapExhaustionWitness step, actual⟩
    · contradiction
  · contradiction

private theorem blank (art : BinaryArtifact) (b : ByteArray)
    (low : linkedReportFinish art.linked ≤ start) :
    binaryHeapRel art #[dead b] empty AddrMap.empty := by
  have pos : 0 < start := by decide
  have fits : start < wordModulus := by decide
  have size : empty.memory.size = start := Array.size_replicate
  have zero (i) (hi : i < start) : empty.memory[i]? = some 0 := by
    change (Array.replicate start (0 : UInt8))[i]? = some 0
    rw [Array.getElem?_replicate, ite_eq_left hi]
  have deadOnly (l : Nat) (c : Spec.HeapCell .bits32) (at_ : #[dead b][l]? = some c)
      (live : c.live = true) : False := by
    cases l with
    | zero =>
      change some (dead _) = some c at at_
      cases at_
      cases live
    | succ i =>
      rw [Array.getElem?_eq_none (show #[dead b].size ≤ i+1 from Nat.succ_le_succ (Nat.zero_le _))] at at_
      cases at_
  have valid : empty.FrontierInvariant :=
    ⟨by change start % 8 = 0; decide, Nat.le_of_eq size.symm,
     fun i _ bound => zero i (size ▸ bound)⟩
  have rel : HeapRel (ClosureTables.ofModule art.source) #[dead b] empty AddrMap.empty := by
    refine ⟨valid, pos, fun _ _ e => (nomatch e), ?_, ?_⟩
    · exact fun l c at_ live => (deadOnly l c at_ live).elim
    · exact fun l _ c _ _ _ _ _ _ at_ live => (deadOnly l c at_ live).elim
  exact ⟨[], rel, fun _ =>
    ⟨low, fits, le_trans (Nat.le_of_eq size) (Nat.le_of_lt fits), fun _ _ _ _ _ e => (nomatch e),
     .empty fits (fun n lt => zero n (lt_of_lt_of_le lt (by decide : heapBase ≤ start))),
     ⟨Nat.zero_le _, fun l c _ _ at_ live => (deadOnly l c at_ live).elim⟩,
     fun l c _ _ at_ live => (deadOnly l c at_ live).elim⟩⟩

private theorem tagged_related {source : Spec.Module} {b : ByteArray} {x y : Nat}
    {hx : x ≤ WordSize.bits32.maxTaggedPayload} {hy : y ≤ WordSize.bits32.maxTaggedPayload}
    (art : CompiledArtifact typedBinaryBackend source.program #[`zero] `zero)
    (low : linkedReportFinish art.artifact.linked ≤ start) :
    RelatedStart (binaryHeapRel art.artifact) art (powInput b x y hx hy) (immediates x y hx hy) := by
  refine ⟨rfl, AddrMap.empty, ⟨blank art.artifact _ low, ⟨rfl, fun i h => (Nat.not_lt_zero i h).elim⟩,
    ⟨rfl, fun i h => (Nat.not_lt_zero i h).elim⟩⟩, rfl, ?_⟩
  intro i hi _
  rcases i with _|_|k
  · exact .tagged x hx
  · exact .tagged y hy
  · change k + 2 < 2 at hi
    omega

private theorem operands_parts {init : MemoryState} {seed : TargetInit}
    (ready : prepare init = .ok seed) :
    ∃ s x t y, allocateLeaf init (.natural dividend) = .ok (s, x) ∧
      allocateLeaf (NatHost.pad s) (.natural (2^64+1)) = .ok (t, y) ∧ seed = lent t x y := by
  cases left : allocateLeaf init (.natural dividend) with
  | error => simp only [prepare, left, bind, Except.bind] at ready; contradiction
  | ok pair =>
    obtain ⟨s, x⟩ := pair
    cases right : allocateLeaf (NatHost.pad s) (.natural (2^64+1)) with
    | error => simp only [prepare, left, right, bind, Except.bind] at ready; contradiction
    | ok pair =>
      obtain ⟨t, y⟩ := pair
      simp only [prepare, left, right, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ready
      exact ⟨s, x, t, y, rfl, right, ready.symm⟩

open private bump padded from FirTalos.Binary.NatHost in
/-- Allocate the two lent inputs with the real leaf allocator. The caller
keeps one share of each. The dead source cell has no target address. -/
private theorem lent_related {seed : TargetInit} {source : Spec.Module} (b : ByteArray)
    (art : CompiledArtifact typedBinaryBackend source.program #[`zero] `zero)
    (low : linkedReportFinish art.artifact.linked ≤ start)
    (ready : operands = .ok seed) :
    RelatedStart (binaryHeapRel art.artifact) art (wideInput b dividend) seed := by
  have room := Nat.lt_of_le_of_lt (Nat.add_le_add_right low floorBytes)
    (by decide : start + floorBytes < wordModulus)
  obtain ⟨s, x, t, y, left, right, rfl⟩ := operands_parts (init := empty) ready
  have base := blank art.artifact b low
  have first : answerable (.leaf (.natural dividend)) = true := by decide
  have fx := allocateLeaf_placed base.choose_spec.1 first left
  have sx : s.heapCursor = start + 56 := fx.spent.trans (by
    change start + cellBytes (.natural dividend) = _
    rw [show cellBytes (.natural dividend) = 56 by decide +kernel])
  have page0 : empty.memory.size % wasmPageBytes = 0 := by
    rw [show empty.memory.size = start from Array.size_replicate]
    decide
  have rel := bump base page0 first left (by rw [sx]; decide)
  obtain ⟨mid, page⟩ := padded rel room
  have second : answerable (.leaf (.natural (2^64+1))) = true := by decide
  have fy := allocateLeaf_placed mid.choose_spec.1 second right
  have fit : t.heapCursor < wordModulus := by
    rw [fy.spent, show (NatHost.pad s).heapCursor = s.heapCursor from rfl, sx,
      show cellBytes (.natural (2^64+1)) = 48 by decide +kernel]
    decide
  have final := bump mid page second right fit
  let am := (AddrMap.empty.extend 1 x).extend 2 y
  have one : am 1 = some x := by simp [am, AddrMap.extend]
  have two : am 2 = some y := by simp [am]
  refine ⟨rfl, am, ⟨final, ⟨rfl, fun i h => (Nat.not_lt_zero i h).elim⟩, rfl, ?_⟩, rfl, ?_⟩
  · intro i hi _
    rcases i with _|_|k
    · exact ⟨one, fx.heap⟩
    · exact ⟨two, fy.heap⟩
    · change k + 2 < 2 at hi
      omega
  · intro i hi _
    rcases i with _|_|k
    · exact .heap _ _ one fx.heap
    · exact .heap _ _ two fy.heap
    · change k + 2 < 2 at hi
      omega

/-- Extending a prefix leaves all addresses and host shares unchanged. -/
private theorem extend_start {source : Spec.Module} {input : SourceInput} {seed : TargetInit}
    {art : CompiledArtifact typedBinaryBackend source.program #[`zero] `zero}
    {bytes cursor : Nat} (eq : bytes = wordModulus)
    (ready : RelatedStart (binaryHeapRel art.artifact) art input seed)
    (size : seed.state.mem.memory.size ≤ cursor) (fits : cursor < wordModulus)
    (aligned : cursor % 8 = 0) :
    RelatedStart (binaryHeapRel art.artifact) art input (fill seed bytes cursor) := by
  obtain ⟨world, am, state, args⟩ := ready
  have inv := state.heap.choose_spec.1.frontier
  have limit := Nat.le_trans inv.cursorInBounds size
  exact ⟨world, am, ⟨NatHost.extend_related state.heap (by omega) (by omega)
    limit (by omega) fits aligned, state.caches, state.host⟩, args⟩

private def Prepared (source : Spec.Module) (input : SourceInput)
    (data : Except ConcreteError TargetInit) : Prop :=
  ∀ (art : CompiledArtifact typedBinaryBackend source.program #[`zero] `zero),
    linkedReportFinish art.artifact.linked ≤ start →
    ∀ seed, data = .ok seed → RelatedStart (binaryHeapRel art.artifact) art input seed

/-- The wrapper has a single private scalar primitive. For every well-formed
request its actual table host uses the leaf branch, including for Int.mul. -/
private theorem table_hosts {name : Name} {borrow : Bool} (ordinary : isArrayRead name = false)
    (art : BinaryArtifact) :
    Hosts (call name borrow) tablePrimitives (binaryHostRel art) scalarPrimitives.meaning
      (tableHostIn (call name borrow)) := by
  have only (q : Spec.Request .bits32) (wf : q.wellFormed (call name borrow)) :
      isArrayRead q.name = false ∧ q.publicIO = false := by
    obtain ⟨_, d, found, ext, _, _, pub, _⟩ := wf
    refine ⟨?_, pub.symm⟩
    unfold Program.findDecl? at found
    have named := Array.find?_some found
    change (d.name == q.name) = true at named
    rw [beq_iff_eq] at named
    have mem := Array.mem_of_find?_eq_some found
    simp [call, Spec.Module.ofProgram] at mem
    rcases mem with rfl | rfl
    · cases ext
    · rw [← named]
      exact ordinary
  refine ⟨scalarPrimitives.admissible _, ?_, ?_⟩
  · intro q h w wf _
    simp only [tablePrimitives, Contract.Primitives.select, (only _ wf).1, Bool.false_eq_true, ↓reduceIte]
  intro q h s am args w wf _ live rel vals
  simp only [tableHostIn, (only _ wf).1, Bool.false_eq_true, ↓reduceIte]
  rcases leafHostIn_agrees (call name borrow) scalarTable w wf live rel.heap vals with
    ⟨r, src, tgt⟩ | ⟨c, fine, src, tgt⟩
  · rw [show scalarPrimitives.meaning q h w = .refuse r from src, tgt]
  rw [show scalarPrimitives.meaning q h w = .ok (build h c).2 (build h c).1 w from src, tgt]
  rcases answerIn_related rel w fine with ⟨e, out, _⟩ | ⟨x, t, am', out, size, ext, next, val, _⟩
  · exact .inl ⟨e, out⟩
  · exact .inr ⟨x, t, am', none, out, size, ext, next, val, by simp [(only _ wf).2]⟩

private theorem refutes {a : BinaryArtifact} {m : Wasm.Module}
    {idx : Nat} {abi : FirTalos.HostedAbi} {fuel cursor : Nat}
    {source : Spec.Module} {input : SourceInput} {data : Except ConcreteError TargetInit}
    {seed : TargetInit} (bytes : Nat) (eq : bytes = wordModulus)
    (accepted : Accepted source `zero)
    (privateCall : ∀ imports, PublicImported source imports)
    {host : TargetOracle}
    (laws : ∀ art, Hosts source tablePrimitives (binaryHostRel art) scalarPrimitives.meaning host)
    (legal : Legal source input)
    (small : SmallRun source scalarPrimitives.meaning `zero input)
    (ready : Prepared source input data)
    (fits : cursor < wordModulus) (aligned : cursor % 8 = 0)
    (budget : cursor ≤ wordModulus - floorBytes - 8 + heapBytes input.rt.heap)
    (compiled : typedBinaryBackend.compile source.program #[`zero] = .ok a)
    (built : data = .ok seed)
    (exported : typedBinaryBackend.lookupExport a `zero = some (idx, abi))
    (decoded : decodeWasmModule a.bytes = .ok m)
    (low : linkedReportFinish a.linked ≤ start) (size : seed.state.mem.memory.size ≤ cursor)
    (emitted : FirTalos.ExecSteps.Emitted m) (closed : m.imports = [])
    (hit : replay fuel m (binarySlots a) idx seed cursor = true) :
    (¬ Correct binaryModel scalarPrimitives) ∧ (¬ Correct binaryModel tablePrimitives) := by
  let art : CompiledArtifact typedBinaryBackend source.program #[`zero] `zero :=
    ⟨a, idx, abi, compiled, exported⟩
  have hosts := laws a
  have bound : binaryHeadroom scalarPrimitives.meaning source `zero input (fill seed bytes cursor) :=
    ⟨⟨wordModulus - floorBytes - 8, by decide, budget⟩, small⟩
  have related := extend_start (source := source) eq (ready art low seed built) size fits aligned
  obtain ⟨tr, ev, actual⟩ := exhausted eq (by omega) emitted closed hit
  have run : binaryRuns host a idx (fill seed bytes cursor)
      (.exhausted tr seed.world ev) := by
    rw [binaryRuns, decoded]
    exact actual
  suffices fail : ∀ {prims}, Hosts source prims (binaryHostRel a) scalarPrimitives.meaning host →
      ¬ Correct binaryModel prims from
    ⟨fail ⟨hosts.admissible, fun _ _ _ _ _ => rfl, hosts.related⟩, fail hosts⟩
  intro prims laws' correct
  have meets := correct source `zero #[`zero] accepted (by simp) art (privateCall _) _ _ laws'
  exact meets.2.1 input _ (legal binaryModel art accepted _) related bound tr seed.world ev ⟨_, run, rfl⟩

private theorem not_correct {source : Spec.Module} {input : SourceInput}
    {data : Except ConcreteError TargetInit} {left fuel : Nat}
    (accepted : Accepted source `zero)
    (privateCall : ∀ imports, PublicImported source imports)
    {host : TargetOracle}
    (laws : ∀ art, Hosts source tablePrimitives (binaryHostRel art) scalarPrimitives.meaning host)
    (legal : Legal source input)
    (small : SmallRun source scalarPrimitives.meaning `zero input)
    (ready : Prepared source input data)
    (fits : wordModulus - left < wordModulus)
    (aligned : (wordModulus - left) % 8 = 0)
    (budget : wordModulus - left ≤ wordModulus - floorBytes - 8 + heapBytes input.rt.heap)
    (witness : test source data left fuel = true) :
    (¬ Correct binaryModel scalarPrimitives) ∧ (¬ Correct binaryModel tablePrimitives) := by
  unfold test at witness
  split at witness
  next _ _ seed compiled =>
    split at witness
    next idx abi m exported decoded =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true] at witness
      exact refutes wordModulus rfl accepted privateCall laws legal small ready fits aligned budget
        compiled rfl exported decoded witness.1.1.1.1 witness.1.1.1.2 witness.1.2 witness.1.1.2 witness.2
    · contradiction
  · contradiction

/-! ## Acceptance of each real wrapper -/

private theorem got {α : Type} {opt : Option α} {u : α} (h : opt = some u) (msg : String) :
    Spec.RC.get opt msg = .ok ⟨u, h⟩ := by cases h; rfl

/-- The declarations have identical shape for every primitive tested.
Keep the proof about the checker common and evaluate only four facts
about the concrete name and borrowing flags. -/
private theorem accepted_of (name : Name) (borrow : Bool)
    (yes : Spec.checkModule .bits32 (call name borrow) = true)
    (reached : Spec.RC.reach (call name borrow) 3 [`zero] [`zero] = [name, `zero])
    (callee : (Spec.RC.checkDecl true .bits32 (call name borrow) [name, `zero] name).isOk = true)
    (entry : (Spec.RC.checkDecl true .bits32 (call name borrow) [name, `zero] `zero).isOk = true)
    (unrefined : Unrefined.unrefined (call name borrow) `zero = true) :
    Accepted (call name borrow) `zero := by
  refine .of_tier1 ?_ unrefined
  let names := [name, `zero]
  change (Spec.RC.checkDecl true .bits32 _ names _).isOk = true at callee entry
  change Spec.RC.reach (call name borrow) ((call name borrow).program.decls.size + 1)
    [`zero] [`zero] = names at reached
  have all : (Spec.RC.checkAll true .bits32 (call name borrow) names names).isOk = true := by
    cases c : Spec.RC.checkDecl true .bits32 (call name borrow) names name with
    | error => rw [c] at callee; cases callee
    | ok =>
      cases e : Spec.RC.checkDecl true .bits32 (call name borrow) names `zero with
      | error => rw [e] at entry; cases entry
      | ok =>
        change (Spec.RC.checkAll _ _ _ names [name, `zero]).isOk = true
        simp only [Spec.RC.checkAll, c, e, Bind.bind, Except.bind, pure, Except.pure]
        rfl
  have valid : 0 < (call name borrow).program.decls.size := Nat.zero_lt_succ 1
  have found : (call name borrow).program.findDecl? `zero = some (call name borrow).program.decls[0] := rfl
  have ty : ImpureType.ofExpr? (call name borrow).program.decls[0].type = some .tobject := rfl
  have ne : (call name borrow).program.decls[0].params.isEmpty = false := rfl
  have mem : `zero ∈ names := by simp [names]
  have ini : (call name borrow).initOrder = [] := rfl
  cases a : Spec.RC.checkAll true .bits32 (call name borrow) names names with
  | error => rw [a] at all; cases all
  | ok =>
    have checked : ∃ p, Spec.RC.checkAll true .bits32 (call name borrow)
        (Spec.RC.reach (call name borrow) ((call name borrow).program.decls.size + 1) [`zero] [`zero])
        (Spec.RC.reach (call name borrow) ((call name borrow).program.decls.size + 1) [`zero] [`zero]) = .ok p := by
      rw [reached]; exact ⟨_, a⟩
    obtain ⟨_, checked⟩ := checked
    simp only [Spec.checkTier1Ownership, Spec.checkWith, yes, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Spec.RC.certify, Spec.RC.require, ini, ne, ↓reduceDIte, Bind.bind, Except.bind, pure,
      Except.pure, got found, got ty, checked, reached, mem]

local macro "check_call" : tactic => `(tactic| (
  apply accepted_of
  · cbv
  · rw [Spec.RC.reach]; cbv
  · cbv
  · decide +kernel
  · exact Unrefined.unrefined_of_program (by decide_cbv)))

set_option maxHeartbeats 3200000 in
private theorem accepted_pow : Accepted (call ``Nat.pow false) `zero := by check_call

set_option maxHeartbeats 3200000 in
private theorem accepted_div : Accepted (call ``Nat.div true) `zero := by check_call

set_option maxHeartbeats 3200000 in
private theorem accepted_mod : Accepted (call ``Nat.mod true) `zero := by check_call

/-- Kernel-checked implications from independent replays to the
failure of the no-exhaustion clause. Each test includes compilation, typed
lookup, decoding, the initial image, and the actual Talos execution. -/
theorem power_not_correct {fuel : Nat} (hit : test pow (.ok tagged) 64 fuel = true) :
    (¬ Correct binaryModel scalarPrimitives) ∧ (¬ Correct binaryModel tablePrimitives) := by
  refine not_correct (source := pow) (input := powWide) accepted_pow
    (private_call _ _) (table_hosts (name := ``Nat.pow) (borrow := false) rfl)
    pow_wide_legal pow_wide_small.1 ?_
    (by decide) (by decide) (by rw [pow_wide_charge]; decide) hit
  intro art low seed ready
  cases ready
  exact tagged_related (source := pow) art low

theorem division_not_correct {fuel : Nat} (hit : test div operands 64 fuel = true) :
    (¬ Correct binaryModel scalarPrimitives) ∧ (¬ Correct binaryModel tablePrimitives) := by
  refine not_correct (source := div) (input := divWide) accepted_div
    (private_call _ _) (table_hosts (name := ``Nat.div) (borrow := true) rfl)
    div_wide_legal div_wide_small.1 ?_
    (by decide) (by decide) (by rw [div_wide_charge]; decide) hit
  exact fun art low _ ready => lent_related (source := div) _ art low ready

theorem remainder_not_correct {fuel : Nat} (hit : test mod operands 8 fuel = true) :
    (¬ Correct binaryModel scalarPrimitives) ∧ (¬ Correct binaryModel tablePrimitives) := by
  refine not_correct (source := mod) (input := modWide) accepted_mod
    (private_call _ _) (table_hosts (name := ``Nat.mod) (borrow := true) rfl)
    mod_wide_legal mod_wide_small.1 ?_
    (by decide) (by decide) (by rw [mod_wide_charge]; decide) hit
  exact fun art low _ ready => lent_related (source := mod) _ art low ready

set_option maxHeartbeats 3200000 in
private theorem accepted_int : Accepted (call ``Int.mul true) `zero := by check_call

set_option maxHeartbeats 3200000 in
private theorem accepted_shift : Accepted (call ``Nat.shiftLeft true) `zero := by check_call

/-- All host, input and budget premises are proved. The remaining Boolean
executes the real compiler, decoder and marked-exhaustion replay. -/
theorem int_not_correct {fuel : Nat} (hit : test intMul (.ok intSeed) 8 fuel = true) :
    (¬ Correct binaryModel scalarPrimitives) ∧ (¬ Correct binaryModel tablePrimitives) := by
  refine not_correct (source := intMul) (input := intStart) accepted_int (private_call _ _)
    (table_hosts (name := ``Int.mul) (borrow := true) rfl) int_legal int_small.1 ?_
    (by decide) (by decide) (by rw [int_charge]; decide) hit
  intro art low seed ready
  cases ready
  exact tagged_related (source := intMul) art low

theorem shift_not_correct {fuel : Nat} (hit : test shift (.ok shiftSeed) 64 fuel = true) :
    (¬ Correct binaryModel scalarPrimitives) ∧ (¬ Correct binaryModel tablePrimitives) := by
  refine not_correct (source := shift) (input := shiftStart) accepted_shift (private_call _ _)
    (table_hosts (name := ``Nat.shiftLeft) (borrow := true) rfl) shift_legal shift_small.1 ?_
    (by decide) (by decide) (by rw [shift_charge]; decide) hit
  intro art low seed ready
  cases ready
  exact tagged_related (source := shift) art low

/-- Compare the table host from the same seed before extending the store
to the boundary. The five replies must fit in their result space alone. -/
private def hostCost (m : Spec.Module) (data : Except ConcreteError TargetInit) : Option Nat := do
  let seed ← data.toOption
  let op ← m.program.decls[1]?
  let s := seed.state.mem
  match tableHostIn m op.name seed.args s seed.world with
  | .ok (.word32 _) next _ _ => some (next.heapCursor - s.heapCursor)
  | _ => none

#guard hostCost intMul (.ok intSeed) == some 0
#guard hostCost shift (.ok shiftSeed) == some 40
#guard hostCost pow (.ok tagged) == some 48
#guard hostCost div operands == some 48
#guard hostCost mod operands == some 0

/-- Check that an unmodified compilation returns the exact immediate or
single-limb natural result at the counterexample's frontier with no extra
allocation and no panic reports. -/
def returns (source : Spec.Module) (data : Except ConcreteError TargetInit)
    (left expected fuel : Nat) : Bool := Id.run do
  let .ok art := typedBinaryBackend.compile source.program #[`zero] | return false
  let .ok seed := data | return false
  let some (idx, _) := typedBinaryBackend.lookupExport art `zero | return false
  let .ok m := decodeWasmModule art.bytes | return false
  let cursor := wordModulus - left
  unless linkedReportFinish art.linked ≤ start && seed.state.mem.memory.size ≤ cursor &&
      m.imports.isEmpty && m.funcs.all (fun fn => FirTalos.ExecSteps.fits 0 fn.body) do
    return false
  let before := initial m (binarySlots art) seed cursor
  let .Success [.i32 addr] st :=
    Wasm.run fuel m idx before (binaryEntryArgs seed) {} | return false
  let .ok (reports, false) := readPanicReports st.mem (reportDescriptor m) | return false
  unless reports.isEmpty do return false
  if expected ≤ maxImmediatePayload then
    return addr.toNat == 2 * expected + 1 && readFrontier m st 0 == cursor
  let word := fun off => st.mem.read32 (addr + UInt32.ofNat off)
  let low := st.mem.read64 (addr + UInt32.ofNat headerBytes)
  return addr.toNat == cursor && readFrontier m st 0 == cursor + 40 &&
    word headerKindOffset == ObjectKind.natural.code && word headerFlagsOffset == liveFlag &&
    word headerRefCountOffset == 1 && word headerAllocationBytesOffset == 40 &&
    word headerAux0Offset == bigNaturalMarker && word headerAux1Offset == 1 &&
    word headerAux2Offset == 0 && word headerAux3Offset == 0 &&
    low.toNat == expected

-- Fixed fallbacks now return exact results at the original counterexample margins.
#guard returns intMul (.ok intSeed) 8 (2 ^ 30) 128
#guard returns shift (.ok shiftSeed) 64 (2 ^ 31) 128

-- Remaining wide fallbacks. A successful fix should make these false.
#guard test pow (.ok tagged) 64 64
#guard test div operands 64 512
#guard test mod operands 8 512

end NatHeadroom.Replay
