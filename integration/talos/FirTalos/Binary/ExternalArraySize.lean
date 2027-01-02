module

public import FirTalos.Binary.ExternalArrayCode
public import FirTalos.Binary.ExternalArrayHeader
public import FirTalos.Binary.ExternalArrayReply
public import FirTalos.Binary.ExternalLiveGuard
public import FirTalos.Binary.ExternalOperations
public import FirTalos.ResidentArrayReads
public import FirTalos.Binary.LinkerCall
public import FirTalos.Binary.LinkerSameMemory
public import FirTalos.Binary.ExternalWordSource
public import FirTalos.ConcreteExternalAlignment
import all FirTalos.HostedCacheABI

/-!
# Array size at a linked external call

Use the physical arguments and the live source witness to simulate a
successful read in both store relations. The operation also accounts for
exhaustion. It makes no claim about a defined source refusal.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.HelperStays
open FirTalos.ResidentArrayReads FirTalos.Binary.CompiledTransport

private theorem physical_lane {k : AbiKind} {v : Wasm.Value} {x : LaneValue}
    (decoded : decodePhysicalLane k v = .ok x) :
    physicalOfLane (ConcreteValue.ofLaneValue x).toLaneValue = v := by
  unfold decodePhysicalLane at decoded
  generalize k.valueType = ty at decoded
  cases ty <;> cases v <;> cases decoded <;>
    simp [physicalOfLane, ConcreteValue.ofLaneValue, ConcreteValue.toLaneValue, Word32.ofUInt32]

/-- Decoding includes the physical values of erased arguments. -/
theorem physical_args_of_decode {i : Nat} {ks : List AbiKind} {vs : List Wasm.Value}
    {xs : List LaneValue} (decoded : decodePhysicalLanes i ks vs = .ok xs) :
    (xs.toArray.map ConcreteValue.ofLaneValue).toList.map
      (fun v => physicalOfLane v.toLaneValue) = vs := by
  simp only [Array.toList_map]
  induction ks generalizing i vs xs with
  | nil =>
    cases vs <;> simp only [decodePhysicalLanes] at decoded
    · cases decoded; rfl
    · cases decoded
  | cons k ks ih =>
    cases vs with
    | nil => cases decoded
    | cons v vs =>
      rw [decodePhysicalLanes] at decoded
      cases lane : decodePhysicalLane k v with
      | error e =>
        rw [lane] at decoded
        cases e <;> cases decoded
      | ok x =>
        cases tail : decodePhysicalLanes (i + 1) ks vs with
        | error e => rw [lane, tail] at decoded; cases decoded
        | ok ys =>
          rw [lane, tail] at decoded
          cases decoded
          simp only [List.map_cons, physical_lane lane, ih tail]

theorem arraySize_operation
    {mod : Spec.Module} {tables : ClosureTables} {op : ExternalOperation} {kind : AbiKind}
    {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {V : Type} {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {z : Shape} {l i g start : Nat} {imp : Wasm.ImportDecl}
    {sm : Fir.Wasm.Module} {helper actual : Fir.Wasm.Function} {tf : Wasm.Function}
    (name : op.name = `Array.size) (ordinary : op.isPanicCore = false)
    (store : ScalarStore (liveTarget mod tables (arrayHost mod)) start g R ends)
    (base : heapBase ≤ start)
    (row : helper = sizer ∨ helper = trustedSizer)
    (same : Same helper actual)
    (adapted : FirTalos.function sm actual = .ok tf)
    (closed : n.imports = []) (emitted : FirTalos.ExecSteps.Emitted n)
    (found : n.funcs[i]? = some tf)
    (imported : m.imports[l]? = some imp) (results : imp.results.length = 1)
    (host : env.funcs[l]? = some (externalFn op kind))
    (fault : ReadFault R ends (externalFn op kind)) :
    Operation m n env R view full ends z l [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  obtain ⟨lanes, x, out, world, obs, ev, decoded, ans, ok, rfl, rfl, rfl⟩ :=
    arraySize_liveCall_response_of_return (store.pinned rel) name ordinary ran
  obtain ⟨q, h, am, eq, wf, live, mem, vals⟩ := ok
  obtain ⟨resident, memory, mirror⟩ := store.mirror rel
  have ne : n.imports[i]? = none := by rw [closed]; rfl
  have body : n.funcs[i - n.imports.length]? = some tf := by rw [closed]; exact found
  have runs : ∀ {w : UInt32} {hdr : Header} {erased : Wasm.Value},
      HeaderAt b.mem w hdr → ArrayHeader w hdr →
      Wasm.TerminatesWith {} n i b (.i32 w :: erased :: tail)
        (fun final values => final = b ∧ values = .i32 (hdr.aux1 + hdr.aux1 + 1) :: tail) := by
    rcases row with rfl | rfl
    · exact fun head valid => size_runs (arraySize_adapted_of_same same adapted) ne body head valid
    · exact fun head _ => trusted_size_runs (trustedSize_adapted_of_same same adapted) ne body head
  have ans' := ans
  rw [eq] at ans'
  obtain ⟨rfl, rfl, rfl, erased, w, v, xs, rfl, run⟩ :=
    size_runs_mirrored (st := b) (env := {}) (module := n) (idx := i) (tail := tail)
      eq.symm wf mem live mirror base memory vals ans' runs
  have stack := physical_args_of_decode decoded
  simp only [Array.toList_map] at stack
  simp only at xs
  rw [xs] at stack
  subst args
  obtain ⟨fuel, all⟩ := run (physicalOfLane erased.toLaneValue)
  refine ⟨fuel, fun k ge => ?_⟩
  obtain ⟨values, final, exec, unchanged, value⟩ := all k ge
  subst final
  refine ⟨values, b, exec, ?_, ?_⟩
  · rw [results, value]; rfl
  · refine store.response rel rfl rfl (live_observe_none ?_)
    simp only [hostedServices, ConcreteExternalRequest.event, concreteExternalRequest, ordinary,
      Bool.false_eq_true, ↓reduceIte, name, List.map_toArray, ans]

/-- The resolved import has one result and is an ordinary external call. -/
def sizeImport (imp : Fir.Wasm.Import) : Bool :=
  match imp.key with
  | .external n =>
    if n == `Array.size then
      imp.signature.results.size == 1 && imp.externalTypes?.any (fun t => !t.isPanicCore)
    else true
  | .runtime _ => true

theorem size_helper_operation
    {art : BinaryArtifact} {hosted : FirTalos.HostedArtifact}
    {mod : Spec.Module} {tables : ClosureTables} {l : Nat} {helper : Fir.Wasm.Function}
    (row : helper = sizer ∨ helper = trustedSizer)
    (checked : art.source.imports.all sizeImport = true) :
    ScalarHelperOperation art hosted (liveTarget mod tables (arrayHost mod)) `Array.size l helper := by
  intro rows decoded hosts d same resolved imp srcImp orig impAt key i actual adapted
    sameFn adapt func g heap R ends store V view full z
  have mem : srcImp ∈ art.source.imports := same ▸ Array.mem_of_getElem? orig
  have ok := Array.all_eq_true_iff_forall_mem.mp checked srcImp mem
  obtain ⟨types, kind, host, metadata, results, _, hostAt, fn⟩ :=
    resolveHostsIn_external_at resolved orig key
  simp only [sizeImport, key, beq_self_eq_true, ↓reduceIte, metadata, Option.any_some,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  have len : imp.results.length = 1 := by
    have imports := (Linker.rows hosted.adaptedFromSource).imports
    rw [imports, List.getElem?_map, Array.getElem?_toList, orig] at impAt
    rw [← Option.some.inj impAt]
    simpa [FirTalos.importDecl] using ok.1
  cases kind with
  | none =>
    have bad := ok.1
    rw [results] at bad
    cases bad
  | some k =>
    let op : ExternalOperation := {
      name := `Array.size, paramTypes := types.params, resultType := types.result,
      signature := srcImp.signature, isPanicCore := types.isPanicCore }
    have hostFn : hosts.env.funcs[l]? = some (externalFn op k) := by
      simp [op, FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt, fn]
    have base : heapBase ≤ FirTalos.Binary.BinaryModel.linkedReportFinish art.linked := by rw [heap.finish]; decide
    exact arraySize_operation (op := op) rfl ok.2 store base row sameFn adapt
      (by simp [translated, d.closed]) (FirTalos.ExecSteps.functions_fit d.translated)
      func impAt len hostFn (array_readFault (op := op) store ok.2)

open FirTalos.Binary.ExternalWords
open private externalImport_resultKinds from FirTalos.HostedCacheABI

/-- The source declaration fixes the two facts used by the physical helper.
Other imports in the same module impose no further conditions here. -/
theorem sizeImport_of_source {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : ∀ d attr, mod.program.findDecl? `Array.size = some d →
      d.value = .extern attr → Spec.isPanicCore `Array.size attr = false ∧
      ImpureType.ofExpr? d.type = some .tagged) :
    art.source.imports.all sizeImport = true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro imp mem
  unfold sizeImport
  cases key : imp.key with
  | runtime => rfl
  | external n =>
    by_cases hit : n = `Array.size
    · subst n
      obtain ⟨d, attr, found, ext, imported⟩ := sourceExternal_of_key accepted compiled mem key
      obtain ⟨ordinary, ret⟩ := typed d attr found ext
      obtain ⟨id, metadata, _⟩ := externalImport_metadata imported
      have name : d.name = `Array.size := by
        rw [key] at id
        exact (ImportKey.external.inj id).symm
      have kinds := externalImport_resultKinds imported
      unfold resultKinds at kinds
      rw [abiKind?_eq_impureType_ofExpr? d.type _ ret] at kinds
      have out : imp.signature.results = #[.tagged] := by
        exact (Except.ok.inj kinds).symm
      simp [metadata, ext, name, ordinary, out]
    · simp [hit]

end FirTalos.Linking
