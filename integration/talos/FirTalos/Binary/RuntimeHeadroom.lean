import FirTalos.Binary.RuntimeOperations
import FirTalos.Binary.RuntimeHeadroomEntry

/-!
# Binary resource safety for resident runtime operations

Use both conclusions of the dispatcher at the same layout and import
sites. The ordinary proof covers all binary behaviors. The second
instantiation excludes exhaustion within headroom. Both use the same
decoded memory, caller state and installed helpers.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.ExecSteps
open FirTalos.Resident.Reuse FirTalos.GenericTargetMachine
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentAllocator (setFrontierName)
open Headroom

private theorem bounded_invocation
    {R : Store Host → Store Unit → Prop} {n : Wasm.Module}
    {P : Prop} {fn : HostFn Host} {a a' : Store Host} {b : Store Unit}
    {args vs : List Value}
    (cap : ∀ {a b}, R a b → b.memoryCap n 0 = 65536)
    (rel : R a b) (ran : (boundedFn fn).invoke a args = .Return vs a') :
    fn.invoke a args = .Return vs a' ∧
      ((a'.host.runtime.heap.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) ∨ P) := by
  obtain ⟨real, bound⟩ := boundedFn_return.mp ran
  exact ⟨real, .inl ⟨bound, cap rel⟩⟩

/-- The bounded table supplies the strict address bound, while the related
store supplies the page limit. This covers both reasons why the linked
allocator could fail after a successful host allocation. -/
theorem room_callbacks {V : Type}
    {art : BinaryArtifact} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {start g : Nat}
    (alloc : Allocating n R view (fun _ => True) (fun _ => False) start g)
    (cap : ∀ {a b}, R a b → b.memoryCap n 0 = 65536) :
    AllocOpCallbacks art m n env (boundedEnv env) R view (fun _ => False) (fun _ => False) start g where
  allocCtor closed emitted mem32 fn adapt callAlloc allocAd found allocFnd imp res host :=
    operation_allocCtor_reuse_of_invocations alloc closed emitted mem32 fn adapt callAlloc allocAd
      found allocFnd imp res (boundedEnv_at host) (bounded_invocation cap) (fun _ _ bad => bad.elim)
  partialApply target desc descEmit closed emitted mem32 fn adapt callAlloc allocAd
      found allocFnd imp res host :=
    operation_partialApply_reuse_of_invocations alloc target desc descEmit closed emitted mem32 fn adapt
      callAlloc allocAd found allocFnd imp res (boundedEnv_at host) (bounded_invocation cap)
      (fun _ _ bad => bad.elim)
  box spec closed emitted mem32 callAlloc allocAd allocFnd adapt found imp res host :=
    operation_box_of_invocations alloc spec closed emitted mem32
      (fun _ => callAlloc) (fun _ => allocAd) (fun _ => allocFnd)
      adapt found imp res (boundedEnv_at host) (bounded_invocation cap) (fun _ _ bad => bad.elim)
  literal fn reuse closed emitted mem32 callAlloc allocAd allocFnd adapt found imp params res host :=
    operation_literal_of_invocations alloc fn reuse closed emitted mem32
      (fun _ => callAlloc) (fun _ => allocAd) (fun _ => allocFnd)
      adapt found imp params res (boundedEnv_at host) (bounded_invocation cap) (fun _ _ bad => bad.elim)

theorem roomOperations_of_core
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {code : Linker.Code} {ρ : Nat → Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (same : hosted.symbolic = art.source)
    (tables : Renaming.Tables art.source (prepare art.source) (reference art.source))
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (runtime : RuntimeOnly art.source)
    (exported : setFrontierName ∈ art.linked.exports)
    (shipped : Shipped art.source.closureDescriptors art.linked.functions)
    (installed : ∀ j l srcImp op q,
      (Linker.table (prepare art.source) art.linked code ρ).code j l q →
      art.source.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table (prepare art.source) art.linked code ρ).shape j) op q) :
    RoomOperations art hosted code ρ rows hosts init := by
  intro g start reading writing alloc
  exact operations_of_core_poly d same tables resolved runtime start exported shipped
    (by show heapBase ≤ linkedReportFinish art.linked; rw [start.finish]; decide)
    reading writing (fun rel => rel.1.dispatchEq) (fun rel => rel.1.descriptorsEq)
    (fun h op => bounded_operation h op) (room_callbacks alloc (fun rel => rel.2)) installed

/-- The full binary contract under exactly the installation and layout
hypotheses of the regular runtime refinement. It covers all related starts,
including callers whose initial reservation extends past the report area. -/
theorem binaryMeetsContract_regular_core
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {code : Linker.Code} {ρ : Nat → Nat}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (runtime : RuntimeOnly artifact.artifact.source)
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ)
    (regular : (mod.metaOf entry).initClass = .regular)
    (result : (artifact.abi : HostedAbi).results ≠ [])
    (installed : ∀ j l srcImp op q,
      (Linker.table (prepare artifact.artifact.source) artifact.artifact.linked code ρ).code j l q →
      artifact.artifact.source.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec artifact.artifact
        ((Linker.table (prepare artifact.artifact.source) artifact.artifact.linked code ρ).shape j)
        op q) :
    MeetsContract binaryModel artifact src tgt := by
  refine ⟨binaryArtifactRefines_regular_core artifact h accepted empty runtime layout regular result installed,
    runtime_headroom artifact h accepted empty runtime layout regular result ?_,
    binaryModel_validCutIsReal artifact src tgt⟩
  intro same tables hosts resolved rows decoded d input init _ _
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have exports := Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ compiled
  have setter : setFrontierName ∈ artifact.artifact.linked.exports := by
    rw [exports.2.2.1]
    simp [Fir.Wasm.Emit.ResidentLinker.allocatorExports]
  exact roomOperations_of_core d same tables resolved runtime setter (compiled_ships compiled) installed

end FirTalos.Linking
