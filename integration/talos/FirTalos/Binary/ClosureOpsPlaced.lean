import FirTalos.Binary.ClosureMatchTraps
import FirTalos.Binary.ClosurePlacedHits
import FirTalos.Binary.ClosureLayout
import FirTalos.Binary.ClosureReuseTraps
import FirTalos.Binary.ClosureProjWalk
import FirTalos.Binary.ClosureMatchWalk

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap hiding offset
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open FirTalos.Binary.Endless FirTalos.Resident.Reuse
open Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Renaming (renOp)

open private ClosureApplicationGlobals ClosureApplicationGlobals.mk
  closureProjectionFunction takeClosureApplicationName
  from Fir.Wasm.Emit.ResidentRuntime
open private callIndex_of_mem_valid_closed from FirTalos.Binary.HostedClosureStart
open private takeClosureApplicationFunction_name from FirTalos.Binary.ClosureMatchPlaced

/-- Transport a successful projection from the strict list-based host to
the decoded helper for an active persistent closure. -/
theorem placed_closureProj_hostedStoreRel_walk
    {V : Type} {art : BinaryArtifact}
    {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {c : Linker.Code} {ρ : Nat → Nat}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {view : Store Unit → V} {z : Shape}
    {j l arity fixed index fuel : Nat} {fn : Name} {result : AbiKind}
    {srcImp : Fir.Wasm.Import} {imp : ImportDecl} {q : Wasm.Program}
    {a a' : Store Host} {b : Store Unit} {s s' t : Locals}
    (d : Decoded art.linked art.bytes rows decoded)
    (layout : ClosureLayout art c ρ)
    (same : hosted.symbolic.imports = art.source.imports)
    (hostsOk : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.closureProj fn arity fixed index result))
    (hit : (Linker.table (prepare art.source) art.linked c ρ).code j l q)
    (rel : HostedStoreRel (translated art.linked rows) T start g world0 dispatch descriptors lowInv a b)
    (more : More z s t)
    (done : execOne fuel hosted.adapted.wasmModule a s (.call l) hosts.env = .Fallthrough a' s')
    (activeAt : ∀ i objGlobal remGlobal recycle f' wf,
      q = [.call i] →
      closureProjectionFunction (ClosureApplicationGlobals.mk (ρ objGlobal) (ρ remGlobal)) true
        index result recycle = .ok f' →
      FirTalos.function art.linked f' = .ok wf →
      (translated art.linked rows).funcs[i]? = some wf →
      ClosureGlobalsSeparate T g (ρ objGlobal) (ρ remGlobal) a b ∧
      ActivePersistentClosureApp (ρ objGlobal) (ρ remGlobal) a b) :
    ∃ objLinked remLinked b' t',
      HostedStoreRel (translated art.linked rows) T start g world0 dispatch descriptors lowInv a' b' ∧
      ClosureAppPersistentState T g objLinked remLinked a' b' ∧
      More z s' t' ∧
      ∀ rest frames,
        Walk (translated art.linked rows)
          (Quiet view (callDepth frames) b') (Quiet view (callDepth frames) b)
          ⟨b, .running t (q ++ rest), frames⟩
          ⟨b', .running t' rest, frames⟩ := by
  obtain ⟨hf, hReuse, hHost, _, hResLen, _⟩ := host_runtime_at_strict hostsOk hImp hSrc hKey
  have hHfEq := reusingFn?_closureProj_of_some hReuse
  subst hHfEq
  have found : art.source.imports[l]? = some srcImp := by rw [← same]; exact hSrc
  obtain core | ⟨closure, _, target⟩ := layout.rows _ _ _ _ _ hit found hKey
  · cases core
  have projection := Or.resolve_right closure (by simp [IsClosureMatch, isClosureMatch])
  have hSupp : ResidentRuntime.supportsClosureProjection
      (.closureProj (reference art.source fn) arity fixed index result) = true := projection
  obtain ⟨i, objGlobal, remGlobal, recycle, f', wf, rfl, hEmit, hAdapt, hFound⟩ :=
    closureProj_hit_adapted d layout.projections hSupp target hit
  obtain ⟨sep, active⟩ := activeAt i objGlobal remGlobal recycle f' wf rfl hEmit hAdapt hFound
  have hClosed : (translated art.linked rows).imports = [] := by
    simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  obtain ⟨b', t', rel', state', more', walk⟩ :=
    closureProj_hostedStoreRel_nonReleasing_walk
      (view := view) hClosed hEmitted hEmit hAdapt hFound hImp
      (by simpa [RuntimeOp.signature] using hResLen) hHost rel sep active more done
  exact ⟨ρ objGlobal, ρ remGlobal, b', t', rel', state', more', walk⟩

/-- A mismatch stays idle. A persistent match records the application
whose captures the following projection calls will read. -/
theorem placed_closureMatches_hostedStoreRel_walk
    {V : Type} {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact}
    {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {c : Linker.Code} {ρ : Nat → Nat}
    {T : Table} {start g world0 : Nat}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {view : Store Unit → V} {z : Shape}
    {j l arity fixed fuel : Nat} {fn : Name}
    {srcImp : Fir.Wasm.Import} {imp : ImportDecl} {q : Wasm.Program}
    {a a' : Store Host} {b : Store Unit} {s s' t : Locals}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (layout : ClosureLayout art c ρ)
    (same : hosted.symbolic.imports = art.source.imports)
    (hostsOk : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.closureMatches fn arity fixed))
    (hit : (Linker.table (prepare art.source) art.linked c ρ).code j l q)
    (empty : art.source.initializers = #[])
    (installed : TakeInstalled art)
    (rel : HostedStoreRel (translated art.linked rows) T start g world0
      art.source.closureDispatch art.source.closureDescriptors lowInv a b)
    (more : More z s t)
    (done : execOne fuel hosted.adapted.wasmModule a s (.call l) hosts.env = .Fallthrough a' s')
    (live : ClosureJustified a (s.values.take imp.params.length).reverse)
    (idle : ClosureGlobalsIdle T g 1 2 a b)
    (persistentOnMatch : ∀ bits md,
      (s.values.take imp.params.length).reverse = [.i32 bits] →
      s'.values = .i32 1 :: s.values.drop imp.params.length →
      readClosureMetadata a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    ∃ b' t',
      HostedStoreRel (translated art.linked rows) T start g world0
        art.source.closureDispatch art.source.closureDescriptors lowInv a' b' ∧
      ClosureAppPersistentState T g 1 2 a' b' ∧
      More z s' t' ∧
      ∀ rest frames,
        Walk (translated art.linked rows)
          (Quiet view (callDepth frames) b') (Quiet view (callDepth frames) b)
          ⟨b, .running t (q ++ rest), frames⟩
          ⟨b', .running t' rest, frames⟩ := by
  obtain ⟨hf, hReuse, hHost, _, hResLen, _⟩ := host_runtime_at_strict hostsOk hImp hSrc hKey
  rw [reusingFn?_closureMatches_eq, Option.some.injEq] at hReuse
  subst hReuse
  have found : art.source.imports[l]? = some srcImp := by rw [← same]; exact hSrc
  obtain core | ⟨_, hOpMem, target⟩ := layout.rows _ _ _ _ _ hit found hKey
  · cases core
  obtain ⟨i, f, wf, rfl, hNodup, hEmit, hAdapt, hFound⟩ :=
    closureMatches_hit_adapted compiled d layout.matchers hOpMem target hit
  have hasMatch : HasClosureMatchOp art.source := ⟨_, hOpMem, rfl⟩
  obtain ⟨obj, rem, recycle, tfSym, mem, emit⟩ := installed
  have emittedTake := ((compiled_cacheFree_closureApp_globals compiled empty hasMatch).2 mem emit).1
  obtain ⟨takeIdx, tfWasm, hTakeIdx, adaptedTake, row⟩ :=
    callIndex_of_mem_valid_closed d.valid d.closed d.translated mem
  rw [takeClosureApplicationFunction_name emittedTake] at hTakeIdx
  rw [(FirTalos.Binary.ClosureTables.compiled compiled).1] at emittedTake
  have foundTake : (translated art.linked rows).funcs[takeIdx]? = some tfWasm := row
  have hClosed : (translated art.linked rows).imports = [] := by
    simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  exact closureMatches_hostedStoreRel_state_walk
    (view := view) hNodup hClosed hEmitted hEmit hAdapt hTakeIdx emittedTake adaptedTake
    hFound foundTake hImp (by simpa [RuntimeOp.signature] using hResLen) hHost
    rel more done live idle persistentOnMatch

end FirTalos.Linking
