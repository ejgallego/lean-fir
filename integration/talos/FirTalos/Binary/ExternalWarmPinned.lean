module

public import FirTalos.Binary.ExternalWarmRows
public import FirTalos.Binary.ExternalOperations

/-!
# The actual external implementation on the warm stores

The binary may retain only some of the hosted cache slots. Carry the actual
external handler together with both global-table lengths. The bounded
version uses the same handler and restricts the permitted returns.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete
open Fir.Compiler.Contract FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Linker (HeapStart)
open Headroom

open FirTalos.Binary.Endless FirTalos.Resident.Reuse

theorem ScalarStore.sized {tgt : TargetOracle} {start g count count' : Nat}
    {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    (store : ScalarStore tgt start g (Pinned (hostedServices.externals tgt) R) ends) :
    ScalarStore tgt start g (Pinned (hostedServices.externals tgt) (Sized R count count')) ends where
  pinned r := r.2
  memory r := store.memory ⟨r.1.rel, r.2⟩
  clear r := store.clear ⟨r.1.rel, r.2⟩
  exhausted := store.exhausted
  silent r h := by
    obtain ⟨after, pinned⟩ := store.silent ⟨r.1.rel, r.2⟩ h
    exact ⟨⟨after, r.1.size, r.1.size'⟩, pinned⟩

def PinnedInstanceOperationsAt (before : Fir.Wasm.Module) (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (tgt : TargetOracle) (init : TargetInit) (slots : List Name) : Prop :=
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := fun g => Sized (HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt)))
      (m.initialStore : Store Host).globals.globals.length (art.linked.cacheGlobalKinds.size + art.linked.globals.size)
    ∀ g, Linker.HeapStart art.linked g →
      Reading (R g) HostedExhausted start g →
      Writing (R g) HostedExhausted start g →
      Allocating n (R g) (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n hosts.env
          (Pinned (hostedServices.externals tgt) (R g)) (shows (observer n slots init))
          (ReadableMarked n g) HostedExhausted (T.shape j) l q

namespace Headroom

def PinnedRoomOperationsWarmAt (before : Linker.Mod) (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (tgt : TargetOracle) (init : TargetInit) (slots : List Name) : Prop :=
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := fun g => Sized (RoomStore n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic))
      (m.initialStore : Store Host).globals.globals.length (art.linked.cacheGlobalKinds.size + art.linked.globals.size)
    ∀ g, Linker.HeapStart art.linked g →
      Reading (R g) (fun _ => False) start g →
      Writing (R g) (fun _ => False) start g →
      Allocating n (R g) (shows (observer n slots init)) (fun _ => True) (fun _ => False) start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n (boundedEnv hosts.env)
          (Pinned (hostedServices.externals tgt) (R g)) (shows (observer n slots init))
          (fun _ => False) (fun _ => False) (T.shape j) l q

end Headroom
end FirTalos.Linking
