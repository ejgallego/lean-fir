module

public import FirTalos.Binary.Outside.Declined
public import FirTalos.Binary.ExternalWordSource
public import FirTalos.ConcreteExternalAlignment
public import FirTalos.Binary.JointRows

/-!
# An unselected ordinary row requires no helper semantics

The source declaration determines the panic flag at its resolved slot.
The branch for a declined row works for either call shape and either
mode of the binary proof, at every program position.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Joint.Retained

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Resident.Reuse Headroom FirTalos.Binary.ExternalWords

variable {V : Type} {mod : Spec.Module} {entries : Array Name} {art : BinaryArtifact}
  {hosted : HostedArtifact} {host : TableHost} {ρ : Nat → Nat} {rows : List Wasm.Function}
  {g : Nat} {hosts : FirTalos.Concrete.ResolvedHosts} {env' : HostEnv Host}
  {Q : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full cut : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {q : Wasm.Program}
  {l : Nat} {imp : Wasm.ImportDecl} {row : Fir.Wasm.Import} {n : Name}

def OrdinaryExternal (m : Spec.Module) (n : Name) : Prop :=
  ∀ d attr, m.program.findDecl? n = some d → d.value = .extern attr → Spec.isPanicCore n attr = false

theorem declined_row {entry : Name} (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (kit : Kit mod host art hosted ρ rows g hosts.env env' Q view full cut ends)
    (at_ : hosted.symbolic.imports[l]? = some row) (imported : hosted.adapted.wasmModule.imports[l]? = some imp)
    (mem : row ∈ art.source.imports) (key : row.key = .external n)
    (ordinary : OrdinaryExternal mod n)
    (no : Declined (typedTarget mod (ClosureTables.ofModule hosted.symbolic)
      (host (ClosureTables.ofModule hosted.symbolic).descriptors mod)) n) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' Q view cut ends z l q := by
  obtain ⟨d, attr, found, ext, ok⟩ := sourceExternal_of_key accepted compiled mem key
  obtain ⟨name, metadata, _⟩ := externalImport_metadata ok
  have named := ImportKey.external.inj (name.symm.trans key)
  obtain ⟨types, kind, h, spec, _, _, fn, body⟩ := Concrete.resolveHostsIn_external_at resolved at_ key
  have plain : types.isPanicCore = false := by
    cases Option.some.inj (metadata.symm.trans spec)
    simp [ext, named, ordinary d attr found ext]
  have atHost : hosts.env.funcs[l]? = some h.function := by
    simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, fn]
  have shape : ∃ o : ExternalOperation, o.name = n ∧ o.isPanicCore = false ∧
      (h.function = externalVoidFn o ∨ ∃ k, h.function = externalFn o k) := by
    cases kind with
    | none => exact ⟨_, rfl, plain, .inl body⟩
    | some k => exact ⟨_, rfl, plain, .inr ⟨k, body⟩⟩
  obtain ⟨op, rfl, simple, shape⟩ := shape
  exact kit.mode.lift imported atHost
    (declined_operation kit.store.pinned kit.store.exhausted imported atHost shape simple no)

end FirTalos.Linking.Joint.Retained
