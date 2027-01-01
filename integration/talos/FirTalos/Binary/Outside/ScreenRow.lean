import FirTalos.Binary.Outside.PanicErrors

/-!
# Discharging the import operation for any panic alias

The two binary simulations require an operation only on a successful
host return or an exhausting trap. The trace check precludes the former,
and the report implementation precludes the latter.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint.Retained

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Resident.Reuse Headroom FirTalos.Binary.ExternalWords

open FirTalos.ExecSteps
open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead

private theorem panic_fn {tgt : TargetOracle} {op : ExternalOperation} {a : Store Host}
    {hf : HostFn Host} (row : hf = externalVoidFn op ∨ ∃ k, hf = externalFn op k)
    (pin : a.host.externals = hostedServices.externals tgt)
    (yes : op.isPanicCore = true) (args : List Value) :
    (∀ vs a', hf.invoke a args = .Return vs a' →
      ∃ e ∈ a'.host.runtime.trace, e.isPanicCore = true ∧ e.name = op.name) ∧
    ∀ a' msg, hf.invoke a args = .Trap a' msg → ¬ HostedExhausted a' := by
  rcases row with rfl | ⟨k, rfl⟩
  all_goals
    simp only [externalFn, externalVoidFn, externalStep, externalVoidStep]
    cases dec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error e =>
      refine ⟨fun _ _ h => by simp [trap] at h, fun a' msg h ended => ?_⟩
      have bad := decodePhysicalLanes_error_not_runtime dec
      simp only [trap] at h
      cases h
      rcases ended with ⟨_, h⟩ | ⟨_, h⟩ <;> (simp at h; exact absurd h (bad _))
    | ok lanes =>
      simp only [pin]
      first
      | generalize eq : concreteExternalRequest op k lanes.toArray = req
      | generalize eq : concreteExternalRequest op .erased lanes.toArray = req
      have flag : req.isPanicCore = true := by rw [← eq]; exact yes
      cases call : (hostedServices.externals tgt).invoke req a.host.runtime with
      | error e =>
        refine ⟨fun _ _ h => by simp [trap] at h, fun a' msg h ended => ?_⟩
        have no := (panic_invoke flag).2 e call
        simp only [trap] at h
        cases h
        rcases ended with ⟨r, bad⟩ | ⟨w, bad⟩
        · exact no.1 _ (by simpa using bad)
        · exact no.2 _ (by simpa using bad)
      | ok pair =>
        obtain ⟨rt, lane⟩ := pair
        simp only
        split
        · refine ⟨fun vs out h => ?_, by intros; contradiction⟩
          cases h
          obtain ⟨e,mem,isPanic,named⟩ := (panic_invoke flag).1 _ _ call
          exact ⟨e,mem,isPanic,named.trans (by rw [← eq]; rfl)⟩
        · refine ⟨fun _ _ h => by simp [trap] at h, fun a' msg h ended => ?_⟩
          simp only [trap] at h
          cases h
          rcases ended with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

variable {V : Type} {mod : Spec.Module} {entries : Array Name} {art : BinaryArtifact}
  {hosted : HostedArtifact} {host : TableHost} {ρ : Nat → Nat} {rows : List Wasm.Function}
  {g : Nat} {hosts : FirTalos.Concrete.ResolvedHosts} {env' : HostEnv Host}
  {Q : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full cut : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {q : Wasm.Program}
  {l : Nat} {imp : Wasm.ImportDecl} {row : Fir.Wasm.Import} {n : Name}

theorem panic_row {entry : Name} (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (kit : Kit mod host art hosted ρ rows g hosts.env env' Q view full cut ends)
    (at_ : hosted.symbolic.imports[l]? = some row) (imported : hosted.adapted.wasmModule.imports[l]? = some imp)
    (mem : row ∈ art.source.imports) (key : row.key = .external n)
    (panic : ¬ OrdinaryExternal mod n) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) (screen env') Q view cut ends z l q := by
  obtain ⟨d, attr, found, ext, ok⟩ := sourceExternal_of_key accepted compiled mem key
  obtain ⟨name, metadata, _⟩ := externalImport_metadata ok
  have named := ImportKey.external.inj (name.symm.trans key)
  obtain ⟨types, kind, h, spec, _, _, fn, body⟩ := Concrete.resolveHostsIn_external_at resolved at_ key
  have yes : Spec.isPanicCore n attr = true := by
    apply Bool.eq_true_of_not_eq_false
    intro no
    apply panic
    intro d' attr' found' ext'
    cases Option.some.inj (found.symm.trans found')
    cases ext.symm.trans ext'
    exact no
  have plain : types.isPanicCore = true := by
    cases Option.some.inj (metadata.symm.trans spec)
    simp [ext, named, yes]
  have atHost : hosts.env.funcs[l]? = some h.function := by
    simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, fn]
  have shape : ∃ o : ExternalOperation, o.name = n ∧ o.isPanicCore = true ∧
      (h.function = externalVoidFn o ∨ ∃ k, h.function = externalFn o k) := by
    cases kind with
    | none => exact ⟨_, rfl, plain, .inl body⟩
    | some k => exact ⟨_, rfl, plain, .inr ⟨k, body⟩⟩
  obtain ⟨op, rfl, simple, shape⟩ := shape
  obtain ⟨f, there, returns, traps⟩ := kit.mode.row atHost
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel _ run
    obtain ⟨vs, inv, _⟩ := execOne_host imported (screen_row there) run
    obtain ⟨ret, clean⟩ := screen_return inv
    obtain ⟨e, mem, isPanic, _⟩ :=
      (panic_fn shape (kit.store.pinned rel) simple _).1 _ _ (returns rel ret).1
    exact (Bool.false_ne_true ((clean e mem).symm.trans isPanic)).elim
  · intro a a' b s t fuel msg rel _ run stop
    have inv := execOne_host_trap imported (screen_row there) run
    have bad := screen_trap kit.store.reading.refusal inv stop
    exact ((panic_fn shape (kit.store.pinned rel) simple _).2 _ _ (traps rel bad stop).1
      (kit.store.exhausted _ stop)).elim

end FirTalos.Linking.Joint.Retained
