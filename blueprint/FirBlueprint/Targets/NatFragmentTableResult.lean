import FirBlueprint.Targets.NatFragmentTableExec
import FirBlueprint.Targets.NatFragmentDomain

/-! A table change commutes with the complete export, including
its caller stack tail, errors and all dynamic fields of the host. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Table

variable {table : ConcreteExternalImpl} {m : Wasm.Module} {host : Wasm.HostEnv Host}
  {gas index : Nat} {tape : Wasm.Program} {imp : Fir.Wasm.Import}
  {st : Wasm.Store Host} {args : List Wasm.Value}

def install (table : ConcreteExternalImpl) : Wasm.Result Host → Wasm.Result Host
  | .Success values last => .Success values (put last table)
  | .Trap last msg => .Trap (put last table) msg
  | .Thrown tag values last => .Thrown tag values (put last table)
  | .OutOfFuel => .OutOfFuel
  | .Invalid msg => .Invalid msg

theorem sameExport (p : EntryProfile program entryName)
    {hosts : ResolvedHosts}
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (found : target.wasmModule.findExport entryName.toString = some index)
    (compatible : Compatible st.host.externals) (gas : Nat) (args : List Wasm.Value) :
    Wasm.run gas target.wasmModule index st args hosts.env =
      install st.host.externals
        (Wasm.run gas target.wasmModule index (put st natAddProvider) args hosts.env) := by
  obtain ⟨k, compat, low⟩ := p.lowered
  cases Except.ok.inj (lower.symm.trans low)
  obtain ⟨other, tape, ad, eq, layout⟩ := p.adapted k compat
  cases Except.ok.inj (adapt.symm.trans ad)
  rw [eq] at found ⊢
  let m := p.physicalModule k tape
  have length : m.imports.length = index := by
    simpa [m, EntryProfile.physicalModule, Wasm.Module.findExport] using found
  have absent : m.imports[index]? = none := List.getElem?_eq_none (by rw [length])
  have defined : m.funcs[index - m.imports.length]? = some (p.physicalFunction tape) := by
    rw [length, Nat.sub_self]
    rfl
  let ls := (p.physicalFunction tape).toLocals (args.take (p.physicalFunction tape).numParams).reverse
  have same := body p (gas := gas) (entryBody := tape) compatible resolve layout st ls
  have self : put st st.host.externals = st := rfl
  rw [self] at same
  rw [Wasm.run_eq absent, Wasm.run_eq absent, defined]
  simp only [show (p.physicalFunction tape).body = tape by rfl]
  generalize Wasm.exec gas m (put st natAddProvider) ls tape hosts.env = l at same ⊢
  generalize Wasm.exec gas m st ls tape hosts.env = r at same ⊢
  cases same <;> rfl

theorem outcome {f : Formula} {a b cursor : Nat} {last : RuntimeState}
    {v : Value} {out : Wasm.Result Host} (table : ConcreteExternalImpl)
    (actual : RawOutcome f a b cursor last v out) :
    RawOutcome f a b cursor last v (install table out) := by
  unfold RawOutcome at *
  split at actual
  · obtain ⟨values, final, rfl, post, decoded⟩ := actual
    exact ⟨values, put final table, rfl, post, decoded⟩
  · obtain ⟨final, msg, rfl, post⟩ := actual
    exact ⟨put final table, msg, rfl, post⟩

end Table

end FirBlueprint.Targets.NatFragment
