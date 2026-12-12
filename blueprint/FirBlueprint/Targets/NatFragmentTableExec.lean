import FirBlueprint.Targets.NatFragmentTable

/-! Lockstep execution of the actual generated instructions.
No typing or memory assumptions are needed for this comparison. -/

open private literalInstalled additionInstalled from FirBlueprint.Targets.NatFragmentPreservation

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

inductive Pair (table : ConcreteExternalImpl) :
    Wasm.Continuation Host → Wasm.Continuation Host → Prop
  | ret (values : List Wasm.Value) (st : Wasm.Store Host) :
      Pair table (.Return (put st natAddProvider) values) (.Return (put st table) values)
  | trap (st : Wasm.Store Host) (msg : String) :
      Pair table (.Trap (put st natAddProvider) msg) (.Trap (put st table) msg)
  | invalid (msg : String) : Pair table (.Invalid msg) (.Invalid msg)
  | exhausted : Pair table .OutOfFuel .OutOfFuel

def Same (table : ConcreteExternalImpl) (gas : Nat) (m : Wasm.Module)
    (host : Wasm.HostEnv Host) (tape : Wasm.Program) : Prop :=
  ∀ st ls, Pair table (Wasm.exec gas m (put st natAddProvider) ls tape host)
    (Wasm.exec gas m (put st table) ls tape host)

theorem Same.read (idx : Nat) (tail : Same table gas m host tape) :
    Same table gas m host (.localGet idx :: tape) := by
  intro st ls
  cases gas with
  | zero => simp only [Wasm.exec, Wasm.execOne.eq_def]; exact .exhausted
  | succ k =>
    simp only [Wasm.exec, Wasm.execOne.eq_def]
    cases ls.get idx with
    | none => exact .invalid _
    | some v => exact tail st _

theorem Same.write (idx : Nat) (tail : Same table gas m host tape) :
    Same table gas m host (.localSet idx :: tape) := by
  intro st ls
  cases gas with
  | zero => simp only [Wasm.exec, Wasm.execOne.eq_def]; exact .exhausted
  | succ k =>
    simp only [Wasm.exec, Wasm.execOne.eq_def]
    cases ls.values with
    | nil => exact .invalid _
    | cons v rest =>
      dsimp only
      cases ls.set? idx v with
      | none => exact .invalid _
      | some state => exact tail st _

theorem Same.call {row : Wasm.ImportDecl} {hf : Wasm.HostFn Host}
    (imported : m.imports[index]? = some row) (installed : host.funcs[index]? = some hf)
    (matchesTable : Matches table hf) (tail : Same table gas m host tape) :
    Same table gas m host (.call index :: tape) := by
  intro st ls
  cases gas with
  | zero => simp only [Wasm.exec, Wasm.execOne.eq_def]; exact .exhausted
  | succ k =>
    simp only [Wasm.exec, Wasm.execOne.eq_def, Wasm.run, imported, installed]
    let args := (ls.values.take row.params.length).reverse
    have same := matchesTable st args
    generalize hf.invoke (put st natAddProvider) args = first at same ⊢
    generalize hf.invoke (put st table) args = second at same ⊢
    cases same with
    | ret vs last => exact tail last _
    | trap last msg => exact .trap last msg

theorem body (p : EntryProfile program entryName) {k : AbiKind} {entryBody : Wasm.Program}
    {hosts : ResolvedHosts} (admitted : Compatible table)
    (resolve : resolveHosts (p.symbolic k) = .ok hosts)
    (layout : CodeLayout p.bindings (p.symbolic k) borrowed produced code tape) :
    Same table gas (p.physicalModule k entryBody) hosts.env tape := by
  induction layout with
  | ret owned slot =>
    apply Same.read
    intro st ls
    cases gas <;> simp only [Wasm.exec, Wasm.execOne.eq_def]
    · exact .exhausted
    · exact .ret _ st
  | literal value found imported next ih =>
    exact Same.call (p.physicalImport k entryBody imported) (literalInstalled resolve imported)
      (literalMatches table _) (Same.write _ ih)
  | add value _ _ x y dst imported next ih =>
    exact Same.read _ (Same.read _ (Same.call (p.physicalImport k entryBody imported)
      (additionInstalled resolve imported) (addMatches admitted) (Same.write _ ih)))

end Table

end FirBlueprint.Targets.NatFragment
