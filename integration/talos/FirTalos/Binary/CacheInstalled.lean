module

public import FirTalos.Binary.CachePlaced
public import FirTalos.Binary.LinkerCacheSet
public import FirTalos.Binary.HostedStoreRel
public import FirTalos.Binary.ReleaseInstalled

/-!
# The cache operation in every compiled binary

Besides the heap, the host of a cache operation records the value of the constant. The linked module has no counterpart of this
record: it keeps the value in a global of its own, which the code after the operation sets. `Recording` says that the relation
between the stores leaves the record free.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open FirTalos.Binary
open Lean Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness FirTalos.ExecSteps
open Fir.Compiler.Contract (BinaryArtifact)
open FirTalos.Binary.HelperStays (Resolved CacheSets IsCacheSet)
open FirTalos.Linker (regl reglOne)
open Fir.Wasm.Emit.ResidentCache (cacheSetFunction)

theorem execOne_host_trap_eq {H : Type} {m : Wasm.Module} {env : HostEnv H} {f : HostFn H} {imp : ImportDecl} {a a' : Store H} {s : Locals}
    {k : Nat} {msg : String} (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some f)
    (invoked : f.invoke a (s.values.take imp.params.length).reverse = .Trap a' msg) :
    execOne 1 m a s (.call k) env = .Trap a' msg := by
  rw [execOne_call_eq]
  simp only [run, imported, host, invoked]

/-- The guard of a host function only adds a trap that is not for lack of memory. -/
theorem operation_guarded {V : Type} {m n : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {k : Nat} {imp : ImportDecl} {op : RuntimeOp} {f : HostFn Host}
    {code : Program} (refusal : ∀ a, ¬ ends (refused a)) (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap op f)) (helper : Operation m n (withHost env k f) R view full ends z k code) :
    Operation m n env R view full ends z k code where
  returns rel more done := by
    obtain ⟨vs, invoked, rfl⟩ := execOne_host imported host done
    exact helper.returns rel more (execOne_host_eq imported (withHost_at host) (strict_return invoked).2)
  traps rel more done ended := by
    rcases strict_trap (execOne_host_trap imported host done) with rfl | ⟨_, raw⟩
    · exact absurd ended (refusal _)
    · exact helper.traps rel more (execOne_host_trap_eq imported (withHost_at host) raw) ended

/-- The relation says nothing about the record of the constants in the host. -/
def Recording (R : Store Host → Store Unit → Prop) : Prop :=
  ∀ {a b} (record : ConcreteGlobals), R a b → R (replaceRuntime a { a.host.runtime with globals := record }) b

theorem hostedStoreRel_recording {n : Wasm.Module} {T : Table} {start g world0 : Nat} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop} :
    Recording (HostedStoreRel n T start g world0 dispatch descriptors lowInv) := fun _ rel => {
  store := ⟨rel.store.memory, rel.store.lists, rel.store.frontier⟩
  startBase := rel.startBase
  startLe := rel.startLe
  releasedAbove := rel.releasedAbove
  frontier := rel.frontier
  pageAlign := rel.pageAlign
  zeroTail := rel.zeroTail
  cap := rel.cap
  separate := rel.separate
  distinct := rel.distinct
  globals := rel.globals
  world := rel.world
  low := rel.low
  dispatchEq := rel.dispatchEq
  descriptorsEq := rel.descriptorsEq
  noFailure := rfl }

theorem record_fails {gs : ConcreteGlobals} {name : Name} {kind : AbiKind} {v : LaneValue} {e : ConcreteError}
    (bad : gs.write name kind v = .error e) : ∃ x, e = .targetGlobal x := by
  induction gs with
  | nil => cases bad; exact ⟨_, rfl⟩
  | cons s gs ih =>
    rw [ConcreteGlobals.write] at bad
    split at bad
    · split at bad <;> cases bad
      exact ⟨_, rfl⟩
    · cases rest : ConcreteGlobals.write gs name kind v with
      | error e' => rw [rest] at bad; cases bad; exact ih rest
      | ok _ => rw [rest] at bad; cases bad

/-- Storing a scalar never runs out of memory. -/
theorem cacheSet_scalar_fault {R : Store Host → Store Unit → Prop} {name : Name} {kind : AbiKind} (scalar : kind.isObjectLike = false) :
    ReadFault R HostedExhausted (cacheSetFn name kind) := by
  intro a b args a' msg _ ran ended
  have fails : ∀ {failure : HostFailure} {s : Store Host}, (∀ r, failure ≠ .runtime (.target (.memory (.addressSpaceExhausted r)))) →
      (∀ w, failure ≠ .runtime (.target (.hostExhausted w))) → trap s failure = .Trap a' msg → False := by
    intro failure s one two eq
    cases eq
    rcases ended with ⟨r, eq⟩ | ⟨w, eq⟩
    · exact one r (Option.some.inj eq)
    · exact two w (Option.some.inj eq)
  change cacheSetStep name kind a args = _ at ran
  unfold cacheSetStep at ran
  dsimp only at ran
  split at ran
  · split at ran
    · next lane _ =>
      split at ran
      · cases ran
      · next e bad =>
        obtain ⟨x, rfl⟩ : ∃ x, e = .targetGlobal x := by
          simp only [ConcreteRuntimeState.writeGlobal, persistGlobalValue] at bad
          cases kind <;> first | (cases scalar; done) | skip
          all_goals
            simp only [pure, Except.pure, Bind.bind, Except.bind] at bad
            split at bad
            · next h => cases bad; exact record_fails h
            · cases bad
        exact fails (by simp [ConcreteError.toTrap]) (by simp [ConcreteError.toTrap]) ran
    · next e bad =>
      unfold decodePhysicalLane at bad
      split at bad <;> cases bad
      exact fails (by simp) (by simp) ran
  · exact fails (by simp) (by simp) ran

/-- The helper of a cache operation does not depend on the name of the constant. -/
theorem cacheSet_name (ordinal : Nat) (a b : Name) (kind : AbiKind) (floor : Option Nat) :
    cacheSetFunction ordinal (.cacheSet a kind) floor = cacheSetFunction ordinal (.cacheSet b kind) floor := rfl

/-- **The cache operation of every compiled binary, for a constant that is no object.** Of the module nothing is left to show.
The binary may have another name `name'` for the constant than the host: the helper does not depend on the name. -/
theorem operation_cacheSet_scalar_placed {art : BinaryArtifact} {rs : List Wasm.Function} {decoded : Wasm.Module}
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rs decoded)
    {s : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (resolved : Resolved CacheSets IsCacheSet art.linked c ρ)
    {V : Type} {m : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {z : Shape} {j k : Nat} {imp : ImportDecl} {name name' : Name} {kind : AbiKind}
    {q : Wasm.Program} (scalar : kind.isObjectLike = false) (recording : Recording R)
    (target : FirTalos.callIndex? s (.runtime (.cacheSet name' kind)) = some k)
    (hit : (FirTalos.Linker.table s art.linked c ρ).code j k q)
    (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.cacheSet name kind) (cacheSetFn name kind))) :
    Operation m (FirTalos.Binary.CompiledTransport.translated art.linked rs) env R view full HostedExhausted z k q := by
  have r := decoded_rows d
  obtain ⟨i, f, e, rfl, ⟨ordinal, floor, _, _, eq, floors, made, _⟩, found, moved⟩ :=
    operation_hit r d.closed resolved ⟨name', kind, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, _, _, call⟩; exact call) target hit
  cases eq
  obtain rfl : floor = none := by
    cases floor with
    | none => rfl
    | some x => rw [floors (by simp)] at scalar; cases scalar
  have same : e = f := by
    have still : regl ρ f.body = f.body ∧ f.locals = #[] := by
      unfold cacheSetFunction at made
      revert made
      cases kind <;> first | (cases scalar; done) | skip
      all_goals
        simp only [RuntimeOp.abiWellFormed, AbiKind.isObjectLike, bind, Except.bind, pure, Except.pure]
        intro made
        first
          | (cases made; simp [regl, reglOne]; done)
          | cases made
    exact moved_same moved still.1 still.2
  subst same
  rw [cacheSet_name ordinal name' name kind none] at made
  obtain ⟨gf, here, adapted⟩ := r.row i e found
  have empty : (FirTalos.Binary.CompiledTransport.translated art.linked rs).imports = [] := by rw [r.imports, d.closed]; rfl
  refine operation_guarded hostedExhausted_not_refused imported host
    (operation_cacheSet_scalar ?_ (cacheSet_scalar_fault scalar) empty (FirTalos.Binary.BinaryModel.translated_emitted d) scalar made adapted here
      imported one (withHost_at host))
  intro a b lane runtime rel wrote
  obtain ⟨record, rfl⟩ : ∃ record, runtime = { a.host.runtime with globals := record } := by
    simp only [ConcreteRuntimeState.writeGlobal, persistGlobalValue] at wrote
    cases kind <;> first | (cases scalar; done) | skip
    all_goals
      simp only [pure, Except.pure, Bind.bind, Except.bind] at wrote
      split at wrote
      · cases wrote
      · cases wrote; exact ⟨_, rfl⟩
  exact recording record rel

end FirTalos.Linking
