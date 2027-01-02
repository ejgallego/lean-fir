module

public import FirTalos.Binary.ClosureJointProjection
public import FirTalos.Binary.ClosureTakePlacement
public import FirTalos.Binary.ClosureMatchTraps
public import FirTalos.Binary.ClosureMatchWalk

/-! Mismatches and persistent hits in the joint table, with or without cache slots. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Wasm Fir.Compiler.Contract Fir.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.Endless
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.BinaryModel
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots
open Fir.Compiler.Coverage FirTalos.Resident.Reuse
open FirTalos.GenericTargetMachine Fir.Compiler.Primitives
open Fir.Wasm.Emit.BinaryNames (prepare reference)

open Fir.Wasm.Emit.ResidentRuntime (closureMatchFunction)

/-- Identify the translated matcher from placement and the import-table hit.
Both the persistent and the releasing simulations need exactly this row. -/
theorem closurePair_match_hit
    {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l j : Nat} {row : Fir.Wasm.Import}
    {fn : Name} {arity fixed : Nat}
    (src : hosted.symbolic.imports[l]? = some row)
    (key : row.key = .runtime (.closureMatches fn arity fixed))
    {fs : List FwFunction}
    (made : closurePairMake (prepare art.source) (targetOf art.source row)
      (c (targetOf art.source row)) fs)
    (there : ∀ u ∈ fs, (∃ h ∈ art.linked.functions, h.name = u.name) →
          ∃ h ∈ art.linked.functions, Moved ρ u h)
    {q : Wasm.Program} (hit : (Linker.table before art.linked c ρ).code j l q)
    : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations ∧
      ∃ i f wf, q = [.call i] ∧ art.source.closureDispatch.toList.Nodup ∧
        closureMatchFunction art.source.closureDispatch true (.closureMatches fn arity fixed) = .ok f ∧
        FirTalos.function art.linked f = .ok wf ∧
        (translated art.linked rows).funcs[i]? = some wf := by
  have target := site.imports.index site.compiled src key
  let op := RuntimeOp.closureMatches (reference art.source fn) arity fixed
  have name : targetOf art.source row = .runtime op := by
    unfold targetOf
    rw [key]
    rfl
  rw [name] at made
  obtain ⟨_, f, _, eq, made, rfl, rfl⟩ := made
  cases eq
  have resolved : Resolved (ClosureMatches (prepare art.source).closureDispatch)
      (· = op) art.linked c ρ := by
    rintro _ rfl
    rcases made with ⟨_, _, _, _, _, _, _, _, bad, _⟩ | matchFn
    · unfold op at bad
      cases bad
    refine .inr ⟨f, matchFn, ?_, there f (List.mem_singleton_self _)⟩
    rw [closureMatch_calls matchFn, Calls, CallsOne, Calls]
    exact ⟨rfl, trivial⟩
  have source : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact src
  have valid := validateModule_of_lowerWithTailCalls_success (compileBinaryArtifact_source site.compiled)
  have mem := validated_runtime_import_mem valid (Array.mem_of_getElem? source) key
  exact ⟨mem, closureMatches_hit_at site.compiled site.bytes resolved rfl mem target hit⟩

/-- The placed matcher in both execution modes. Persistence is required only
for a successful strict call returning one. Mismatches leave the application
idle, and the trap case cannot be exhaustion. -/
theorem closurePair_match_operation
    {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l j : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {fn : Name} {arity fixed : Nat}
    (src : hosted.symbolic.imports[l]? = some row)
    (impAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (key : row.key = .runtime (.closureMatches fn arity fixed))
    {fs : List FwFunction}
    (made : closurePairMake (prepare art.source) (targetOf art.source row)
      (c (targetOf art.source row)) fs)
    (there : ∀ u ∈ fs, (∃ h ∈ art.linked.functions, h.name = u.name) →
          ∃ h ∈ art.linked.functions, Moved ρ u h)
    {q : Wasm.Program} (hit : (Linker.table before art.linked c ρ).code j l q)
    {obj rem : Nat} (cells : AppSlots art.linked obj rem)
    {V : Type} {view : Store Unit → V} {R : Store Host → Store Unit → Prop}
    {tgt : TargetOracle} {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {env' : HostEnv Host}
    (store : HelperStore tgt (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (update : ∀ {a b} app left globals, R a b →
      CellsApart (Linker.table before art.linked c ρ) g obj rem a b →
      globals.length = b.globals.globals.length →
      (∀ x, x ≠ obj → x ≠ rem → globals[x]? = b.globals.globals[x]?) →
      R { a with host := { a.host with closureApplication? := app, closureRemaining := left } }
        { b with globals := { globals := globals } }) :
    let T := Linker.table before art.linked c ρ
    let State := fun a b => R a b ∧ (Idle T g obj rem a b ∨
      (CellsApart T g obj rem a b ∧ ClosureActive SurvivesProjection art.linked obj rem a b))
    (∀ {a a' b st st' fuel}, State a b →
      execOne fuel hosted.adapted.wasmModule a st (.call l) hosts.env = .Fallthrough a' st' →
      ∀ bits md,
        (st.values.take imp.params.length).reverse = [.i32 bits] →
        st'.values = .i32 1 :: st.values.drop imp.params.length →
        readClosureMetadata a.host.runtime.heap a.host.closureDispatch
          a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
        md.header.persistent = true) →
    Mode (translated art.linked rows) hosts.env env' g State cut ends →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' State view cut ends (T.shape j) l q := by
  obtain ⟨rfl, rfl⟩ := cells
  obtain ⟨hf, reuse, host, _, results, _⟩ := host_runtime_at_strict site.resolved impAt src key
  rw [reusingFn?_closureMatches_eq, Option.some.injEq] at reuse
  subst reuse
  obtain ⟨mem, i, matcher, wf, rfl, nodup, emit, adapt, found⟩ :=
    closurePair_match_hit site src key made there hit
  obtain ⟨idx, recycle, tf, φ, w, atIdx, take, rewrite, adapted, rowAt⟩ :=
    compiled_match_take_row_cached site.compiled site.bytes mem emit adapt
  intro T State persistent mode
  apply mode.lift impAt host
  refine ⟨?_, ?_⟩
  · intro a a' b st st' t fuel pre more done
    have parts := pre.2.elim (fun h => h.toCellsApart) And.left
    obtain ⟨dispatch, descriptors⟩ := store.dispatched pre.1
    have advance := fun app left globals => update app left globals (store.reading.clear pre.1)
      ⟨parts.objIn, parts.remIn, parts.objFront, parts.remFront, parts.distinct, parts.program⟩
    obtain ⟨b', t', rel', state', more', walk⟩ :=
      closureMatches_state_walk (view := view) (R := R) (n := translated art.linked rows)
        nodup (by simp [translated, site.bytes.closed]) (translated_emitted site.bytes)
        emit adapt atIdx take rewrite adapted found rowAt impAt
        (by simpa [RuntimeOp.signature] using results) host (store.reading.store pre.1)
        (dispatch.trans site.imports.dispatch) (descriptors.trans site.imports.descriptors)
        (store.reading.clear pre.1) advance more done (closureState_iff.mp pre.2) (persistent pre done)
    refine .inl ⟨b', t', ⟨rel', closureState_iff.mpr ⟨state'.sep, ?_⟩⟩, more', walk⟩
    apply state'.state.imp_right
    rintro ⟨app, bits, left, md, live, obj, count, nz, eq, word, fn, arity, kinds, size,
      read, pers, just, caps⟩
    exact ⟨app, bits, left, md, live, obj, count, nz, eq, word, fn, arity, kinds, size,
      read, .inl pers, just, caps⟩
  · intro a a' b st t fuel msg _ _ trap ends'
    exact (placed_closureMatches_hostedStoreRel_trap site.resolved impAt src key trap
      (store.exhausted a' ends')).elim

end FirTalos.Linking.Joint
