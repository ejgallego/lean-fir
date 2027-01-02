module

public import FirTalos.Binary.ClosureJointMatch
public import FirTalos.Binary.ClosureMatchStep
public import FirTalos.Binary.ClosureReleaseProjection
import all FirTalos.Binary.ClosureMatchTraps

/-! The two closure operations in a single joint table. The translated row,
checked increment and recycler are all recovered from the compiled artifact. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Wasm Fir.LeanIR Fir.Compiler.Contract Fir.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.Endless
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.BinaryModel
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots
open Fir.Compiler.Coverage FirTalos.Resident.Reuse
open FirTalos.GenericTargetMachine Fir.Compiler.Primitives
open Fir.Wasm.Emit.BinaryNames (prepare reference)

open private matchReuse_trap from FirTalos.Binary.ClosureMatchTraps

/-- A matcher can take a shared or exclusive closure. The projection entry
uses the pending application established by this proof. -/
theorem closurePair_take_operation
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
    let State := AppState art.linked T g obj rem R
    Mode (translated art.linked rows) hosts.env env' g State cut ends →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' State view cut ends (T.shape j) l q := by
  obtain ⟨rfl, rfl⟩ := cells
  obtain ⟨hf, reuse, host, _, results, _⟩ := host_runtime_at_strict site.resolved impAt src key
  rw [reusingFn?_closureMatches_eq, Option.some.injEq] at reuse
  subst reuse
  obtain ⟨mem, i, matcher, wf, rfl, nodup, emit, adapt, found⟩ :=
    closurePair_match_hit site src key made there hit
  obtain ⟨idx, tf, φ, w, atIdx, take, rewrite, recycle, adapted, rowAt, increment⟩ :=
    compiled_match_take_row_increments site.compiled site.bytes mem emit adapt
  have installed : ClosureRecycler art.linked (translated art.linked rows) g :=
    compiled_closure_recycler site.compiled site.bytes site.frontier
  have closed : (translated art.linked rows).imports = [] := by
    simp [translated, site.bytes.closed]
  have emitted : Emitted (translated art.linked rows) := translated_emitted site.bytes
  have setApp : SetApplication (Linker.table before art.linked c ρ) g
      (art.linked.cacheGlobalCount + 1) (art.linked.cacheGlobalCount + 2) R := by
    intro a b app left globals rel parts len frame
    exact update app left globals rel parts len frame
  intro T State mode
  apply mode.lift impAt host
  refine operation_helper closed emitted found impAt host ?_ ?_
  · intro a a' b args vs tail state ran
    have raw := (strict_return ran).2
    change closureMatchesReuse fn arity fixed a args = .Return vs a' at raw
    obtain ⟨dispatch, descriptors⟩ := store.dispatched state.1
    have returned := closureMatch_return (n := translated art.linked rows) (i := i)
      (tail := tail) nodup closed installed emit adapt atIdx take rewrite recycle adapted
      found rowAt increment store.writing setApp state
      (dispatch.trans site.imports.dispatch) (descriptors.trans site.imports.descriptors) ran
    have resultLen : imp.results.length = 1 := by
      simpa [RuntimeOp.signature] using results
    have valsLen : vs.length = 1 := (closureMatchesReuse_return raw).arity
    have takeVals : vs.take imp.results.length = vs := by
      rw [resultLen]
      exact List.take_of_length_le (Nat.le_of_eq valsLen)
    left
    obtain ⟨N, runs⟩ := returned
    refine ⟨N, fun fuel enough => ?_⟩
    obtain ⟨out, b', run, resultEq, post⟩ := runs fuel enough
    exact ⟨out, b', run, by simpa [takeVals] using resultEq, post⟩
  · intro a a' b args tail msg state trapped ended
    rcases strict_trap trapped with rfl | ⟨_justified, raw⟩
    · exact (hostedExhausted_not_refused a (store.exhausted _ ended)).elim
    · exact (matchReuse_trap raw (store.exhausted _ ended)).elim

/-- Both application operations with the same globals, pending region and
recycling semantics, for any external host used by the joint contract. -/
def ClosureEntry.pair (host : TableHost) : ClosureEntry host where
  covers := ClosureCall
  runtime := ClosureCall.runtime
  make := closurePairMake
  free := closurePairMake_free
  falls := closurePairMake_falls
  installed := closurePairInstalled
  Cells := AppSlots
  Active := Pending
  busy := Pending.busy
  keeps := Pending.keeps
  cells := closurePairCells
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site
      l row imp src impAt target covered fs made there n T tables j q hit obj rem cells
      V R view full cut ends env' store update State mode
    obtain ⟨op, eq, allowed⟩ := covered
    change targetOf art.source row = .runtime op at eq
    unfold targetOf at eq
    cases key : row.key with
    | external name => rw [key] at eq; cases eq
    | runtime source =>
      rw [key] at eq
      cases eq
      cases source
      case closureMatches fn arity fixed =>
        exact closurePair_take_operation site src impAt key made there hit cells store update mode
      case closureProj fn arity fixed index result =>
        exact closurePair_project_operation site src impAt key made there hit cells store update mode
      all_goals rcases allowed with h | h <;> cases h

end FirTalos.Linking.Joint
