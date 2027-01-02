module

public import FirTalos.Binary.ClosureJointProjection
public import FirTalos.Binary.ClosureProject
public import FirTalos.Binary.ClosureRecycler
import all FirTalos.Binary.ClosureReuseTraps

/-! Joint projection calls use the releasing emitter and its installed recycler. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Wasm Fir.Compiler.Contract Fir.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.Endless
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.BinaryModel
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots
open FirTalos.GenericTargetMachine Fir.Compiler.Primitives
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open private projectionReuse_trap from FirTalos.Binary.ClosureReuseTraps

/-- A linked projection can finish the last application projection and release
its closure through the recycler installed by the compiled artifact. -/
theorem closurePair_project_operation
    {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l j : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {fn : Name} {arity fixed index : Nat} {result : AbiKind}
    (src : hosted.symbolic.imports[l]? = some row)
    (impAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (key : row.key = .runtime (.closureProj fn arity fixed index result))
    {fs : List FwFunction}
    (made : closurePairMake (prepare art.source) (targetOf art.source row)
      (c (targetOf art.source row)) fs)
    (there : ∀ u ∈ fs, (∃ h ∈ art.linked.functions, h.name = u.name) →
          ∃ h ∈ art.linked.functions, Moved ρ u h)
    {q : Wasm.Program} (hit : (Linker.table before art.linked c ρ).code j l q)
    {obj rem : Nat} (cells : AppSlots art.linked obj rem)
    {V : Type} {view : Store Unit → V} {R : Store Host → Store Unit → Prop}
    {tgt : TargetOracle} {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {env' : HostEnv Host} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    (store : HelperStore tgt (translated art.linked rows) (linkedReportFinish art.linked) g
      dispatch descriptors R view full ends)
    (update : ∀ {a b} app left globals, R a b →
      CellsApart (Linker.table before art.linked c ρ) g obj rem a b →
      globals.length = b.globals.globals.length →
      (∀ x, x ≠ obj → x ≠ rem → globals[x]? = b.globals.globals[x]?) →
      R { a with host := { a.host with closureApplication? := app, closureRemaining := left } }
        { b with globals := { globals := globals } }) :
    let T := Linker.table before art.linked c ρ
    let State := fun a b =>
      AppState art.linked T g obj rem R a b
    Mode (translated art.linked rows) hosts.env env' g State cut ends →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' State view cut ends
      (T.shape j) l q := by
  obtain ⟨rfl, rfl⟩ := cells
  obtain ⟨hf, reuse, host, _, results, _⟩ := host_runtime_at_strict site.resolved impAt src key
  have eq := reusingFn?_closureProj_of_some reuse
  subst eq
  have target := site.imports.index site.compiled src key
  have name : targetOf art.source row =
      .runtime (.closureProj (reference art.source fn) arity fixed index result) := by
    unfold targetOf
    rw [key]
    rfl
  rw [name] at made
  obtain ⟨op, f, _, eq, made, rfl, rfl⟩ := made
  cases eq
  obtain ⟨i, f', wf, rfl, emit, adapt, found⟩ :=
    closureProj_cache_hit site.bytes site.placed.floor site.frontier made
      (there f (List.mem_singleton_self _)) target hit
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
    obtain ⟨justified, raw⟩ := strict_return ran
    obtain ⟨app, _lane, _current, arg, _busy, _ready, _proj⟩ := justified.projection
    let bits : UInt32 := UInt32.ofNat app.object.value
    have word : app.object = Word32.ofUInt32 bits := by
      simp [bits, Word32.ofUInt32_ofNat_value]
    have same : args = [.i32 bits] := by
      simpa [objectArg, word, Word32.ofUInt32] using arg
    have strictRun := ran
    change (CallGuard.strict.wrap (.closureProj fn arity fixed index result)
      { closureProjFn fn arity fixed index result with
        invoke := closureProjReuse fn arity fixed index result }).invoke a args =
        .Return vs a' at strictRun
    rw [same] at strictRun
    change closureProjReuse fn arity fixed index result a args = .Return vs a' at raw
    rw [same] at raw
    have returned := closureProject_return (tail := tail) closed installed emit adapt found
      store.writing setApp state strictRun
    have resultLen : imp.results.length = 1 := by
      simpa [RuntimeOp.signature] using results
    have valsLen : vs.length = 1 := (closureProjReuse_return raw).arity
    have takeVals : vs.take imp.results.length = vs := by
      rw [resultLen]
      exact List.take_of_length_le (Nat.le_of_eq valsLen)
    left
    obtain ⟨N, runs⟩ := returned
    refine ⟨N, fun fuel enough => ?_⟩
    obtain ⟨out, b', run, resultEq, post⟩ := runs fuel enough
    exact ⟨out, b', by simpa [same] using run, by simpa [takeVals] using resultEq,
      ⟨post.1, post.2⟩⟩
  · intro a a' b args tail msg state trapped ended
    rcases strict_trap trapped with rfl | ⟨_justified, raw⟩
    · exact (hostedExhausted_not_refused a (store.exhausted _ ended)).elim
    · exact (projectionReuse_trap raw (store.exhausted _ ended)).elim

end FirTalos.Linking.Joint
