module

public import FirTalos.Binary.ClosureJointPlacement
public import FirTalos.Binary.ClosureProjWalk
public import FirTalos.Binary.ClosureReuseTraps
import all FirTalos.Binary.ClosureAppState

/-! Non-releasing projections in both modes of the joint table. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Wasm Fir.Compiler.Contract Fir.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.Endless
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.BinaryModel
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots
open private nextClosureGlobals_getElem?_ne from FirTalos.Binary.ClosureAppState
open FirTalos.GenericTargetMachine Fir.Compiler.Primitives
open Fir.Wasm.Emit.BinaryNames (prepare reference)

/-- The state observed by the joint entry. The count is carried by the
same snapshot as the object and the captures. -/
def ClosureActive (eligible : Header → Prop) (_ : FwModule) (obj rem : Nat)
    (a : Store Host) (b : Store Unit) : Prop :=
  ClosureSnapshot eligible a.host b.globals.globals[obj]? b.globals.globals[rem]?
    (fun bits => ClosureJustified a [.i32 bits])

theorem ClosureActive.busy {eligible linked obj rem a b}
    (h : ClosureActive eligible linked obj rem a b) : a.host.closureRemaining ≠ 0 := by
  obtain ⟨_, _, count, _, _, _, _, pos, eq, _⟩ := h
  intro zero
  exact pos (UInt32.toNat_inj.mp (eq.trans zero))

theorem ClosureActive.keeps {eligible linked obj rem} {a a' : Store Host} {b b' : Store Unit}
    (h : ClosureActive eligible linked obj rem a b) (host : a'.host = a.host)
    (_mem : b'.mem = b.mem)
    (one : b'.globals.globals[obj]? = b.globals.globals[obj]?)
    (two : b'.globals.globals[rem]? = b.globals.globals[rem]?) :
    ClosureActive eligible linked obj rem a' b' := by
  unfold ClosureActive ClosureJustified ClosureFine at *
  rw [host, one, two]
  exact h

/-- Both operations use the same cell separation and pending-count invariant. -/
theorem closureState_iff {eligible : Header → Prop} {linked : FwModule}
    {T : Table} {g obj rem : Nat} {a : Store Host} {b : Store Unit} :
    (Idle T g obj rem a b ∨
      (CellsApart T g obj rem a b ∧ ClosureActive eligible linked obj rem a b)) ↔
      ClosureAppStateFor eligible T g obj rem a b := by
  constructor
  · intro active
    have parts := active.elim (fun h => h.toCellsApart) And.left
    exact ⟨⟨⟨_, List.getElem?_eq_getElem parts.objIn⟩, ⟨_, List.getElem?_eq_getElem parts.remIn⟩,
      parts.objFront, parts.remFront, parts.distinct, fun i h l => (parts.program i h l).1,
      fun i h l => (parts.program i h l).2⟩, active.imp (fun h => ⟨h.cell, h.host⟩) And.right⟩
  · intro state
    have h := state.sep
    have apart : CellsApart T g obj rem a b :=
      ⟨(List.getElem?_eq_some_iff.mp h.objInBounds.choose_spec).1,
        (List.getElem?_eq_some_iff.mp h.remInBounds.choose_spec).1, h.objNeFront, h.remNeFront, h.objNeRem,
        fun i h₁ h₂ => ⟨h.objSeparate i h₁ h₂, h.remSeparate i h₁ h₂⟩⟩
    exact state.state.imp (fun h => ⟨apart, h.2, h.1⟩) (fun h => ⟨apart, h⟩)

/-- The non-releasing projection operation, in both execution modes. -/
theorem closurePair_projection_operation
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
    let State := fun a b => R a b ∧ (Idle T g obj rem a b ∨
      (CellsApart T g obj rem a b ∧ ClosureActive SurvivesProjection art.linked obj rem a b))
    Mode (translated art.linked rows) hosts.env env' g State cut ends →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' State view cut ends (T.shape j) l q := by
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
  intro T State mode
  apply mode.lift impAt host
  refine ⟨?_, ?_⟩
  · intro a a' b st st' t fuel pre more done
    obtain ⟨rel, active⟩ := pre
    have parts : CellsApart T g (art.linked.cacheGlobalCount + 1) (art.linked.cacheGlobalCount + 2) a b :=
      active.elim (fun h => h.toCellsApart) And.left
    have snap := closureState_iff.mp active
    have step := closureProj_nonReleasing_walk (view := view) (R := R)
      (a' := a') (T := T) (s := st) (t := t) (s' := st') (fuel := fuel) (z := T.shape j) (eligible := SurvivesProjection)
      (n := translated art.linked rows) (by simp [translated, site.bytes.closed])
      (translated_emitted site.bytes) emit adapt found impAt
      (by simpa [RuntimeOp.signature] using results) host (store.reading.store rel)
    have advance : ∀ count left, ClosureGlobalsSeparate T g (art.linked.cacheGlobalCount + 1)
        (art.linked.cacheGlobalCount + 2) a b →
        R { clearFailure a with host := { (clearFailure a).host with closureRemaining := left } }
          { b with globals := { globals :=
              (nextClosureGlobals (art.linked.cacheGlobalCount + 1) (art.linked.cacheGlobalCount + 2)
                b.globals.globals count) } } := by
      intro count left _
      exact update (clearFailure a).host.closureApplication? left
        (nextClosureGlobals _ _ b.globals.globals count) (store.reading.clear rel)
        ⟨parts.objIn, parts.remIn, parts.objFront, parts.remFront, parts.distinct, parts.program⟩
        (by unfold nextClosureGlobals; split <;> simp)
        (fun _ x y => nextClosureGlobals_getElem?_ne x y)
    obtain ⟨b', t', rel', state', more', walk⟩ := step advance (fun _ _ h => h) snap more done
    exact .inl ⟨b', t', ⟨rel', closureState_iff.mpr state'⟩, more', walk⟩
  · intro a a' b st t fuel msg _ _ trap ends'
    exact (placed_closureProj_hostedStoreRel_trap site.resolved impAt src key trap
      (store.exhausted a' ends')).elim

end FirTalos.Linking.Joint
