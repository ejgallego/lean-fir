import FirTalos.Binary.ClosureJointPlacement
import FirTalos.Binary.ClosureProjWalk
import FirTalos.Binary.ClosureReuseTraps

/-! Successful projections at a joint table site, including cached programs. -/
set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.Endless
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.BinaryModel
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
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

/-- A shared or persistent application can project all its captures. An
exclusive application can use the same walk up to its releasing projection. -/
theorem closurePair_projection_walk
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
    {V : Type} {view : Store Unit → V} {z : Shape} {eligible : Header → Prop}
    {a a' : Store Host} {b : Store Unit} {st st' t : Locals} {fuel start world : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {low : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    (rel : HostedStoreRel (translated art.linked rows) (Linker.table before art.linked c ρ)
      start g world dispatch descriptors low a b)
    (state : ClosureAppStateFor eligible (Linker.table before art.linked c ρ) g obj rem a b)
    (last : a.host.closureRemaining = 1 → ∀ h, eligible h → SurvivesProjection h)
    (more : More z st t)
    (done : execOne fuel hosted.adapted.wasmModule a st (.call l) hosts.env = .Fallthrough a' st') :
    ∃ b' t',
      HostedStoreRel (translated art.linked rows) (Linker.table before art.linked c ρ)
        start g world dispatch descriptors low a' b' ∧
      ClosureAppStateFor eligible (Linker.table before art.linked c ρ) g obj rem a' b' ∧
      More z st' t' ∧
      ∀ rest frames,
        Walk (translated art.linked rows)
          (Quiet view (callDepth frames) b') (Quiet view (callDepth frames) b)
          ⟨b, .running t (q ++ rest), frames⟩
          ⟨b', .running t' rest, frames⟩ := by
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
  obtain ⟨i, recycle, f', wf, rfl, emit, adapt, found⟩ :=
    closureProj_cache_hit site.bytes site.placed.floor site.frontier made
      (there f (List.mem_singleton_self _)) target hit
  exact closureProj_hostedStoreRel_nonReleasing_walk (view := view)
    (by simp [translated, site.bytes.closed]) (translated_emitted site.bytes)
    emit adapt found impAt (by simpa [RuntimeOp.signature] using results) host rel last state more done

end FirTalos.Linking.Joint
