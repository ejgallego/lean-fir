import FirTalos.Binary.JointApplication

/-!
# An observer for panic aliases

Mark every successful panic event in a second view of the same host
execution. A source dispatch already supplies its actual message.
An unmatched panic is visible even if the message pointer is invalid.
With the quiet joint table the second view must be empty.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps
open SourceFailure FirTalos.Binary.ExternalOracleBridge

variable {m : Spec.Module} {entry : Name} {input : SourceInput} {src : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {tables : ClosureTables} {calls : CallGuard}
  {tr : Array ConcreteExternalEvent}

local notation "policy" => (Spec.stickyRcPolicy WordSize.bits32)

structure QuietRun (m : Spec.Module) (entry : Name) (src : Spec.ExternalOracle .bits32)
    (input : SourceInput) : Prop where
  live : ∀ {i s}, Spec.atTime m policy src (Spec.start m entry input.args input.rt) i = .inr s →
    Spec.publicTrace m s.rt.trace = #[]
  failed : ∀ {i t w why}, Spec.atTime m policy src (Spec.start m entry input.args input.rt) i =
    .inl (.definedFail t w why) → Spec.publicTrace m t = #[]

/-- Strict replies suffice for the watched simulation. Any fault of that
simulation would also be a fault with the original source host. -/
theorem strict_quiet {scope : Name → Prop}
    (calls : Listed scope m entry) (empty : m.initOrder = [])
    (privateCalls : ∀ oracle, Selected scope m policy oracle entry input →
      PrivateRun m policy oracle entry input)
    (trace : input.rt.trace = #[]) :
    QuietRun m entry (strict "unselected" src) input ∧
      ∀ i t, Spec.atTime m policy (strict "unselected" src)
        (Spec.start m entry input.args input.rt) i = .inl (.goesWrong t) →
        Spec.atTime m policy src (Spec.start m entry input.args input.rt) i = .inl (.goesWrong t) ∧
        Spec.publicTrace m t = #[] := by
  have same := follows_reached (strict_follows (src := src) "unselected")
    (kept_quiet_at _ (privateCalls _ (calls.selected empty _ input)) input.rt.world) empty
    ⟨by simp [trace, Spec.publicTrace], rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i s at_
    have now := same i
    rw [at_] at now
    exact now.2.1
  · intro i t w why at_
    have now := same i
    rw [at_] at now
    exact now.1.1
  · intro i t bad
    have now := same i
    rw [bad] at now
    exact ⟨now.1, now.2.choose_spec.1⟩

def NoReports (tr : Array ConcreteExternalEvent) : Prop :=
  ∀ e ∈ tr, e.isPanicCore = false

theorem NoReports.prefix {pre : Array ConcreteExternalEvent} (ok : NoReports tr)
    (_le : pre.size ≤ tr.size) (same : ∀ i, i < pre.size → tr[i]? = pre[i]?) : NoReports pre := by
  intro e mem
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
  apply ok
  exact Array.mem_of_getElem? ((same i lt).trans (Array.getElem?_eq_getElem lt))

def watchPanic (m : Spec.Module) (calls : CallGuard) (tables : ClosureTables) :
    DispatchObserver hostedServices m tables (.lists calls) where
  observe tgt e :=
    if e.isPanicCore then some ((hostedServices.observe tgt e).getD (.report ""))
    else hostedServices.observe tgt e
  agrees := by
    intro tgt e match_
    split
    · next yes =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, msg, _, _, _, obs⟩ := match_ yes
      rw [obs]
      rfl
    · rfl

theorem NoReports.of_watch {t : Array (Spec.Event .bits32)}
    (quiet : Spec.publicTrace m t = #[])
    (rel : TraceRel Eq (tr.filterMap ((watchPanic m calls tables).observe tgt)) (publicObservedTrace m t)) :
    NoReports tr := by
  have none : tr.filterMap ((watchPanic m calls tables).observe tgt) = #[] := by
    rw [Array.ext rel.1 rel.2, publicObservedTrace, quiet, Array.map_empty]
  intro e mem
  apply Bool.eq_false_iff.mpr
  intro yes
  have seen : (hostedServices.observe tgt e).getD (.report "") ∈
      tr.filterMap ((watchPanic m calls tables).observe tgt) :=
    Array.mem_filterMap.mpr ⟨e, mem, by simp only [watchPanic, yes, ↓reduceIte]⟩
  rw [none] at seen
  simp at seen

end FirTalos.Linking.Joint
