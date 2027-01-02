module

public import FirTalos.Binary.PanicCoreReached

/-! Recover the source dispatch for every report in a simulated trace.
A second observation on exactly the same execution distinguishes any
unmatched report by an event outside the image of source observation. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit.ResidentPanicReport
open FirTalos FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.Linking.Headroom

def marker : Spec.Event .bits32 :=
  ⟨panicFunction.name, #[.string ""], .string "", 0, none⟩

def HasReporter (mod : Spec.Module) : Prop :=
  ∃ decl attr, mod.program.findDecl? panicFunction.name = some decl ∧ decl.value = .extern attr ∧
    Spec.isPanicCore panicFunction.name attr = true

variable {mod : Spec.Module} {tables : ClosureTables} {calls : FirTalos.Concrete.CallGuard}
  {tgt : TargetOracle} {trace : Array ConcreteExternalEvent} {t : Array (Spec.Event .bits32)}

private theorem no_marker (present : HasReporter mod) (e : Spec.Event .bits32) :
    observed mod e ≠ .io marker := by
  intro eq
  have same : e = marker := by
    unfold observed at eq
    dsimp only at eq
    split at eq <;> repeat' first | split at eq | exact Observed.io.inj eq | contradiction
  subst e
  obtain ⟨decl, attr, found, ext, panic⟩ := present
  simp [observed, marker, found, ext, panic] at eq

def Matched (mod : Spec.Module) (tables : ClosureTables) (calls : FirTalos.Concrete.CallGuard)
    (tgt : TargetOracle) (e : ConcreteExternalEvent) : Prop :=
  e.isPanicCore = true → DispatchedReport mod tables (.lists calls) (hostedServices.observe tgt) e

open Classical in
noncomputable def watch (mod : Spec.Module) (calls : FirTalos.Concrete.CallGuard) (tables : ClosureTables) :
    DispatchObserver hostedServices mod tables (.lists calls) where
  observe tgt e := if Matched mod tables calls tgt e then hostedServices.observe tgt e else some (.io marker)
  agrees := fun _ _ h => ite_eq_left h

structure Covered (mod : Spec.Module) (tables : ClosureTables) (calls : FirTalos.Concrete.CallGuard)
    (tgt : TargetOracle) (limited : Prop) (trace : Array ConcreteExternalEvent) : Prop where
  matched : ∀ e ∈ trace, Matched mod tables calls tgt e
  fits : limited → payloadBytes (trace.filterMap panicObservation) ≤ floorReportBytes

variable {limited : Prop}

private theorem agree_filter {f g : ConcreteExternalEvent → Option Observed}
    (eq : ∀ e ∈ trace, f e = g e) : trace.filterMap f = trace.filterMap g := by
  obtain ⟨l⟩ := trace
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    rw [show (⟨l ++ [e]⟩ : Array ConcreteExternalEvent) = (Array.mk l).push e by simp [Array.push]] at *
    rw [Array.filterMap_push (by simp), Array.filterMap_push (by simp), eq e (by simp),
      ih (fun a h => eq a (Array.mem_push.mpr (.inl h)))]

theorem Covered.of_simulation (present : HasReporter mod)
    (rel : TraceRel Eq (trace.filterMap ((watch mod calls tables).observe tgt))
      (Simulation.publicObservedTrace mod t))
    (bound : limited → reportBytes mod t ≤ floorReportBytes) :
    Covered mod tables calls tgt limited trace := by
  have matched : ∀ e ∈ trace, Matched mod tables calls tgt e := by
    intro e mem
    by_contra bad
    have inside : Observed.io marker ∈ trace.filterMap ((watch mod calls tables).observe tgt) :=
      Array.mem_filterMap.mpr ⟨e, mem, by simp only [watch, ite_eq_right bad]⟩
    rw [Array.ext rel.1 rel.2] at inside
    obtain ⟨event, _, eq⟩ := Array.mem_map.mp inside
    exact no_marker present event eq
  rw [agree_filter (g := hostedServices.observe tgt)
    (fun e h => (watch mod calls tables).agrees tgt e (matched e h))] at rel
  exact ⟨matched, fun on => (panicBytes_le_source rel).trans (bound on)⟩

private theorem payload_append (xs ys : Array Observed) :
    payloadBytes xs ≤ payloadBytes (xs ++ ys) := by
  obtain ⟨l⟩ := ys
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l y ih =>
    rw [show xs ++ (⟨l ++ [y]⟩ : Array Observed) = (xs ++ Array.mk l).push y by
      simp [Array.push, List.append_assoc]]
    cases y <;> simp [payloadBytes] at * <;> omega

theorem Covered.prefix {pre : Array ConcreteExternalEvent}
    (ok : Covered mod tables calls tgt limited trace)
    (le : pre.size ≤ trace.size) (same : ∀ i, i < pre.size → (trace)[i]? = pre[i]?) :
    Covered mod tables calls tgt limited pre := by
  have front : trace.extract 0 pre.size = pre := by
    apply Array.ext (by simp [Nat.min_eq_left le])
    intro i _ hi
    have atIndex := same i hi
    rw [Array.getElem?_eq_getElem (hi.trans_le le), Array.getElem?_eq_getElem hi] at atIndex
    simpa using Option.some.inj atIndex
  have eq : trace = pre ++ trace.extract pre.size trace.size := by
    rw [← front, Array.size_extract, Nat.sub_zero, Nat.min_eq_left le, Array.extract_append_extract,
      Nat.zero_min, Nat.max_eq_right le, Array.extract_size]
  rw [eq] at ok
  refine ⟨fun e h => ok.matched e (by simp [h]), fun on => ?_⟩
  have fit := ok.fits on
  rw [Array.filterMap_append (by simp)] at fit
  exact (payload_append _ _).trans fit

end FirTalos.Binary.PanicCoreService
