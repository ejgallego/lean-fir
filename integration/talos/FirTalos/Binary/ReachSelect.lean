module

public import FirTalos.Binary.ReachReportFault
public import FirTalos.Binary.HostedFailure

/-!
# Restricting the two hosts to selected names

The source and target oracles give the same refusal for names outside
the table. Selection is a fact about reached dispatches, including a
dispatch that fails. The restricted source host has exactly the same
execution, and a strict host can only shorten it.
-/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking.SourceFailure
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge

variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32}
  {scope : Name → Prop} {π : Spec.ExclusivityPolicy .bits32} {input : SourceInput} {entry : Name}

/-- Both oracles decline unrelated names with one fixed reason.
Membership depends only on the name and is invariant under heap renaming. -/
noncomputable def restrict (scope : Name → Prop) (src : Spec.ExternalOracle .bits32) :
    Spec.ExternalOracle .bits32 := by
  classical
  exact fun q h w => if scope q.name then src q h w else .refuse "unselected"

noncomputable def restrictTarget (scope : Name → Prop) (tgt : TargetOracle) : TargetOracle := by
  classical
  exact fun n args s w => if scope n then tgt n args s w else .refuse "unselected"

theorem restrict_admissible (ok : Spec.ExternalOracle.Admissible m src) :
    Spec.ExternalOracle.Admissible m (restrict scope src) where
  preserves := by
    intro rt caller q o wf call v h w r reply
    unfold restrict at reply
    split at reply
    · exact ok.preserves rt caller q o wf call v h w r reply
    · cases reply
  equivariant := by
    intro ρ q args h k w heaps vals
    by_cases active : scope q.name
    · simpa only [restrict, active, ↓reduceIte] using ok.equivariant ρ q args h k w heaps vals
    · simp [restrict, active, Spec.Renaming.reply]

/-- At every reached external branch with successful binding, its name is selected. -/
def Selected (scope : Name → Prop) (m : Spec.Module) (π : Spec.ExclusivityPolicy .bits32)
    (src : Spec.ExternalOracle .bits32) (entry : Name) (input : SourceInput) : Prop :=
  AtDispatch m π src entry input (fun q => scope q.name)

/-- Only the ordinary oracle calls have to be selected. The source machine
implements panicCore directly, without consulting either oracle. -/
def SelectedOrReports (scope : Name → Prop) (m : Spec.Module) (π : Spec.ExclusivityPolicy .bits32)
    (src : Spec.ExternalOracle .bits32) (entry : Name) (input : SourceInput) : Prop :=
  AtDispatch m π src entry input (fun q => Spec.isPanicCore q.name q.attr = true ∨ scope q.name)

private theorem invoke_restrict {f : Name} {xs : Array (Spec.Value .bits32)} {st : Spec.State .bits32}
    (active : ∀ {q}, Spec.Dispatched m f xs q → Spec.isPanicCore q.name q.attr = true ∨ scope q.name) :
    Spec.invoke m (restrict scope src) st f xs = Spec.invoke m src st f xs := by
  unfold Spec.invoke
  cases found : m.program.findDecl? f with
  | none => rfl
  | some d =>
    have get (k : Spec.Decl → Spec.Exec (Spec.State .bits32)) : (Spec.need (some d) >>= k) = k d := rfl
    simp only [get]
    cases bound : Spec.bindParams [] d.params xs with
    | error => rfl
    | ok env =>
      cases typed : Fir.LeanIR.ImpureType.ofExpr? d.type with
      | none => rfl
      | some ty =>
        cases val : d.value with
        | code => rfl
        | extern attr =>
          cases packed : d.params.mapM (fun p => Spec.need (env.lookup p.fvarId)) with
          | error => simp only [bind, Except.bind, packed]
          | ok args =>
            have dispatched : Spec.isPanicCore f attr = true ∨ scope f := active
              (q := ⟨f, d.params, ty, args, (m.metaOf f).publicIO, attr, (m.metaOf f).resultMode⟩)
              ⟨rfl, d, found, val, rfl, typed, rfl, rfl, env, bound, packed⟩
            rcases dispatched with report | selected
            · simp only [Spec.external, Spec.ask, report, ↓reduceIte]
            · simp only [Spec.external, Spec.ask, restrict, selected, ↓reduceIte]

/-- Selection leaves the source transition at every time unchanged. -/
theorem restrict_atTime_with_reports (selected : SelectedOrReports scope m π src entry input) (n : Nat) :
    Spec.atTime m π (restrict scope src) (Spec.start m entry input.args input.rt) n =
      Spec.atTime m π src (Spec.start m entry input.args input.rt) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Spec.atTime, Spec.atTime, ih]
    cases at_ : Spec.atTime m π src (Spec.start m entry input.args input.rt) n with
    | inl => rfl
    | inr st =>
      change Spec.step m π (restrict scope src) st = Spec.step m π src st
      have advance : Spec.advance m π (restrict scope src) st = Spec.advance m π src st := by
        rcases st with ⟨ctrl, frames, rt⟩
        cases ctrl with
        | call f xs =>
          have same := invoke_restrict (src := src) (st := ⟨.call f xs, frames, rt⟩)
            (fun {q} h => selected at_ h)
          simp only [Spec.advance, same]
        | _ => rfl
      unfold Spec.step
      rw [advance]

theorem restrict_atTime (selected : Selected scope m π src entry input) (n : Nat) :
    Spec.atTime m π (restrict scope src) (Spec.start m entry input.args input.rt) n =
      Spec.atTime m π src (Spec.start m entry input.args input.rt) n :=
  restrict_atTime_with_reports (fun at_ sent => .inr (selected at_ sent)) n

end FirTalos.Linking.SourceFailure

namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.CompiledDecode
open Headroom SourceFailure

/-- Restrict hosted agreement to the names that actually use the oracle.
A visible fault retains its original source prefix and the exact failing step. -/
theorem transferable_selected_with_reports {calls : CallGuard} {mod : Spec.Module} {entries : Array Name} {entry : Name}
    [FirTalos.ClosureShapes.Serves mod.program (.lists calls)]
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    {input : SourceInput} {initial : TargetInit}
    (legal : LegalInput mod entry (instanceSlots h.artifact) src
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input initial)
    {scope : Name → Prop}
    (visibleNames : SelectedOrReports scope mod (Spec.stickyRcPolicy .bits32) src entry input)
    (regular : AtDispatch mod (Spec.stickyRcPolicy .bits32) src entry input
      (fun q => Spec.isPanicCore q.name q.attr = true ∨ OrdinaryPrivate q))
    (served : ∀ reason, PaidOracleRel mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic))
      (restrict scope (strict reason src)) tgt)
    {b : RawTargetBehavior} (runs : instanceRunsIn (.lists calls) hostedServices
      tgt h.artifact h.exportSymbol initial b)
    {u : SourceBehavior} (behavior : SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input u) :
    Transferable input.rt.world b u ∨
      PublicFault mod (Spec.stickyRcPolicy .bits32) src entry input u ∧ HostFault b := by
  obtain ⟨world, quiet | ⟨n, tr, w, why, failed⟩⟩ :=
    outcome_with_reports accepted accepted.start.2 admissible legal.args legal.owned regular behavior "a"
  · rcases quiet with closed | wrong | publicFault
    · exact .inl (.inl closed)
    · exact .inl (.inr (.inl wrong))
    · obtain ⟨_, wrong, _⟩ := publicFault.reports
      exact (transferable_wrong_or_hostFault b wrong).imp_right fun failed => ⟨publicFault, failed⟩
  left
  have follow (reason : String) : Followed mod (ClosureTables.ofModule h.artifact.symbolic)
      (restrict scope (strict reason src)) tgt False :=
    ⟨restrict_admissible (strict_admissible admissible), served reason, False.elim⟩
  obtain ⟨other, ne, failed'⟩ :=
    strict_fails_twice accepted.start.2 (r := "a") (s := "b") (by decide) failed
  rw [← restrict_atTime_with_reports (AtDispatch.strict_run visibleNames accepted.start.2 "a")] at failed
  rw [← restrict_atTime_with_reports (AtDispatch.strict_run visibleNames accepted.start.2 "b")] at failed'
  exact .inr (.inr (.inl ⟨hosted_exhausts h accepted request legal start
      (follow "a") (follow "b") failed failed' ne runs, world⟩))

end FirTalos.Linking.Joint
