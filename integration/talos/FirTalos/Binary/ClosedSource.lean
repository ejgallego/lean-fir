import FirTalos.Binary.InternalHeadroom
import FirTalos.HostedResetReuseExec
import FirTalos.HostedGeneralExternalCall

/-!
# Closed source executions with runtime imports

The binary proof needs the original world on returns and silent divergence
and an empty prefix on source faults. Runtime imports (allocation, projection,
reference counting, etc.) do not give the source machine an external call.
We reason directly about its transitions, including recursive calls, over-
application and lazy frames, without any termination or safety hypothesis.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract FirTalos.HostedSteps

/-- A declaration lookup never resolves to an external. -/
def InternalDecls (m : Spec.Module) : Prop :=
  ∀ f d, m.program.findDecl? f = some d → ∀ a, d.value ≠ .extern a

namespace ClosedSource

open private NoFail noFail_pure noFail_bind noFail_need noFail_ensure noFail_live
  noFail_checkedValue noFail_scopeArg noFail_arrayMapM noFail_releaseAt noFail_ctorAt
  noFail_tag noFail_scalarRead noFail_unbox from FirTalos.HostedBalancedRC
open private noFail_modifyCtor noFail_ctorWrite noFail_bindParams from FirTalos.HostedResetReuseExec
open private noFail_discriminator_gen from FirTalos.HostedGeneralSimulation
open private noFail_observe from FirTalos.HostedGeneralExternalCall

variable {m : Spec.Module} {w : Nat} {st : Spec.State .bits32}
  {π : Spec.ExclusivityPolicy .bits32} {oracle : Spec.ExternalOracle .bits32}

/-- A pending initializer is the only way a return frame can fail with
a defined failure, even when the declaration table is closed. -/
private def Plain : List (Spec.Frame .bits32) → Prop
  | [] => True
  | .init .. :: _ => False
  | _ :: fs => Plain fs

private structure Quiet (w : Nat) (s : Spec.State .bits32) : Prop where
  trace : s.rt.trace = #[]
  world : s.rt.world = w
  frames : Plain s.frames
  control : match s.control with
    | .initialize rest .. => rest = []
    | _ => True

/-- Invalid instructions may go wrong. A defined failure needs an
external or initialization step. -/
private def Keeps {α : Type} (P : α → Prop) : Spec.Exec α → Prop
  | .ok v => P v
  | .error .invalid => True
  | .error (.failure _) => False

private theorem bind {α β : Type} {x : Spec.Exec α} {k : α → Spec.Exec β} {P : β → Prop}
    (ok : NoFail x) (next : ∀ y, Keeps P (k y)) : Keeps P (x >>= k) := by
  cases x with
  | ok v => exact next v
  | error e =>
    cases e with
    | invalid => trivial
    | failure f => exact (ok f rfl).elim

private theorem pureOk {α : Type} {P : α → Prop} {v : α}
    (ok : P v) : Keeps P (pure v) := ok

private theorem invalid {α : Type} {P : α → Prop} :
    Keeps P (throw Spec.Fault.invalid) := by trivial

private theorem fold {α β : Type} {f : α → β → Spec.Exec α}
    (ok : ∀ acc v, NoFail (f acc v)) (xs : Array β) (acc : α) :
    NoFail (xs.foldlM f acc) := by
  rw [← Array.foldlM_toList]
  induction xs.toList generalizing acc with
  | nil => exact noFail_pure _
  | cons x _ ih => rw [List.foldlM_cons]; exact noFail_bind (ok acc x) ih

private theorem persist (depth : Nat) (h : Spec.Heap .bits32) (v : Spec.Value .bits32) :
    NoFail (Spec.persistAt depth h v) := by
  induction depth generalizing h v with
  | zero =>
    cases v with
    | object ref => cases ref <;> first | exact noFail_pure _ | (intro _ e; cases e)
    | _ => exact noFail_pure _
  | succ n ih =>
    cases v with
    | object ref =>
      cases ref with
      | tagged _ _ => exact noFail_pure _
      | heap l =>
        unfold Spec.persistAt
        refine noFail_bind (noFail_live _ _) fun c => ?_
        split
        · exact noFail_pure _
        · exact fold ih _ _
    | _ => exact noFail_pure _

private theorem retain (h : Spec.Heap .bits32) (v : Spec.Value .bits32) (n : Nat) (c : Bool) :
    NoFail (Spec.retains h v n c) := by
  unfold Spec.retains
  refine noFail_bind (noFail_ensure _ _) fun _ => ?_
  split
  · intro _ e; cases e
  · exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
  · exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
  · exact noFail_bind (noFail_live _ _) fun _ => noFail_pure _

private theorem release (h : Spec.Heap .bits32) (v : Spec.Value .bits32) (c : Bool)
    (count : Option Nat) : NoFail (Spec.release h v c count) := by
  unfold Spec.release
  repeat' first
    | exact noFail_releaseAt _ _ _
    | exact noFail_ensure _ _
    | exact noFail_need _
    | exact noFail_live _ _
    | refine noFail_bind ?_ (fun _ => ?_)
    | split
    | (intro _ e; cases e)

private theorem literal (h : Spec.Heap .bits32) (l : Lean.Compiler.LCNF.LitValue) :
    NoFail (Spec.literal h l) := by
  cases l <;> simp only [Spec.literal]
  all_goals first | exact noFail_pure _
                  | split
  · exact noFail_bind (noFail_tag _) fun _ => noFail_pure _
  · exact noFail_pure _

private theorem continueLet (h : Quiet w st) (s : Spec.Scope .bits32) (x : FVarId)
    (t : ImpureType) (k : Spec.Code) (v : Spec.Value .bits32) :
    Keeps (Quiet w) (Spec.continueLet st s x t k v) := by
  unfold Spec.continueLet
  exact bind (noFail_checkedValue _ _) fun _ => pureOk ⟨h.trace, h.world, h.frames, trivial⟩

local macro "quiet_steps " h:ident : tactic => `(tactic|
  repeat' first
    | exact invalid
    | exact pureOk ⟨($h).trace, ($h).world, ($h).frames, trivial⟩
    | exact continueLet ⟨($h).trace, ($h).world, ($h).frames, ($h).control⟩ _ _ _ _ _
    | exact noFail_pure _
    | exact noFail_need _
    | exact noFail_ensure _ _
    | exact noFail_live _ _
    | exact noFail_ctorAt _ _
    | exact noFail_scalarRead _ _ _ _
    | exact noFail_unbox _ _ _
    | exact noFail_tag _
    | exact noFail_arrayMapM (noFail_scopeArg _) _
    | exact noFail_scopeArg _ _
    | exact noFail_bindParams
    | exact noFail_checkedValue _ _
    | exact noFail_discriminator_gen _ _
    | exact noFail_ctorWrite
    | exact literal _ _
    | exact retain _ _ _ _
    | exact release _ _ _ _
    | refine noFail_modifyCtor (fun _ => ?_)
    | refine bind ?_ (fun _ => ?_)
    | refine noFail_bind ?_ (fun _ => ?_)
    | split
    | (intro _ e; cases e))

set_option maxHeartbeats 1000000 in
private theorem evalLet (h : Quiet w st) (s : Spec.Scope .bits32)
    (d : Lean.Compiler.LCNF.LetDecl .impure) (k : Spec.Code) :
    Keeps (Quiet w) (Spec.evalLet m π st s d k) := by
  simp only [Spec.evalLet, Spec.Scope.get, Spec.Constructor.usizeIndex]
  quiet_steps h

set_option maxHeartbeats 1000000 in
private theorem runCode (h : Quiet w st) (s : Spec.Scope .bits32) (k : Spec.Code) :
    Keeps (Quiet w) (Spec.runCode m π st s k) := by
  cases k <;> simp only [Spec.runCode, Spec.Scope.get, Spec.Constructor.usizeIndex]
  all_goals first | exact evalLet h _ _ _ | quiet_steps h

private theorem applyClosure (h : Quiet w st) (v : Spec.Value .bits32)
    (args : Array (Spec.Value .bits32)) :
    Keeps (Quiet w) (Spec.applyClosure m st v args) := by
  unfold Spec.applyClosure
  repeat' first
    | exact fold (fun x y => retain x y 1 true) _ _
    | exact invalid
    | exact pureOk ⟨h.trace, h.world, h.frames, trivial⟩
    | exact noFail_need _
    | exact noFail_ensure _ _
    | exact noFail_live _ _
    | exact noFail_bindParams
    | exact release _ _ _ _
    | refine bind ?_ (fun _ => ?_)
    | split

private theorem invoke (decls : InternalDecls m) (h : Quiet w st) (f : Name)
    (args : Array (Spec.Value .bits32)) :
    Keeps (Quiet w) (Spec.invoke m oracle st f args) := by
  unfold Spec.invoke
  cases found : m.program.findDecl? f with
  | none => trivial
  | some d =>
    cases value : d.value with
    | extern a => exact (decls _ _ found a value).elim
    | code body =>
      have get (k : Spec.Decl → Spec.Exec (Spec.State .bits32)) :
          (Spec.need (some d) >>= k) = k d := rfl
      simp only [get, value]
      quiet_steps h

private def Stopped (w : Nat) : Spec.Outcome .bits32 → Prop
  | .terminates tr u _ => tr = #[] ∧ u = w
  | .goesWrong tr => tr = #[]
  | _ => False

private def Step (w : Nat) : Spec.Transition .bits32 → Prop
  | .inr next => Quiet w next
  | .inl out => Stopped w out

private theorem next {x : Spec.Exec (Spec.State .bits32)} (h : Keeps (Quiet w) x) :
    Keeps (Step w) (do return .inr (← x)) := by
  cases x with
  | ok => exact h
  | error e => cases e <;> exact h

private theorem advance (decls : InternalDecls m) (h : Quiet w st) :
    Keeps (Step w) (Spec.advance m π oracle st) := by
  unfold Spec.advance
  have ctrl := h.control
  cases eq : st.control with
  | «initialize» ns e xs =>
    rw [eq] at ctrl
    have : ns = [] := ctrl
    subst ns
    exact next (x := Spec.initNext m st [] e xs) (show Quiet w { st with control := .call e xs } from
      ⟨h.trace, h.world, h.frames, trivial⟩)
  | call f args => exact next (invoke decls h f args)
  | apply v args => exact next (applyClosure h v args)
  | code sc k => exact next (runCode h sc k)
  | ret v mode =>
    have fs := h.frames
    cases stack : st.frames with
    | nil =>
      exact bind (noFail_observe _ _) fun _ => pureOk ⟨h.trace, h.world⟩
    | cons frame rest =>
      rw [stack] at fs
      cases frame with
      | init => exact False.elim fs
      | apply => exact pureOk ⟨h.trace, h.world, fs, trivial⟩
      | bind s x t k =>
        exact next (continueLet (st := {st with frames := rest})
          ⟨h.trace, h.world, fs, ctrl⟩ s x t k v)
      | ground => exact bind (persist _ _ _) fun _ => pureOk ⟨h.trace, h.world, fs, trivial⟩
      | cache f =>
        simp only [Spec.cache, bind_assoc, pure_bind]
        refine bind (persist _ _ _) fun _ => ?_
        exact pureOk ⟨h.trace, h.world, fs, trivial⟩

private theorem step (decls : InternalDecls m) (h : Quiet w st) :
    Step w (Spec.step m π oracle st) := by
  have ok := advance (π := π) (oracle := oracle) decls h
  unfold Spec.step
  cases eq : Spec.advance m π oracle st with
  | ok => rw [eq] at ok; exact ok
  | error e =>
    cases e with
    | invalid => exact h.trace
    | failure => rw [eq] at ok; exact False.elim ok

private theorem atTime (decls : InternalDecls m) (h : Quiet w st) (n : Nat) :
    Step w (Spec.atTime m π oracle st n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Spec.atTime]
    cases eq : Spec.atTime m π oracle st n with
    | inl => rw [eq] at ih; exact ih
    | inr => rw [eq] at ih; exact step decls ih

private theorem path {states : Nat → Spec.State .bits32}
    (decls : InternalDecls m) (h : Quiet w st)
    (p : Spec.Path m π oracle st states) (n : Nat) : Quiet w (states n) := by
  have ok := atTime (π := π) (oracle := oracle) decls h n
  rw [p.atTime_eq n] at ok
  exact ok

/-- Complete list of possible observable behaviors of a closed invocation. -/
inductive Result (w : Nat) : SourceBehavior → Prop where
  | returns (r : SourceResult) : Result w (.terminates #[] w r)
  | diverges : Result w (.silentDiverges #[] w)
  | fault : Result w (.goesWrong #[])

/-- No source safety hypothesis is needed. A fault always has an empty
prefix, and no reactive run is possible. -/
theorem outcome {entry : Name} {input : SourceInput} {u : SourceBehavior}
    (decls : InternalDecls m) (empty : m.initOrder = [])
    (behavior : SourceBehaves m π oracle entry input u) :
    Result input.rt.world u := by
  obtain ⟨trace, raw, run, matchRun⟩ := behavior
  have initial : Quiet input.rt.world (Spec.start m entry input.args input.rt) :=
    ⟨trace, rfl, trivial, empty⟩
  cases run with
  | @finite n _ ended =>
    have ok := atTime (π := π) (oracle := oracle) decls initial n
    rw [ended] at ok
    change Stopped _ raw at ok
    cases raw with
    | terminates tr w obs =>
      dsimp only at matchRun
      obtain ⟨_, _, _, _, _, _, rfl⟩ := matchRun
      change tr = #[] ∧ w = _ at ok
      rcases ok with ⟨rfl, rfl⟩
      simp only [Spec.publicTrace, Array.filter_empty, Array.map_empty]
      exact .returns _
    | goesWrong tr =>
      change tr = #[] at ok
      subst tr
      dsimp only at matchRun
      rw [matchRun]
      simp only [Spec.publicTrace, Array.filter_empty, Array.map_empty]
      exact .fault
    | _ => exact False.elim ok
  | silent p stays =>
    obtain ⟨n, after⟩ := stays
    have same := (after n le_rfl).2.symm.trans (path decls initial p n).world
    have emptyTrace := (after n le_rfl).1.symm.trans (path decls initial p n).trace
    dsimp only at matchRun
    rw [matchRun, same, emptyTrace]
    simp only [Spec.publicTrace, Array.filter_empty, Array.map_empty]
    exact .diverges
  | reactive p emits =>
    obtain ⟨n, more⟩ := emits.2 0
    rw [(path decls initial p n).trace] at more
    simp at more

end ClosedSource

open Lean.Compiler Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open Fir.Wasm.Emit.BinaryNames (prepare)

/-- Check the import keys of the same module that gets linked. -/
def RuntimeOnly (s : Fir.Wasm.Module) : Prop :=
  ∀ i ∈ s.imports, ∃ op, i.key = .runtime op

theorem RuntimeOnly.internal {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (runtime : RuntimeOnly h.artifact.symbolic) : InternalDecls mod := by
  intro f d found a ext
  obtain ⟨_, i, at_, key, _⟩ := ExternalImportMap.of_compiled h _ _ _ found ext
  obtain ⟨_, rt⟩ := runtime i (Array.mem_of_getElem? at_)
  rw [key] at rt
  cases rt

theorem InternalDecls.no_request {mod : Spec.Module} (decls : InternalDecls mod)
    (req : Spec.Request .bits32) : ¬ req.wellFormed mod := by
  rintro ⟨_, decl, found, extern, _⟩
  exact decls _ decl found _ extern

/-- Regular nonvoid exports with resident runtime operations. The import
keys discharge the source world and fault-prefix conditions as well as
the host relation. Layout and the implementations of the operations are
still required. No claim about binary resource headroom is made here. -/
theorem binaryArtifactRefines_regular_runtime
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {code : Linker.Code} {ρ : Nat → Nat}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (runtime : RuntimeOnly artifact.artifact.source)
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ)
    (adaptable : ∀ m n, Fir.Wasm.lower mod.program = .ok m →
      Fir.Wasm.Emit.CachedExport.route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (regular : (mod.metaOf entry).initClass = .regular)
    (result : (artifact.abi : HostedAbi).results ≠ []) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (h.artifact.symbolic = art.source →
      Renaming.Tables art.source (prepare art.source) (Fir.Wasm.Emit.BinaryNames.reference art.source) →
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      ResidentOperations art h.artifact code ρ rows hosts tgt init) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source ops
  have ok := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  obtain ⟨_, same, _⟩ := EntryLink.compiled ok h empty
  have decls := RuntimeOnly.internal h (by rw [same]; exact runtime)
  obtain ⟨_, _, _, found, isCode, repr, kept⟩ := Internal.internal_entry artifact h accepted same result
  have slots : Fir.Wasm.cachedDeclarationNames mod.program = #[] := by
    rw [← hostedArtifact_initializers_eq h.compiled, same, empty]
  have noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program,
      (mod.metaOf n).initClass ≠ .simpleGround := by simp [slots]
  refine binaryArtifactRefines_of_hostedRefinement artifact h accepted empty layout
    (hosted_regular_result h accepted found regular isCode repr kept) ops ?_ ?_
  · intro _ input _ u run
    cases ClosedSource.outcome decls (accepted_start accepted).2 run with
    | returns | diverges => exact .inl rfl
    | fault => exact .inr rfl
  exact (compiled_meetsContract_of_regular_protocol (reuse := .lists CallGuard.strict)
    h src tgt accepted noGround admissible (fun req _ _ _ _ _ wf => (decls.no_request req wf).elim)
    found regular isCode repr kept adaptable).1

end FirTalos.Linking
