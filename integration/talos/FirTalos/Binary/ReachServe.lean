import FirTalos.Binary.ReachSelect
import FirTalos.Binary.JointTable

/-!
# External calls selected by the helper table

A restricted host needs the table's answer for a covered name only.
This yields transfer for the hosted execution with the restricted target
host. Placement of the selected helpers remains a separate obligation.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.CompiledDecode
open Headroom SourceFailure

/-- Two distinct strict oracles can share a target only if every
representable request they must relate succeeds without a report. -/
theorem strictPair_total {mod : Spec.Module} {src : Spec.ExternalOracle .bits32}
    {tgt : TargetOracle} {rel : HeapRelation} {r s : String}
    (different : s ≠ r) (first : OracleRel mod rel (strict r src) tgt)
    (second : OracleRel mod rel (strict s src) tgt)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {mem : MemoryState}
    {am : AddrMap} {args : Array ConcreteValue} {w : Nat}
    (wf : q.wellFormed mod) (typed : q.typed h = true) (live : LiveArgs h q.args)
    (memory : rel h mem am) (related : TraceRel (SpecValueRel am) args q.args) :
    ∃ v h' w', src q h w = .ok v h' w' none := by
  have one := first q h mem am args w wf typed live memory related
  have two := second q h mem am args w wf typed live memory related
  have conflict (a : tgt q.name args mem w = .refuse r) (b : tgt q.name args mem w = .refuse s) :
      False := by
    have eq := b.symm.trans a
    cases eq
    exact different rfl
  unfold strict at one two
  cases reply : src q h w with
  | ok v h' w' report =>
    cases report with
    | none => exact ⟨v, h', w', rfl⟩
    | some msg =>
      rw [reply] at one two
      exact False.elim (conflict one two)
  | refuse reason | panic reason =>
    rw [reply] at one two
    exact False.elim (conflict one two)

variable {prims : Primitives} {host : Spec.Module → TargetOracle}
    {covers : Spec.Module → Name → Prop} {mod : Spec.Module} {entry : Name}
    {src : Spec.ExternalOracle .bits32}

/-- The strict, selected host follows using only the table's existing
per-request answers. This statement does not require CoversExternals. -/
theorem Served.selected (served : Served prims host covers) (quiet : NoPanicCore covers)
    (prog : ProgramFacts mod entry) (agrees : Interprets mod prims src)
    (tables : ClosureTables) (reason : String) :
    OracleRel mod (MemRel true tables) (restrict (covers mod) (strict reason src))
      (typedTarget mod tables (restrictTarget (covers mod) (host mod))) := by
  intro q h s am args w wf typed live mem vals
  have here : TypedCall mod tables q.name args s := ⟨q, h, am, rfl, wf, typed, live, mem, vals⟩
  by_cases sel : covers mod q.name
  · have io : q.publicIO = false := by
      obtain ⟨_, d, found, ext, _, _, same, _⟩ := wf
      exact same.symm.trans (prog.priv _ d found _ ext (quiet sel found ext))
    obtain ⟨v, h', ok⟩ := served.total w prog sel wf typed live mem
    have same : strict reason src q h w = .ok v h' w none := strict_ok.mpr ⟨(agrees q h w wf io).trans ok, rfl⟩
    simp only [restrict, restrictTarget, typedTarget, here, sel, ↓reduceIte, same]
    rcases served.related prog sel wf typed live mem vals ok with
      ⟨e, out, _⟩ | ⟨x, t, am', out, size, ext, next, val, _⟩
    · exact .inl ⟨e, out⟩
    · exact .inr ⟨x, t, am', none, out, size, ext, next, val, by simp [io]⟩
  · simp [restrict, restrictTarget, typedTarget, here, sel]

/-- The selected transfer obtains coverage only at executed dispatches.
The existing table still takes ProgramFacts, including its privacy field. -/
theorem transferable_of_selected_table
    (served : Served prims host covers) (quiet : NoPanicCore covers)
    {entries : Array Name} {calls : CallGuard}
    [FirTalos.ClosureShapes.Serves mod.program (.lists calls)]
    (bin : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (visible : PublicImported mod (binaryModel.imports bin.artifact))
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (prog : ProgramFacts mod entry) (request : entry ∈ entries)
    (admissible : Spec.ExternalOracle.Admissible mod src) (agrees : Interprets mod prims src)
    {input : SourceInput} {initial : TargetInit}
    (legal : LegalInput mod entry (instanceSlots h.artifact) src
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input initial)
    (selected : Selected (covers mod) mod (Spec.stickyRcPolicy .bits32) src entry input)
    {b : RawTargetBehavior} (runs : instanceRunsIn (.lists calls) hostedServices
      (typedTarget mod (ClosureTables.ofModule h.artifact.symbolic)
        (restrictTarget (covers mod) (host mod))) h.artifact h.exportSymbol initial b)
    {u : SourceBehavior} (behavior : SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input u) :
    Transferable input.rt.world b u :=
  transferable_selected bin visible h prog.accepted request admissible legal start selected
    (served.selected quiet prog agrees _) runs behavior

end FirTalos.Linking.Joint
