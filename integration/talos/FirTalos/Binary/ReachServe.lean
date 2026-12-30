import FirTalos.Binary.ReachNames
import Fir.Compiler.Coverage
import FirTalos.Binary.JointTable

/-!
# External calls selected by the helper table

Both hosts decline the names that the table does not cover (`ScopedHost`, `Declines`). A run that stays in the scope
of the table never asks for one. `transferable_of_table` gives the comparison of outcomes for such a run.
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

/-- **A host that keeps the successful answers of `src` is `src` on every request that can occur**, once it declines the
names outside the scope. The primitives of the table refuse nothing, so only the declined names are left. -/
theorem Served.wrapped (served : Served prims host covers) (quiet : NoPanicCore covers)
    (prog : ProgramFacts mod entry) (from_ : ScopedHost (covers mod) mod prims src) {f : Spec.ExternalOracle .bits32}
    (keeps : ∀ {q h w v h' w'}, src q h w = .ok v h' w' none → f q h w = .ok v h' w' none)
    {tables : ClosureTables} {q : Spec.Request .bits32} {h : Spec.Heap .bits32} (w : Nat) (wf : q.wellFormed mod)
    (typed : q.typed h = true) (live : LiveArgs h q.args)
    {s : MemoryState} {am : AddrMap} (mem : MemRel true tables h s am) :
    restrict (covers mod) f q h w = src q h w := by
  by_cases sel : covers mod q.name
  · obtain ⟨_, v, h', _, same⟩ := served.source quiet prog from_ w sel wf typed live mem
    simp only [restrict, sel, ↓reduceIte, same, keeps same]
  · simp only [restrict, sel, ↓reduceIte, from_.declines q h w sel]

private theorem findDecl_of_mem (ok : Accepted mod entry) {d : Spec.Decl} (mem : d ∈ mod.program.decls) :
    mod.program.findDecl? d.name = some d := by
  have once : mod.program.decls.toList.Pairwise fun a b => a.name ≠ b.name :=
    Fir.Compiler.Coverage.accepted_program_names_unique ok
  cases found : mod.program.findDecl? d.name with
  | none => exact absurd (Array.find?_eq_none.mp found d mem) (by simp)
  | some e =>
    have name : e.name = d.name := by simpa [Program.findDecl?] using Array.find?_some found
    have there := Array.mem_of_find?_eq_some found
    by_contra other
    have ne : e ≠ d := fun eq => other (by rw [eq])
    have : Std.Symm fun a b : Spec.Decl => a.name ≠ b.name := ⟨fun _ _ h => h.symm⟩
    exact once.forall (Array.mem_toList_iff.mpr there) (Array.mem_toList_iff.mpr mem) ne name

/-- An accepted program with private primitives has no public external declaration. -/
theorem publicImported_of_private (prog : ProgramFacts mod entry) (imports : List Name) : PublicImported mod imports := by
  intro d mem attr ext quiet pub
  have found : mod.program.findDecl? d.name = some d := findDecl_of_mem prog.accepted mem
  exact absurd (prog.priv _ d found attr ext quiet) (by simp [pub])

/-- Every source outcome that belongs to a hosted run of the table can be compared with the binary. The run has to stay
in the scope of the table. -/
theorem transferable_of_table
    (served : Served prims host covers) (quiet : NoPanicCore covers) (shut : Declines (covers mod) (host mod))
    {entries : Array Name} {calls : CallGuard}
    [FirTalos.ClosureShapes.Serves mod.program (.lists calls)]
    (bin : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (prog : ProgramFacts mod entry) (request : entry ∈ entries) (from_ : ScopedHost (covers mod) mod prims src)
    (listed : Listed (covers mod) mod entry) {input : SourceInput} {initial : TargetInit}
    (legal : LegalInput mod entry (instanceSlots h.artifact) src
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) h input initial)
    {b : RawTargetBehavior} (runs : instanceRunsIn (.lists calls) hostedServices
      (typedTarget mod (ClosureTables.ofModule h.artifact.symbolic) (host mod)) h.artifact h.exportSymbol initial b)
    {u : SourceBehavior} (behavior : SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input u) :
    Transferable input.rt.world b u := by
  refine transferable_selected bin (publicImported_of_private prog _) h prog.accepted request from_.admissible legal start
    (listed.selected (accepted_start prog.accepted).2 src input) (fun reason => ?_) runs behavior
  intro q heap s am args w wf typed live mem vals
  rw [served.wrapped quiet prog from_ (fun ok => strict_ok.mpr ⟨ok, rfl⟩) w wf typed live mem]
  exact served.oracleRel quiet shut prog from_ q heap s am args w wf typed live mem vals

end FirTalos.Linking.Joint
