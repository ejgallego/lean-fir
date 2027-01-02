module

public import FirTalos.Binary.ReachPanicObserved
public import FirTalos.Binary.PanicCoreService

/-! A related argument vector and a successful source call supply the
reporter's inputs, including the bytes of its public message. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Primitives Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Linking.SourceFailure

/-- Recover the host input and the public source event from the same
source execution. The caller does not have to supply a payload read or a
separate proof that the retain and release succeed. -/
theorem input_of_external
    {mod : Spec.Module} {q : Spec.Request .bits32} {decl : Spec.Decl}
    {src : Spec.ExternalOracle .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    {tables : ClosureTables} {guard : FirTalos.Concrete.CallGuard}
    {a : ConcreteRuntimeState} {am : AddrMap} {op : ExternalOperation}
    {args : List ConcreteValue}
    (found : mod.program.findDecl? q.name = some decl) (external : decl.value = .extern q.attr)
    (panic : Spec.isPanicCore q.name q.attr = true) (result : q.result = .tobject)
    (run : Spec.external src q rt = .ok (rt', v))
    (name : op.name = q.name) (isPanic : op.isPanicCore = true)
    (heap : MemRel (Hosting.lists guard) tables rt.heap a.heap am)
    (related : TraceRel (SpecValueRel am) args.toArray q.args) :
    let req := concreteExternalRequest op .tobject (args.map ConcreteValue.toLaneValue).toArray
    ∃ (p : Input mod tables guard req a) (e : Spec.Event .bits32),
      args = [.word32 Word32.zero, p.defaultArg, .word32 p.ptr] ∧
      p.am = am ∧ p.value = v ∧ p.nextHeap = rt'.heap ∧
      Spec.publicTrace mod rt'.trace = (Spec.publicTrace mod rt.trace).push e ∧
      e.name = q.name ∧ observed mod e = .report p.message := by
  obtain ⟨step⟩ := panicCore_external_report panic run
  obtain ⟨e, event, named, obs⟩ := step.observed_append found external panic
  have checked := step.checked
  rw [result] at checked
  have raw : step.raw = v := by
    simp only [Spec.checkedValue, show (ImpureType.tobject == .erased) = false from rfl,
      show (ImpureType.tobject == .void) = false from rfl, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte] at checked
    obtain ⟨_, _, checked⟩ := Spec.bind_ok checked
    exact Except.ok.inj checked
  rw [step.args] at related
  have size : args.length = 3 := by simpa using related.1
  match args, size with
  | [x, y, z], _ =>
    have zero := related.2 0 (by simp) (by simp)
    have defRel := related.2 1 (by simp) (by simp)
    have msgRel := related.2 2 (by simp) (by simp)
    change SpecValueRel am x .erased at zero
    change SpecValueRel am y step.raw at defRel
    change SpecValueRel am z (.object (.heap step.loc)) at msgRel
    cases zero
    obtain ⟨ptr, rfl⟩ : ∃ w, z = .word32 w := by cases msgRel; exact ⟨_, rfl⟩
    have read := heap.heap.read_string msgRel step.live step.string
    refine ⟨⟨decl, q.attr, am, rt.heap, step.retained, rt'.heap, step.raw, .object (.heap step.loc),
      y, ptr, step.message, ?_, external, ?_, isPanic, rfl, read, heap, defRel, msgRel,
      step.retain, step.release⟩, e, rfl, rfl, raw, rfl, event, named, obs⟩
    · simpa only [concreteExternalRequest, name] using found
    · simpa only [concreteExternalRequest, name] using panic

end FirTalos.Binary.PanicCoreService
