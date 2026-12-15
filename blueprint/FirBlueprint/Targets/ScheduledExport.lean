import FirBlueprint.Targets.ScheduledPrepare
import FirBlueprint.Targets.ScheduledInputs
import FirBlueprint.Targets.ScheduledStored
import FirBlueprint.Targets.ScheduledReadback
import FirBlueprint.Targets.ScheduledRun
import FirBlueprint.Targets.PairScheduleReturns
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open ObjectBoundary.Shape NamedEntry

/-- The selected word, both inputs and the closure's fate can be checked in
the same final heap. If the closure survives, its stored field still decodes
to the capture, regardless of which argument the projection returned. -/
theorem projection_prepared_returns (first : Bool) (steps : List (Bool × Nat))
    {owners : Nat} (balance : rcBalance 1 steps = some owners) :
    ∃ compiled, checkUnifiedCompilation (program first steps) = .ok compiled ∧
      compiled.symbolic.imports.size = 8 + steps.eraseDups.length ∧
    ∃ ctx fn, ∃ spec : ConcreteSupportedExport (program first steps) ctx (body steps)
        compiled.symbolic fn compiled.target compiled.hosts "main",
      spec.sourceDeclaration = entry steps ∧ spec.sourceResultKind = .tobject ∧
      ∀ (provider : ConcreteExternalImpl) (share : Bool) (a b : UInt64),
      let q : Invocation := ⟨first, steps, a, b, owners, balance⟩
      let start := initialStore compiled.symbolic compiled.target.wasmModule provider
      ∃ (heap : MemoryState) (x y : Word32) (w : RefinementWitness),
        let ready := replaceHeap start heap
        let lhs := physicalOfLane (.word32 x)
        let rhs := physicalOfLane (.word32 y)
        prepareTags start.host.runtime.heap share a b = .ok (heap, x, y) ∧
        heap.heapCursor = heapBase + inputBytes share a b ∧
        (x = y ↔ a = b ∧ (share = true ∨ a.toNat ≤ maxImmediatePayload)) ∧
        (share = false →
          embedInputs? q.source (entry steps) q.args start.host.runtime.heap =
            some (heap, [rhs, lhs])) ∧
        (∀ impl, LCNFEntryCondition spec impl [] 40 {} q.parameters ready w [rhs, lhs] ↔
          provider.IntegerResultRefines impl ∧
          ConcreteExternalImpl.NaturalResultRefines provider impl ∧
          ConcreteExternalImpl.ScalarResultRefines provider impl) ∧
        (8 + steps.eraseDups.length ≤ UInt32.size →
          (∀ externals fuel obs, runProgram fuel externals q.source `main q.args = .done obs ↔
            steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation q.consumed q.answer) ∧
          (∀ externals fuel, (∃ state, runProgram fuel externals q.source `main q.args =
            .outOfFuel state) ↔ fuel < steps.length + 8) ∧
          ∃ (final : Wasm.Store Host) (out addr : Word32) (w' : RefinementWitness),
            let after := final.host.runtime.heap
            let result := Wasm.Value.i32 (UInt32.ofNat out.value)
            ExecutionState provider q.consumed final w' 0 ∧
            readTag after x = .ok a ∧ readTag after y = .ok b ∧
            readTag after out = .ok (if first then a else b) ∧
            (a ≠ b → out ≠ (if first then y else x)) ∧
            w'.locations.lookup? 0 = some addr ∧
            ((owners = 1 ∧ DeadCellRel after addr ∧
                after.readLiveHeader addr = .error (.deadObject addr)) ∨
              (1 < owners ∧ ∃ hdr field,
                after.readLiveHeader addr = .ok hdr ∧ hdr.kind = .closure ∧
                hdr.refCount.toNat = owners - 1 ∧
                projectClosureCapture after w'.closureDispatch w'.closureDescriptors
                  addr `project 2 1 0 .tobject = .ok (.word32 field) ∧
                readTag after field = .ok a)) ∧
            ∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
              "main" ready (rhs :: lhs :: tail)
              (fun st stack => ExactReturnPost final result tail st stack ∧
                RefinedReturnPost q.consumed q.answer .tobject tail st stack)) := by
  let template : Invocation := ⟨first, steps, 0, 0, owners, balance⟩
  obtain ⟨compiled, checked, same, _⟩ :=
    template.schedule_accepted template.physical_schedule_valid
  have count : compiled.symbolic.imports.size = 8 + steps.eraseDups.length := by
    rw [same, template.imports_size_eq]
  obtain ⟨ctx, fn, spec, decl, kind, _, _, index, _⟩ := template.scheduled_entry checked
  refine ⟨compiled, checked, count, ctx, fn, spec, decl, kind, ?_⟩
  intro provider share a b
  let q : Invocation := ⟨first, steps, a, b, owners, balance⟩
  obtain ⟨heap, x, y, w, prep, cursor, sharing, ready, abi, dispatch, descriptors, left, right, cache⟩ :=
    q.scheduled_prepare checked provider share
  refine ⟨heap, x, y, w, prep, cursor, sharing, ?_, ?_, ?_⟩
  · intro eq
    subst share
    rw [q.embedInputs?_entry, prep]
    rfl
  · intro impl
    refine (q.scheduled_entry_iff spec decl index).trans ?_
    constructor
    · rintro ⟨_, _, _, _, _, _, _, _, laws⟩
      exact laws
    · intro laws
      exact ⟨left, right, ready.related, ready.clear, ready.tables, ready.budget, cache, abi, laws⟩
  intro width
  obtain ⟨final, w', out, post, ext, repr, returned, cutoff, exported⟩ :=
    q.scheduled_run checked (by rw [count]; exact width) ready abi dispatch descriptors left right
  obtain ⟨u, v, word, ux, vy, rfl, readX, readY, read, different⟩ :=
    q.scheduled_readTag_readback left right ext post.related.heap repr
  have convert (j k : Word32) (h : physicalOfLane (.word32 j) =
      .i32 (UInt32.ofNat k.value)) : j = k := by
    simpa only [Word32.ofUInt32_ofNat_value] using
      congrArg Word32.ofUInt32 (Wasm.Value.i32.inj h)
  obtain rfl := convert x u ux
  obtain rfl := convert y v vy
  obtain ⟨addr, mapped, cases⟩ := q.consumed_header_cases post.related.heap
  refine ⟨returned, cutoff, final, word, addr, w', post, readX, readY, read,
    fun ne => (different ne).1, mapped, ?_, ?_⟩
  · rcases cases with ⟨one, dead, err, _⟩ | ⟨more, hdr, _, ok, tag, _, _, refs, _⟩
    · exact .inl ⟨one, dead, err⟩
    · obtain ⟨other, field, loc, _, _, _, projected, _, _, stored⟩ :=
        q.consumed_stored_capture more post.related.heap
      obtain rfl := Option.some.inj (mapped.symm.trans loc)
      exact .inr ⟨more, hdr, field, ok, tag, refs, projected, stored⟩
  intro tail
  obtain ⟨idx, found, threshold, runs⟩ := exported tail
  refine ⟨idx, found, threshold, ?_⟩
  intro fuel enough
  obtain ⟨stack, st, ran, sameStore, sameStack⟩ := runs fuel enough
  subst st stack
  exact ⟨_, _, ran, ⟨rfl, rfl⟩, w', _, post.related, post.clear, repr, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
