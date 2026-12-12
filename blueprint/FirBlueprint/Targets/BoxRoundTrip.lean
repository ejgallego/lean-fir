import FirBlueprint.Targets.BoxBoundary

/-! Generated box and unbox exports composed at the intermediate store,
for every scalar bit pattern and caller stack suffix. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.AddressSpace.Writer

open UnifiedFragment.UnboxFrame.Entry (boxed prepare bytes bytes_eq)

theorem cost (x : BoxedScalar) :
    total (prices (env x)) (body x.kind) = bytes x :=
  prices_exact (id := input) (x := x) (env := env x) rfl

theorem named (rt : RuntimeState) (x : BoxedScalar) (impl : ExternalImpl) :
    runProgram 4 impl (program x.kind) name #[x.semanticValue] rt =
      .done (ReturnedObservation (boxed rt x).1 (boxed rt x).2) := by
  have head : executeStep impl (initialState (program x.kind) name #[x.semanticValue] rt) =
      .next { program := program x.kind, runtime := rt, control := .code (body x.kind), env := env x } := rfl
  rw [runProgram, run, head]
  simp [run, executeStep, coreStep, evalLetValue, lookupValue, body, binder, env, (prepare rt x).1,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

theorem atKind (rt : RuntimeState) (x : BoxedScalar) :
    SemanticValueAtAbi (result x.kind) (boxed rt x).2 := by
  cases x <;> unfold boxed <;> split
  all_goals first
    | exact .tobject _
    | exact .tagged
    | exact .object
    | rename_i bad; cases bad.1
    | rename_i value bad
      exfalso
      apply bad
      exact ⟨rfl, by change value.toUInt64.toNat ≤ maxTaggedPayload
                     have small : value.toNat < 256 := value.toBitVec.isLt
                     simp [maxTaggedPayload]; omega⟩

theorem writerOutcome {kind ctx sym fn target hosts w rt} {st : Wasm.Store Host}
    (row : ConcreteGeneratedInternalDeclaration (program kind) (declaration kind)
      ctx (body kind) sym fn target)
    (spec : ConcreteSupportedExport (program kind) ctx (body kind) sym fn target hosts name.toString)
    (same : spec.targetFunction = row.targetFunction)
    (x : BoxedScalar) (sk : x.kind = kind)
    (related : ConcreteRuntimeRel st.host.runtime w rt)
    (clear : st.host.failure? = none)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0) (tail : List Wasm.Value) :
    OutcomeAt hosts target name.toString st [physicalOfLane x.lane] tail
      (boxed rt x).1 (boxed rt x).2 (result x.kind) (bytes x) := by
  subst kind
  have mem := Array.mem_of_find?_eq_some spec.sourceDeclarationFound
  simp [program] at mem
  have selectedKind := spec.sourceResultSelected
  rw [mem] at selectedKind
  have selectedResult : spec.sourceResultKind = result x.kind := Option.some.inj
    (selectedKind.symm.trans (by cases h : x.kind <;> cbv))
  have params : bindParams (declaration x.kind).params #[x.semanticValue] = .ok (env x) := rfl
  have args : ConstructorArgumentsRelated w [x.kind.abiKind] [physicalOfLane x.lane] [x.semanticValue] :=
    .cons (physicalOfLane_related (x.valueRel _)) .nil
  obtain ⟨frame, size⟩ := UnifiedFragment.generatedEntryFrame row (sources x.kind).2.1 params args
  have aligned : ConcreteLocalFrameAligned fn rt (env x) st
      (spec.targetFunction.toLocals [physicalOfLane x.lane]) w := by
    obtain ⟨params, locals, _⟩ := function_preserves_signature row.functionAdapted
    simp [Wasm.Function.numParams, params] at size
    simp [same, ConcreteLocalFrameAligned, Wasm.Function.toLocals, locals, size]
  have step : SourceLetResult ctx rt (env x) (binder x.kind) (boxed rt x).1 (boxed rt x).2 := by
    simp [SourceLetResult, evalLetValue, lookupValue, binder, env, (prepare rt x).1,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have derived : Spine ctx rejectExternals (prices (env x)) rt (env x) (body x.kind)
      (boxed rt x).1 (boxed rt x).2 (total (prices (env x)) (body x.kind)) := by
    simp only [body, total]
    exact .letValue (selected spec.toConcreteSupportedFunction mem) step (.ret (lookup_bind_self ..))
  rw [← selectedResult, ← cost]
  exact exactOutcome (params := [physicalOfLane x.lane]) spec derived
    (by rw [selectedResult]; exact atKind rt x)
    (by rw [same]; exact size.symm) ⟨related, clear, same.symm ▸ frame.related⟩ aligned
    valid tail

theorem runWriter {kind ctx sym fn target hosts w rt} {st : Wasm.Store Host}
    (row : ConcreteGeneratedInternalDeclaration (program kind) (declaration kind)
      ctx (body kind) sym fn target)
    (spec : ConcreteSupportedExport (program kind) ctx (body kind) sym fn target hosts name.toString)
    (same : spec.targetFunction = row.targetFunction)
    (x : BoxedScalar) (sk : x.kind = kind)
    (related : ConcreteRuntimeRel st.host.runtime w rt)
    (clear : st.host.failure? = none)
    (budget : st.host.runtime.heap.AddressSpaceBudget (bytes x)) (tail : List Wasm.Value) :
    ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString st
      (physicalOfLane x.lane :: tail)
      (RefinedReturnPost (boxed rt x).1 (boxed rt x).2 (result x.kind) tail) := by
  have outcomes := writerOutcome row spec same x sk related clear (budget.weaken (Nat.zero_le _)) tail
  obtain ⟨i, exported, threshold, successes⟩ := outcomes.1.mp budget
  refine ⟨i, exported, threshold, ?_⟩
  intro fuel enough
  obtain ⟨_, _, ran, post, _⟩ := successes fuel enough
  exact ⟨_, _, ran, post⟩

open UnifiedFragment.UnboxFrame

theorem pair (kind : BoxedScalarKind) :
    ∃ sym target hosts sym' target' hosts',
      lowerSupported (program kind) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      lowerSupported (Entry.program kind) = .ok sym' ∧ validateModule sym' = .ok () ∧
      FirTalos.adapt sym' = .ok target' ∧ resolveHosts sym' = .ok hosts' ∧
      ∀ (x : BoxedScalar), x.kind = kind →
      ∀ (rt : RuntimeState) (st : Wasm.Store Host) (w : RefinementWitness),
        ConcreteRuntimeRel st.host.runtime w rt → st.host.failure? = none →
        st.host.runtime.heap.AddressSpaceBudget (bytes x) →
        (∀ impl, runProgram 4 impl (program kind) name #[x.semanticValue] rt =
            .done (ReturnedObservation (boxed rt x).1 (boxed rt x).2) ∧
          runProgram 4 impl (Entry.program kind) Entry.name #[(boxed rt x).2] (boxed rt x).1 =
            .done (ReturnedObservation (boxed rt x).1 x.semanticValue)) ∧
        ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
          st (physicalOfLane x.lane :: tail) (fun middle args =>
            RefinedReturnPost (boxed rt x).1 (boxed rt x).2 (result kind) tail middle args ∧
            ConcreteExportTerminatesWith hosts'.env target'.wasmModule Entry.name.toString
              middle args (fun last results =>
                RefinedReturnPost (boxed rt x).1 x.semanticValue kind.abiKind tail last results ∧
                results = physicalOfLane x.lane :: tail)) := by
  obtain ⟨supported, sym, target, hosts, lower, valid, adapt, resolve⟩ := compiler kind
  obtain ⟨_, _, row, spec, same, _⟩ := rowExists supported lower adapt resolve
  obtain ⟨sym', target', hosts', lower', valid', adapt', resolve', reader⟩ := Entry.compiled kind
  refine ⟨_, _, _, _, _, _, lower, valid, adapt, resolve, lower', valid', adapt', resolve', ?_⟩
  rintro x rfl rt st w related clear budget
  have read := (prepare rt x).2
  refine ⟨fun impl => ⟨named rt x impl, Entry.named read impl⟩, ?_⟩
  intro tail
  obtain ⟨idx, exported, fuel, runs⟩ := runWriter row spec same x rfl related clear budget tail
  refine ⟨idx, exported, fuel, ?_⟩
  intro n enough
  obtain ⟨_, middle, ran, next, physical, after, ok, repr, rfl⟩ := runs n enough
  refine ⟨_, _, ran, ⟨_, _, after, ok, repr, rfl⟩, ?_⟩
  have obj := repr.toTObject (by cases h : x.kind <;> cbv)
  have compatible := (UnifiedFragment.unboxCompatible_iff read).mpr ⟨x, rfl, rfl⟩
  obtain ⟨_, _, full⟩ := reader (Entry.named read rejectExternals) rfl after ok obj tail
  obtain ⟨scalar, eq, _, readBack⟩ := full compatible
  have uniq : ∀ a b : BoxedScalar, a.semanticValue = b.semanticValue → a = b := by
    intro a b
    cases a <;> cases b <;> simp [BoxedScalar.semanticValue]
  cases uniq x scalar eq
  exact readBack

end FirBlueprint.Targets.AddressSpace.Writer
