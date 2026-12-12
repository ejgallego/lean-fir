import FirBlueprint.Targets.UnboxEntry

/-! Exact named invocation and physical return for the generated unbox exports. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry

variable {kind : BoxedScalarKind} {runtime : RuntimeState} {object value : Value}
  {st : Wasm.Store Host} {w : RefinementWitness} {physical : Wasm.Value}

def env (object : Value) := bind [] input object

theorem spine {ctx} (selected : Selected (single input kind) ctx (binder kind))
    (read : unbox runtime kind.semanticType object = .ok value) (impl : ExternalImpl) :
    Spine (single input kind) ctx impl runtime (env object) (body kind) runtime value 0 := by
  have source : SourceLetResult ctx runtime (env object) (binder kind) runtime value := by
    simp [SourceLetResult, evalLetValue, binder, lookupValue, env, read, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  exact .letValue selected source (.ret (lookup_bind_self ..))

theorem named (read : unbox runtime kind.semanticType object = .ok value)
    (impl : ExternalImpl) :
    runProgram 4 impl (program kind) name #[object] runtime =
      .done (ReturnedObservation runtime value) := by
  have head : executeStep impl (initialState (program kind) name #[object] runtime) =
      .next { program := program kind, runtime, control := .code (body kind), env := env object } := rfl
  rw [runProgram, run, head]
  simp [run, executeStep, coreStep, evalLetValue, lookupValue, env, body, binder, read,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

theorem precise {k : AbiKind} {scalar : BoxedScalar}
    (repr : PhysicalValueRel w k physical scalar.semanticValue) :
    k = scalar.kind.abiKind ∧ physical = physicalOfLane scalar.lane := by
  cases scalar <;> cases repr <;> rename_i rel <;> cases rel
  all_goals try exact ⟨rfl, rfl⟩
  all_goals
    rename_i encoded
    simp [physicalOfLane, BoxedScalar.lane, BoxedScalar.kind, BoxedScalarKind.abiKind,
      Word32.ofUInt8, Word32.ofUInt16, Word32.ofUInt32, encoded]

theorem exportOfRow {ctx sym fn target hosts}
    (row : ConcreteGeneratedInternalDeclaration (program kind) (declaration kind) ctx (body kind)
      sym fn target)
    (spec : ConcreteSupportedExport (program kind) ctx (body kind) sym fn target hosts name.toString)
    (same : spec.targetFunction = row.targetFunction)
    (shape : Selected (single input kind) ctx (binder kind))
    (related : ConcreteRuntimeRel st.host.runtime w runtime)
    (clear : st.host.failure? = none)
    (represented : PhysicalValueRel w .tobject physical object)
    (read : unbox runtime kind.semanticType object = .ok value)
    (compatible : SourceUnboxKindCompatible runtime kind object)
    (impl : ExternalImpl) (tail : List Wasm.Value) :
    ∃ scalar : BoxedScalar, value = scalar.semanticValue ∧ scalar.kind = kind ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString st (physical :: tail)
        (fun final results => RefinedReturnPost runtime value kind.abiKind tail final results ∧
          results = physicalOfLane scalar.lane :: tail) := by
  have bound : bindParams (declaration kind).params #[object] = .ok (env object) := rfl
  obtain ⟨frame, size⟩ := generatedEntryFrame row (sources kind).2.1 bound
    (.cons represented .nil)
  have alignment : ConcreteLocalFrameAligned fn runtime (env object) st
      (row.targetFunction.toLocals [physical]) w := by
    obtain ⟨params, locals, _⟩ := function_preserves_signature row.functionAdapted
    simp [Wasm.Function.numParams, params] at size
    simp [ConcreteLocalFrameAligned, Wasm.Function.toLocals, locals, size]
  have entry : StateRelated fn runtime (env object) st (spec.targetFunction.toLocals [physical]) w :=
    ⟨related, clear, same.symm ▸ frame.related⟩
  have inv : Frame (fun _ _ _ => True) (single input kind) fn 0 runtime (env object) st
      (spec.targetFunction.toLocals [physical]) w := by
    rw [same]
    exact ⟨alignment, trivial, (single_iff (id := input) (env := env object) rfl read).mpr compatible⟩
  obtain ⟨scalar, svar, sk⟩ := (unboxCompatible_iff read).mp compatible
  obtain ⟨_, k, i, exported, fuel, returns⟩ := spineExport (parameters := [physical])
    spec (spine shape read impl) entry inv (by rw [same]; exact size.symm) tail
  refine ⟨scalar, svar, sk, i, exported, fuel, ?_⟩
  intro n enough
  obtain ⟨out, after, executed, w', bits, rt, ok, repr, result⟩ := returns n enough
  subst value
  obtain ⟨rfl, rfl⟩ := precise repr
  subst kind
  exact ⟨_, _, executed, ⟨_, _, rt, ok, repr, result⟩, result⟩


theorem named_iff {impl : ExternalImpl} {obs : Observation} {fuel : Nat}
    (returned : obs.outcome = .returned value) :
    runProgram fuel impl (program kind) name #[object] runtime = .done obs ↔
      4 ≤ fuel ∧ unbox runtime kind.semanticType object = .ok value ∧
        obs = ReturnedObservation runtime value := by
  constructor
  · intro done
    have first : executeStep impl (initialState (program kind) name #[object] runtime) =
        .next { program := program kind, runtime, control := .code (body kind), env := env object } := rfl
    have enough := SourceFuel.done_mono done (more := 4 + fuel) (by omega)
    rw [Nat.add_comm, run, first] at enough
    cases read : unbox runtime kind.semanticType object with
    | error err =>
      simp [run, executeStep, coreStep, evalLetValue, lookupValue, env, body, binder, read, fail,
        Bind.bind, Except.bind] at enough
      subst obs
      contradiction
    | ok actual =>
      have complete := SourceFuel.done_mono (named read impl) (more := 4 + fuel) (by omega)
      have eq := RunResult.done.inj
        ((SourceFuel.done_mono done (more := 4 + fuel) (by omega)).symm.trans complete)
      subst obs
      have actualEq : actual = value := Outcome.returned.inj returned
      subst actual
      refine ⟨?_, rfl, rfl⟩
      by_contra insufficient
      have short := SourceFuel.done_mono done (more := 3) (by omega)
      rw [run, first] at short
      simp [run, executeStep, coreStep, evalLetValue, lookupValue, env, body, binder, read,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at short
  · rintro ⟨enough, read, rfl⟩
    exact SourceFuel.done_mono (named read impl) enough

private theorem kindOfPhysical (repr : PhysicalValueRel w kind.abiKind physical value) :
    ∃ scalar : BoxedScalar, value = scalar.semanticValue ∧ scalar.kind = kind := by
  cases kind <;> cases repr <;> rename_i rel <;> cases rel
  all_goals first
    | exact ⟨.uint8 _, rfl, rfl⟩
    | exact ⟨.uint16 _, rfl, rfl⟩
    | exact ⟨.uint32 _, rfl, rfl⟩
    | exact ⟨.uint64 _, rfl, rfl⟩
    | exact ⟨.usize _, rfl, rfl⟩
    | exact ⟨.float32 _, rfl, rfl⟩
    | exact ⟨.float _, rfl, rfl⟩


/-- Compile once per scalar kind. On any represented input where the named
source returns, the actual operand guard is necessary and sufficient for
refined termination. The result has the exact physical bits at every
sufficient fuel bound and the caller's stack tail is unchanged. -/
theorem compiled (kind : BoxedScalarKind) :
    ∃ sym target hosts,
      lowerSupported (program kind) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ {runtime object impl fuel obs value} {st : Wasm.Store Host} {w physical},
        runProgram fuel impl (program kind) name #[object] runtime = .done obs →
        obs.outcome = .returned value →
        ConcreteRuntimeRel st.host.runtime w runtime → st.host.failure? = none →
        PhysicalValueRel w .tobject physical object →
        ∀ tail : List Wasm.Value,
          obs = ReturnedObservation runtime value ∧
          (SourceUnboxKindCompatible runtime kind object ↔
            ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString st
              (physical :: tail) (RefinedReturnPost runtime value kind.abiKind tail)) ∧
          (SourceUnboxKindCompatible runtime kind object →
            ∃ scalar : BoxedScalar, value = scalar.semanticValue ∧ scalar.kind = kind ∧
              ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString st
                (physical :: tail) (fun final results =>
                  RefinedReturnPost runtime value kind.abiKind tail final results ∧
                  results = physicalOfLane scalar.lane :: tail)) := by
  obtain ⟨supported, sym, target, hosts, lower, valid, adapt, resolve⟩ := compiler kind
  obtain ⟨ctx, fn, row, spec, same, selected⟩ := rowExists supported lower adapt resolve
  refine ⟨_, _, _, lower, valid, adapt, resolve, ?_⟩
  intro runtime object impl fuel obs value st w physical done returned rt clear repr tail
  obtain ⟨_, read, eq⟩ := (named_iff returned).mp done
  have full := fun ok => exportOfRow row spec same selected rt clear repr read ok impl tail
  refine ⟨eq, ⟨?_, ?_⟩, full⟩
  · intro ok
    obtain ⟨_, _, _, i, nameEq, bound, runs⟩ := full ok
    refine ⟨i, nameEq, bound, ?_⟩
    intro fuel enough
    obtain ⟨_, _, ran, post, _⟩ := runs fuel enough
    exact ⟨_, _, ran, post⟩
  · rintro ⟨_, _, bound, runs⟩
    obtain ⟨_, _, _, _, _, _, _, result, _⟩ := runs bound (Nat.le_refl _)
    exact (unboxCompatible_iff read).mpr (kindOfPhysical result)

end FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry
