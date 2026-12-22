import FirBlueprint.Targets.ScalarRouting.Frames
import Fir.LeanIR.NamedProgress

/-!
# Missing byte cases

The source interpreter signals an uncovered case. The compiler emits
a chain of comparisons with an explicit unreachable instruction as
fallback. Following the *actual* failed tests identifies the point
where the target runner will trap.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos (AdaptedModule)
open FirTalos.Correctness FirTalos.Concrete

namespace Fir.Scalar

/-- With no selected arm, every comparison misses. The compiled fallback
starts with unreachable. A test has four steps and leaves a single label. -/
theorem omitted
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction target hosts)
    {labels : FirTalos.LabelContext}
    {sourceRuntime : RuntimeState} {sourceEnv : Env}
    {discr : FVarId} {alts : List (LCNF.Alt .impure)}
    {fallback : List Fir.Wasm.Instruction} {chainTarget targetSuffix : _root_.Wasm.Program}
    {targetStore : _root_.Wasm.Store Host} {targetLocals : _root_.Wasm.Locals}
    {witness : RefinementWitness} {sourceValue : Value} {actualTag : Nat}
    {frames : List StructuredWasmFrame}
    (supported : ScalarUInt8CaseAltsSupported alts)
    (modeEq : Fir.Wasm.caseDiscriminatorMode context discr = .scalarUInt8)
    (discrCompiled : Fir.Wasm.getLocal context discr = .ok (.localGet discr, .uint8))
    (missed : chooseAlt actualTag alts = none)
    (sourceLookup : lookup sourceEnv discr = some sourceValue)
    (tagged : getTag sourceRuntime sourceValue = .ok actualTag)
    (stateRelated : StateRelated sourceFunction sourceRuntime sourceEnv
      targetStore targetLocals witness)
    (fallbackCompiled : Fir.Wasm.compileCaseFallback context alts = .ok fallback)
    (chainAdapted : CaseChainAdapted context sourceModule sourceFunction labels
      discr alts fallback chainTarget) :
    FinitePath (StructuredWasmStep target.wasmModule hosts.env)
      (4 * alts.length)
      ⟨targetStore, .running targetLocals (chainTarget ++ targetSuffix), frames⟩
      ⟨targetStore,
        .running { targetLocals with values := targetLocals.values }
          (.unreachable :: if alts.isEmpty then targetSuffix else []),
        structuredWasmCaseLabels (targetLocals.values.drop 0)
            targetSuffix alts.length ++ frames⟩ := by
  induction supported generalizing labels chainTarget targetSuffix frames with
  | nil =>
      have fallbackEq : fallback = [.unreachable] := by
        simpa [Fir.Wasm.compileCaseFallback, Fir.Wasm.compileCaseFallbackWithM, Pure.pure, Except.pure] using
          fallbackCompiled.symm
      subst fallback
      have adaptedUnreach := CaseChainAdapted.nil_eq chainAdapted
      have chainEq : chainTarget = [.unreachable] := by
        simpa [FirTalos.instructions, FirTalos.instruction,
          Bind.bind, Except.bind, Pure.pure, Except.pure] using adaptedUnreach.symm
      subst chainTarget
      simpa [structuredWasmCaseLabels] using FinitePath.refl _
  | default code =>
      simp [chooseAlt, findCtorAlt, findDefaultAlt] at missed
  | @ctor info rest code fits restSupported ih =>
      have hitNe : actualTag ≠ info.cidx := by
        intro eq
        simp [chooseAlt, findCtorAlt, eq] at missed
      have revNe : info.cidx ≠ actualTag := fun eq => hitNe eq.symm
      have missedRest : chooseAlt actualTag rest = none := by
        simpa [chooseAlt, findCtorAlt, findDefaultAlt, hitNe, revNe] using missed
      have fallbackRest : Fir.Wasm.compileCaseFallback context rest = .ok fallback := by
        simpa [Fir.Wasm.compileCaseFallback, Fir.Wasm.compileCaseFallbackWithM,
          Fir.Wasm.isDefaultAlt] using fallbackCompiled
      obtain ⟨thenTarget, elseTarget, discrIndex, _, elseAdapted, discrFound, targetEq⟩ :=
        CaseChainAdapted.scalarUInt8Constructor_eq modeEq fits chainAdapted
      obtain ⟨alignedIndex, alignedFound, discrKind⟩ := spec.localsAligned discrCompiled
      rw [discrFound] at alignedFound
      cases Option.some.inj alignedFound
      obtain ⟨localFound, actualFits⟩ :=
        scalarUInt8Local_eq_of_related stateRelated sourceLookup discrFound discrKind tagged
      have expectedFits : info.cidx < UInt8.size := by
        simpa [Fir.Wasm.constructorTagFitsUInt8] using fits
      let caseLabel : StructuredWasmFrame :=
        .label 0 (targetLocals.values.drop 0) targetSuffix
      have headPath :=
        structuredWasmScalarUInt8CaseMissPrefixFinitePath
          (module := target.wasmModule) (hostEnv := hosts.env)
          (store := targetStore) (locals := targetLocals) (frames := frames)
          (rest := targetSuffix) (thenTarget := thenTarget) (elseTarget := elseTarget)
          (discrIndex := discrIndex) (actualTag := actualTag) (expectedTag := info.cidx)
          hitNe actualFits expectedFits localFound
      have tailPath :=
        ih missedRest fallbackRest elseAdapted (targetSuffix := []) (frames := caseLabel :: frames)
      rw [targetEq]
      simp only [List.append_nil] at tailPath
      simpa [caseLabel, List.length_cons, Nat.mul_add, Nat.add_comm,
        structuredWasmCaseLabels_empty_then_outer] using headPath.trans tailPath

/-- An actual miss in a linked source state reaches the compiled trap
instruction after four target steps per alternative. The target store
at that point agrees with the store at the start of the switch. -/
theorem LinkedAt.unreachable
    {p : Fir.LeanIR.ImpureProgram} {sym : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : ResolvedHosts} {impl : ExternalImpl}
    {root : AbiKind} {w : RefinementWitness} {rt : RuntimeState}
    {initial : _root_.Wasm.Store Host} {s : MachineState} {t : StructuredWasmState Host}
    (linked : Fir.Scalar.LinkedAt p sym target hosts impl root w rt initial s t)
    {cs : LCNF.Cases .impure} {b : UInt8}
    (ctrl : s.control = .code (.cases cs))
    (read : lookup s.env cs.discr = some (.scalar (.uint8 b)))
    (missed : chooseAlt b.toNat cs.alts.toList = none) :
    ∃ (locals : _root_.Wasm.Locals) (rem : _root_.Wasm.Program)
      (frames : List StructuredWasmFrame),
      FinitePath (StructuredWasmStep target.wasmModule hosts.env)
        (4 * cs.alts.size) t
        ⟨t.store, .running locals (.unreachable :: rem), frames⟩ := by
  cases linked.paired with
  | @code context _ sourceFunction spec labels _ sourceRuntime _ targetStore
      _ _ _ _ _ sourceEnv sourceCode targetLocals targetCode _ _ _ related _ =>
      have focus := related.core.core.focus
      have codeEq : sourceCode = .cases cs :=
        Control.code.inj (focus.sourceControlEq.symm.trans ctrl)
      subst sourceCode
      obtain ⟨_, _, _, _, validated, agrees, _⟩ := related.core.validation
      obtain ⟨discrKind, mode, discrFound, modeFound, _, _, normalizedCheck, altsValid⟩ :=
        validated.cases_eq
      have discrCompiled := agrees discrFound
      have readEnv : lookup sourceEnv cs.discr = some (.scalar (.uint8 b)) := by
        simpa [focus.sourceEnvEq] using read
      have sem := focus.stateRelated.semanticBindingAtAbi_of_getLocal
        spec.localsAligned discrCompiled readEnv
      cases sem -- forces `discrKind = .uint8`
      have modeEq : mode = .scalarUInt8 := by
        simpa [Fir.Wasm.supportedCaseDiscriminatorMode?] using modeFound.symm
      subst mode
      have ctxMode : Fir.Wasm.caseDiscriminatorMode context cs.discr = .scalarUInt8 := by
        unfold Fir.Wasm.getLocal at discrCompiled
        cases h : Fir.Wasm.findLocalKind? context.localKinds cs.discr <;>
          simp_all [Fir.Wasm.caseDiscriminatorMode]
      have altsSupported : ScalarUInt8CaseAltsSupported cs.alts.toList :=
        (ConcreteStructuredCaseAltsNormalized.of_caseAltsNormalized
          normalizedCheck).scalarSupported_of_validation altsValid
      obtain ⟨fallback, targetCore, targetSuffix, fallbackCompiled, chainAdapted, targetCodeEq⟩ :=
        CodeAdaptedWithSuffix.cases_eq focus.adapted
      have tagged : getTag sourceRuntime (.scalar (.uint8 b)) = .ok b.toNat := by
        simp [getTag, ScalarValue.toUInt64, ScalarValue.rawBits]
      have chainPath :=
        omitted spec altsSupported ctxMode discrCompiled
          missed readEnv tagged focus.stateRelated fallbackCompiled chainAdapted
          (targetSuffix := targetSuffix) (frames := t.frames)
      rcases t with ⟨st, ctl, fs⟩
      have hst : st = targetStore := focus.targetStoreEq
      have hctl : ctl = .running targetLocals targetCode := focus.targetControlEq
      subst st; subst ctl; subst targetCode
      exact ⟨{ targetLocals with values := targetLocals.values },
        if cs.alts.toList.isEmpty then targetSuffix else [],
        structuredWasmCaseLabels (targetLocals.values.drop 0) targetSuffix cs.alts.size ++ fs,
        by simpa using chainPath⟩
  | directReady r _ | saturatedReady r _ | lazyReady r _ | externalReady r _ =>
      have := r.core.ready.sourceControlEq; rw [ctrl] at this; cases this
  | externalBind r _ =>
      have := r.core.bindFocus.sourceControlEq; rw [ctrl] at this; cases this
  | returned r _ =>
      have := r.yielded.sourceControlEq; rw [ctrl] at this; cases this

end Fir.Scalar
