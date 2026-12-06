import FirBlueprint.Targets.UnifiedFragmentExecution

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment

open private FirBlueprint.Targets.CoreFragment.chooseAlt_ctor from FirBlueprint.Targets.CoreFragmentUniversalLayout
open private FirBlueprint.Targets.CoreFragment.clearFailure_eq from FirBlueprint.Targets.CoreFragmentUniversal
open private FirBlueprint.Targets.ScalarFragment.scalarObjectOperand from FirBlueprint.Targets.ScalarFragmentUniversalPreservation

private def popLabel : Wasm.Continuation Host → Wasm.Continuation Host
  | .Break (n+1) st ls => .Break n st ls
  | c => c

private def casePost (wasm : Wasm.Module) (hosts : FirTalos.Concrete.ResolvedHosts) (rest : Wasm.Program)
    (locals : Wasm.Locals) (out : Wasm.Continuation Host) : Wasm.Assertion Host :=
  fun c => match c with
    | .Fallthrough s l | .Break 0 s l => Wasm.wp wasm rest (· = popLabel out) s {l with values := locals.values} hosts.env
    | .Break (n+1) s l => Wasm.Continuation.Break n s l = popLabel out
    | c => c = popLabel out

private theorem popControl {fn labels result final w reserve outcome control}
    (h : ControlRefines fn (none :: labels) result final w reserve outcome control)
    (wasm hosts rest ls) :
    ControlRefines fn labels result final w reserve outcome (popLabel control) ∧ casePost wasm hosts rest ls control control := by
  cases h with
  | returned state repr => exact ⟨.returned state repr, rfl⟩
  | @transfer label env index st locals depth state frame =>
    cases hl : FirTalos.findLabel? labels label with
    | none => simp [FirTalos.findLabel?, hl] at depth
    | some n =>
      have eq : index = n+1 := by simpa [FirTalos.findLabel?, hl] using depth.symm
      subst index
      exact ⟨.transfer hl state frame, rfl⟩

private theorem runIf {wasm hosts fn labels result branch st ls witness final outcome reserve body suffix}
    (run : BodyRun wasm hosts fn (none :: labels) result branch st ls witness final outcome reserve)
    (test : ∀ control, Wasm.wp wasm branch (casePost wasm hosts suffix ls control) st ls hosts.env →
      Wasm.wp wasm (body ++ suffix) (· = popLabel control) st ls hosts.env) :
    BodyRun wasm hosts fn labels result (body ++ suffix) st ls witness final outcome reserve := by
  obtain ⟨w, c, growth, h, ran⟩ := run
  obtain ⟨out, exits⟩ := popControl h wasm hosts suffix ls
  exact ⟨w, _, growth, out, test c (Wasm.wp.conseq (by rintro _ rfl; exact exits) ran)⟩

/-- Selection in an adapted case chain, including nested branches transferring out to a join. -/
theorem BodyRun.caseOf {program ctx scope joins result cases env source store locals witness bytes final outcome
    arm labels body fn symbolic target hosts reserve}
    (prepared : PreparedBody program ctx scope joins result (.cases cases))
    (layout : LocalLayoutAligned ctx fn)
    (calls : ConcreteRuntimeCallsAligned symbolic target hosts) (satisfied : hosts.env.Satisfies target.wasmModule hosts.spec)
    (adapted : CodeAdapted ctx symbolic fn labels (.cases cases) body)
    (state : ExecutionState unifiedProvider source store witness bytes) (frame : LocalFrame fn witness env locals)
    (selected : SourceCaseResult source env cases arm) (suffix : Wasm.Program)
    (onArm : ∀ {alt : LCNF.Alt .impure} {labs code}, alt ∈ cases.alts.toList → alt.getCode = arm →
      CodeAdapted ctx symbolic fn labs arm code → ∀ endCode,
      BodyRun target.wasmModule hosts fn labs result (code ++ endCode) store locals witness final outcome reserve) :
    BodyRun target.wasmModule hosts fn labels result (body ++ suffix) store locals witness final outcome reserve := by
  obtain ⟨discr, tag, looked, tagged, selected⟩ := selected
  have found : lookup env cases.discr = some discr := by unfold lookupValue at looked; split at looked <;> simp_all
  obtain ⟨_, _, _, _, valid⟩ := prepared.validated
  obtain ⟨k, mode, kindAt, modeAt, _, _, normal, table⟩ := valid.cases_eq
  have get := prepared.aligned kindAt
  have lookup : findLocalKind? ctx.localKinds cases.discr = some k := by
    unfold getLocal at get
    split at get <;> simp_all
  have modeEq : caseDiscriminatorMode ctx cases.discr = mode := by
    cases k <;> simp_all [caseDiscriminatorMode, supportedCaseDiscriminatorMode?]
  obtain ⟨s, indexed, lane⟩ := layout get
  obtain ⟨v, loaded, repr⟩ := frame.read found indexed lane
  obtain ⟨fallback, fall, chain⟩ := CodeAdapted.cases_eq adapted
  have go (alts : List (LCNF.Alt .impure)) (members : alts ⊆ cases.alts.toList) (norm : caseAltsNormalized alts = true)
      (chosen : chooseAlt tag alts = some arm) {labs targetCode}
      (fall : compileCaseFallback ctx alts = .ok fallback)
      (chain : CaseChainAdapted ctx symbolic fn labs cases.discr alts fallback targetCode) (endCode : Wasm.Program) :
      BodyRun target.wasmModule hosts fn labs result (targetCode ++ endCode) store locals witness final outcome reserve := by
    induction alts generalizing labs targetCode endCode with
    | nil => cases chosen
    | cons alt alts ih =>
      have member := members (List.mem_cons_self (a := alt) (l := alts))
      cases alt with
      | alt _ _ _ h => nomatch h
      | default defArm =>
        have eq : alts = [] := by simpa [caseAltsNormalized] using norm
        subst alts
        have eq : defArm = arm := Option.some.inj chosen
        subst arm
        apply onArm member rfl _ endCode
        exact ⟨fallback, by simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt, LCNF.Alt.getCode] using fall,
          CaseChainAdapted.nil_eq (CaseChainAdapted.default_eq chain)⟩
      | ctorAlt info yesCode =>
        have accepted := supportedAltWithJoins_of_mem table member
        have fits : caseConstructorTagFits mode info = true := (by
          simpa only [supportedAltWithJoins, Bool.and_eq_true] using accepted : _ ∧ _).1
        have restFall : compileCaseFallback ctx alts = .ok fallback := by
          simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using fall
        have branch {yes no} (yesCompiled : CodeAdapted ctx symbolic fn (none :: labs) yesCode yes)
            (noCompiled : CaseChainAdapted ctx symbolic fn (none :: labs) cases.discr alts fallback no) :
            BodyRun target.wasmModule hosts fn (none :: labs) result (if tag = info.cidx then yes else no)
              store locals witness final outcome reserve := by
          rw [FirBlueprint.Targets.CoreFragment.chooseAlt_ctor] at chosen
          by_cases hit : tag = info.cidx
          · simp only [hit, ↓reduceIte] at chosen ⊢
            obtain rfl := Option.some.inj chosen
            simpa using onArm member rfl yesCompiled []
          · simp only [hit, ↓reduceIte] at chosen ⊢
            simpa using ih (fun _ m => members (List.mem_cons_of_mem _ m)) norm chosen restFall noCompiled []
        cases mode with
        | objectTag =>
          obtain ⟨yes, no, slot, idx, yc, nc, eq, called, rfl⟩ := CaseChainAdapted.objectConstructor_eq modeEq fits chain
          obtain rfl := Option.some.inj (indexed.symm.trans eq)
          have object : k.refines .tobject = true := by cases k <;> first | rfl | contradiction
          obtain ⟨word, rfl, obj⟩ := FirBlueprint.Targets.ScalarFragment.scalarObjectOperand (repr.toTObject object)
          obtain ⟨imp, imported, hi, contract, params, count⟩ := calls called
          apply runIf (branch yc nc)
          intro c h
          apply FirTalos.Concrete.wp_getTag_case_test loaded imported satisfied hi contract params count state.related obj tagged
            (of_decide_eq_true fits)
          rwa [FirBlueprint.Targets.CoreFragment.clearFailure_eq state.clear]
        | scalarUInt8 =>
          obtain ⟨yes, no, slot, yc, nc, eq, rfl⟩ := CaseChainAdapted.scalarUInt8Constructor_eq modeEq fits chain
          obtain rfl := Option.some.inj (indexed.symm.trans eq)
          have kind : k = .uint8 := by cases k <;> first | rfl | contradiction
          subst k
          obtain ⟨scalar, sk, rfl, rfl⟩ := repr.boxedScalar_of_kind (kind := .uint8)
          cases scalar <;> cases sk
          rename_i b
          obtain rfl : tag = b.toNat := by simpa [getTag, BoxedScalar.semanticValue, ScalarValue.toUInt64, ScalarValue.rawBits] using tagged.symm
          apply runIf (branch yc nc)
          intro c h
          apply FirTalos.Concrete.wp_scalarUInt8_case_test b.toNat info.cidx
            (by simpa [physicalOfLane, BoxedScalar.lane, Word32.ofUInt8] using loaded)
            b.toNat_lt_size (of_decide_eq_true fits)
          rw [show {locals with values := locals.values} = locals by cases locals; rfl]
          apply Wasm.wp.conseq _ h
          intro ctl hh
          cases ctl with
          | Break level st ls => cases level <;> exact hh
          | _ => exact hh
  exact go _ (fun _ h => h) normal selected fall chain suffix

end FirBlueprint.Targets.UnifiedFragment
