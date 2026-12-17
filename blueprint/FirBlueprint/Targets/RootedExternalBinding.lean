import FirBlueprint.Targets.RootedPaidExternal

/-! Returning-path external binding induction case over `Rooted.Focus`.

Given an ordinary nonempty external `let` (`decl.value = .fap name xs`) at a
compatible rooted `Focus` and a returning source execution, this module:
- reconstructs static site rows via `ExternalSite.currentRows`,
- extracts actual argument evaluation (`read`) and external response (`called`)
  via `ExternalSite.Rows.returning`,
- derives ABI-typed operands (`SemanticValuesAtAbi`) from `Focus` + `compileArgs`
  + directional refinement without assuming a target run,
- instantiates an independent `PaidExternalHandler` at the actual installed
  `physical.store.host.externals` and actual payable invocation reserve,
- feeds `Rooted.paidExternalAdvance_of_rows` to step to the continuation `Focus`
  at `reserve - price req rt resp`, and
- peels the 3 deterministic source steps off the returning run via
  `execSteps_split_of_done` to exhibit the actual resumed tail execution with
  strictly decreasing operational measure `count - 3 < count` and identical
  terminal state and `Observation`.

General reachable-prefix readiness (`source-invariant-readiness`) remains open:
staging alone does not imply handler success. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.Rooted

/-! ### Deterministic source-prefix splitting -/

/-- Deterministically split a `k`-step executable prefix off a terminating
`n`-step source execution, yielding `k ≤ n` and the residual `(n - k)`-step
execution from `mid` to the exact same terminal state `final` (and hence the
exact same `Observation`). For `k > 0`, `n - k < n` is an honest decreasing
measure for induction on returning executions. -/
theorem execSteps_split_of_done
    {impl : ExternalImpl} {k n : Nat} {start mid final : MachineState}
    {obs : Observation}
    (pref : ExecSteps impl k start mid)
    (steps : ExecSteps impl n start final)
    (done : executeStep impl final = .done obs) :
    k ≤ n ∧ ExecSteps impl (n - k) mid final := by
  induction pref generalizing n with
  | refl =>
      exact ⟨Nat.zero_le n, by simpa using steps⟩
  | step head tail ih =>
      cases steps with
      | refl =>
          rw [head] at done
          cases done
      | step h rest =>
          rw [head] at h
          cases h
          obtain ⟨hle, hrest⟩ := ih rest
          exact ⟨Nat.succ_le_succ hle, by simpa [Nat.succ_sub_succ] using hrest⟩

/-! ### Directional ABI derivations over `ExternalSite.Rows` -/

private theorem declarationArgumentsSupported_raw_eq_emitted_of_refines
    {program : Fir.LeanIR.ImpureProgram} {locals : LocalKinds}
    {callee : LCNF.Decl .impure}
    {ps : List (LCNF.Param .impure)} {args : List (LCNF.Arg .impure)}
    {expected raw emitted : List AbiKind}
    (lanes : DeclarationArgumentsSupported program locals callee ps args
      expected raw emitted)
    (hRef : (raw.zip expected).all (fun pair => pair.fst.refines pair.snd) = true) :
    raw = emitted := by
  induction lanes with
  | nil => rfl
  | @erased _ _ _ actual _ _ _ _ _ _ _ hErased _ _ ih =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, hErased] at hRef
      have hAct : actual = .erased := by
        cases actual <;> simp [AbiKind.refines] at hRef
        rfl
      rw [hAct, ih hRef.2]
  | value _ _ _ _ _ ih =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hRef
      rw [ih hRef.2]

/-- On any reconstructed `ExternalSite.Rows`, `r.raw = r.emitted` is redundant
once directional argument refinement `kindsRefine r.raw r.params = true` holds. -/
theorem rows_raw_eq_emitted_of_kindsRefine
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    (r : ExternalSite.Rows ctx decl name xs callee)
    (hRef : kindsRefine r.raw r.params = true) :
    r.raw = r.emitted := by
  simp only [kindsRefine, Bool.and_eq_true, beq_iff_eq] at hRef
  have hAll : (r.raw.toList.zip r.params.toList).all
      (fun pair => pair.fst.refines pair.snd) = true := by
    simpa only [← Array.all_toList, Array.toList_zip] using hRef.2
  have hList := declarationArgumentsSupported_raw_eq_emitted_of_refines r.lanes hAll
  exact Array.ext' hList

/-- Exact characterization of `r.profile.directional = true`: Conjunct 1
(`r.raw = r.emitted`) follows automatically from Conjunct 2 (`kindsRefine`). -/
theorem rows_directional_iff
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    (r : ExternalSite.Rows ctx decl name xs callee) :
    r.profile.directional = true ↔
      kindsRefine r.raw r.params = true ∧ r.declared = r.result := by
  constructor
  · intro h
    simp only [ExternalSite.Profile.directional, ExternalSite.Rows.profile,
      Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.2, h.2⟩
  · rintro ⟨hRef, hRes⟩
    have hSame := rows_raw_eq_emitted_of_kindsRefine r hRef
    simp only [ExternalSite.Profile.directional, ExternalSite.Rows.profile,
      Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨hSame, hRef⟩, hRes⟩

/-- Whenever the callee's ABI result kind is neither `.object` nor `.tagged`,
validated refinement `r.result.refines r.declared = true` forces `r.declared = r.result`. -/
theorem rows_declared_eq_result
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    (r : ExternalSite.Rows ctx decl name xs callee)
    (okResult : r.result ≠ .object ∧ r.result ≠ .tagged) :
    r.declared = r.result := by
  have hRef := r.refines
  cases hRes : r.result with
  | object => exact (okResult.1 hRes).elim
  | tagged => exact (okResult.2 hRes).elim
  | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64 | usize | float32 | float =>
      rw [hRes] at hRef
      cases hDec : r.declared <;> simp [hDec, AbiKind.refines] at hRef ⊢

/-- Generalization of `ExternalSite.Rows.ofWide` from `r.result = .tobject` to
every result ABI kind outside `{.object, .tagged}` (including `.tobject`,
`.uint64`, and all scalar/erased/reuseToken kinds). -/
theorem rows_directional_of_wide
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    (r : ExternalSite.Rows ctx decl name xs callee)
    (okParams : r.params.toList.all ExternalSite.wide = true)
    (okResult : r.result ≠ .object ∧ r.result ≠ .tagged) :
    r.profile.directional = true := by
  obtain ⟨same, ref⟩ := ExternalSite.agree r.lanes okParams
  have hSame : r.raw = r.emitted := Array.ext' same
  have hLen : r.raw.size = r.params.size := by
    simpa [← hSame] using r.lanes.normalizedLength
  have hDec : r.declared = r.result := rows_declared_eq_result r okResult
  simp only [ExternalSite.Profile.directional, ExternalSite.Rows.profile,
    kindsRefine, ← Array.all_toList, Array.toList_zip, hLen, ref, hDec,
    beq_iff_eq, Bool.and_eq_true]
  simp [hSame]

/-- Wide-signature directional ABI derivation directly from `ExternalTypes.signature`,
generalizing `ExternalSite.Rows.canonical` beyond `.tobject` results. -/
theorem rows_directional_of_signature
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    {params : Array AbiKind} {resKind : AbiKind}
    (r : ExternalSite.Rows ctx decl name xs callee)
    (sig : ExternalTypes.signature { params := callee.params.map (·.type), result := callee.type } =
      .ok { params, results := #[resKind] })
    (okParams : params.toList.all ExternalSite.wide = true)
    (okResult : resKind ≠ .object ∧ resKind ≠ .tagged) :
    r.params = params ∧ r.result = resKind ∧ r.declared = resKind ∧
      r.profile.directional = true := by
  have same := Except.ok.inj (r.sig.symm.trans sig)
  have hParams : r.params = params := congrArg Signature.params same
  have hResult : r.result = resKind := by
    simpa using congrArg Signature.results same
  have hDir : r.profile.directional = true :=
    rows_directional_of_wide r (by rw [hParams]; exact okParams) (by rw [hResult]; exact okResult)
  have hDec : r.declared = resKind :=
    (rows_declared_eq_result r (by rw [hResult]; exact okResult)).trans hResult
  exact ⟨hParams, hResult, hDec, hDir⟩

/-! ### Deriving ABI-typed source operands from `Focus` + `Rows` -/

private theorem semanticValuesAtAbi_of_refines
    {actual expected : List AbiKind} {vs : List Value}
    (typed : SemanticValuesAtAbi actual vs)
    (len : actual.length = expected.length)
    (ref : (actual.zip expected).all (fun pair => pair.fst.refines pair.snd) = true) :
    SemanticValuesAtAbi expected vs := by
  induction typed generalizing expected with
  | nil =>
      cases expected with
      | nil => exact .nil
      | cons _ _ => simp at len
  | cons hHead hTail ih =>
      cases expected with
      | nil => simp at len
      | cons e es =>
          simp only [List.length_cons, Nat.succ.injEq] at len
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ref
          exact .cons (hHead.ofRefines ref.1) (ih len ref.2)

private theorem evalArgs_toList_mapM
    {env : Env} {xs : Array (LCNF.Arg .impure)} {vs : Array Value}
    (read : evalArgs env xs = .ok vs) :
    xs.toList.mapM (evalArg env) = .ok vs.toList := by
  unfold evalArgs at read
  rw [Array.mapM_eq_mapM_toList] at read
  cases hList : xs.toList.mapM (evalArg env) with
  | error e => simp [hList] at read
  | ok l =>
      have hArr : l.toArray = vs := by simpa [hList] using read
      simp [← hArr]

/-- Recover `SemanticValuesAtAbi r.params.toList vs.toList` directly from the
live `Focus` state relation, `r.rawCompiled`, directional `kindsRefine`, and
successful argument evaluation `evalArgs env xs = .ok vs` (no target run). -/
theorem rows_semanticValuesAtAbi
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {impl : ExternalImpl} {rt : RuntimeState}
    {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure}
    {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
    {physical : StructuredWasmState Host} {reserve : Nat}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    {vs : Array Value}
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical)
    (r : ExternalSite.Rows ctx decl name xs callee)
    (hRef : kindsRefine r.raw r.params = true)
    (read : evalArgs env xs = .ok vs) :
    SemanticValuesAtAbi r.params.toList vs.toList := by
  obtain ⟨_, _, _, _, _, _, _, _, current, _⟩ := aligned
  have hCompiled := ConstructorArgsCompiled.ofCompileArgs r.rawCompiled
  have hRaw := hCompiled.semanticValuesAtAbi spec.localsAligned
    (evalArgs_toList_mapM read) current.core.core.focus.stateRelated
  simp only [kindsRefine, Bool.and_eq_true, beq_iff_eq] at hRef
  have hLen : r.raw.toList.length = r.params.toList.length := by
    simpa using hRef.1
  have hAll : (r.raw.toList.zip r.params.toList).all
      (fun pair => pair.fst.refines pair.snd) = true := by
    simpa only [← Array.all_toList, Array.toList_zip] using hRef.2
  exact semanticValuesAtAbi_of_refines hRaw hLen hAll

/-! ### Core induction case: returning external binding over `Focus` -/

/-- Returning-path induction case for an ordinary nonempty external `let`:

Given any compatible rooted `Focus`, static site facts (`fap`, `found`, `ext`,
`nonempty`, `dir`), a returning source execution (`steps`, `done`, `returned`),
an independent `PaidExternalHandler` at the actual installed
`physical.store.host.externals`, admitted request membership (receiving the
derived ABI-typed operands `SemanticValuesAtAbi`), and actual payable invocation
reserve (no uniform smaller-budget premise):

1. derives `evalArgs` (`read`) and `impl.call` (`called`) from source success
   via `ExternalSite.currentRows` + `ExternalSite.Rows.returning`,
2. feeds `Rooted.paidExternalAdvance_of_rows` to step to the continuation
   `Focus` at `reserve - price req rt resp`, preserving installed `externals`,
   literal `applyExternalResponse` runtime (trace prefix + world + heap),
   request/response refinement, and caller postcondition `extra`, and
3. exhibits the actual resumed tail source execution `ExecSteps impl (count - 3)
   resumed final` with `3 ≤ count` (strict decreasing measure `count - 3 < count`)
   and identical `Observation` (`ExecEvaluates impl resumed obs`). -/
theorem paidExternalAdvance_of_returning
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {impl : ExternalImpl} {rt : RuntimeState}
    {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure}
    {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
    {physical : StructuredWasmState Host} {reserve count : Nat}
    {final : MachineState} {obs : Observation} {retVal : Value}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    {admits : ExternalRequest → AbiKind → Prop}
    {price : ExternalRequest → RuntimeState → ExternalResponse → Nat}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    (fap : decl.value = .fap name xs)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    (dir : ∀ r : ExternalSite.Rows ctx decl name xs callee, r.profile.directional = true)
    (steps : ExecSteps impl count (sourceCodeState ctx rt env (.let decl tail)) final)
    (done : executeStep impl final = .done obs)
    (returned : obs.outcome = .returned retVal)
    (handler : PaidExternalHandler admits physical.store.host.externals impl price extra)
    (admitted : ∀ (r : ExternalSite.Rows ctx decl name xs callee) vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi r.params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      admits (declarationExternalRequest callee vs) r.result)
    (payable : ∀ (r : ExternalSite.Rows ctx decl name xs callee) vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi r.params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      price (declarationExternalRequest callee vs) rt resp ≤ reserve)
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical) :
    ∃ (vs : Array Value) (resp : ExternalResponse) (resKind : AbiKind),
      let req := declarationExternalRequest callee vs
      let nextRt := semanticExternalRuntimeAfter req rt resp
      let resumed := sourceCodeState ctx nextRt (bind env decl.fvarId resp.value) tail
      let cost := price req rt resp
      evalArgs env xs = .ok vs ∧
      impl.call req rt = .ok resp ∧
      letValueKind decl = .ok resKind ∧
      getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId, resKind) ∧
      SemanticValueAtAbi resKind resp.value ∧
      cost ≤ reserve ∧
      3 ≤ count ∧
      ExecSteps impl 3 (sourceCodeState ctx rt env (.let decl tail)) resumed ∧
      ExecSteps impl (count - 3) resumed final ∧
      ExecEvaluates impl resumed obs ∧
      ∃ prefixLength last cReq cResp,
        FinitePath (StructuredWasmStep target.wasmModule hosts.env)
          (prefixLength + 1 + 1) physical last ∧
        Focus spec impl resumed tail (reserve - cost) last ∧
        last.store.host.externals = physical.store.host.externals ∧
        cReq.name = name ∧
        cReq.paramTypes = callee.params.map (·.type) ∧
        cReq.resultType = callee.type ∧
        cReq.resultKind = resKind ∧
        last.store.host.runtime =
          physical.store.host.runtime.applyExternalResponse cReq cResp ∧
        (∃ w w',
          ConcreteRuntimeRel physical.store.host.runtime w rt ∧
          ConcreteExternalRequestRel w cReq req ∧
          ConcreteExternalResponseRel w w' req rt resKind cResp resp) ∧
        extra cReq physical.store.host.runtime cResp := by
  have hAligned := aligned
  obtain ⟨_, _, _, _, _, _, _, _, current, _⟩ := aligned
  obtain ⟨r⟩ := ExternalSite.currentRows current fap found ext nonempty
  obtain ⟨vs, resp, read, called⟩ :=
    r.returning rfl rfl nonempty ⟨count, final, steps, done⟩ returned
  obtain ⟨hRef, hDecEq⟩ := (rows_directional_iff r).mp (dir r)
  have hTypedArgs : SemanticValuesAtAbi r.params.toList vs.toList :=
    rows_semanticValuesAtAbi hAligned r hRef read
  have hAdmit := admitted r vs resp read hTypedArgs called
  have hFits := payable r vs resp read hTypedArgs called
  have hLaw : PaidResponseAt (declarationExternalRequest callee vs) r.result
      physical.store.host.externals impl rt resp reserve
      (price (declarationExternalRequest callee vs) rt resp) extra :=
    handler (declarationExternalRequest callee vs) r.result rt resp reserve hAdmit
  have hResKindEq : letValueKind decl = .ok r.result := by
    rw [← hDecEq]
    exact r.annotation
  obtain ⟨hSrc3, prefixLength, last, cReq, cResp, hPath, hNext, hExt,
      hcName, hcParams, hcRes, hcKind, hRtAfter, hRel, hExtra⟩ :=
    paidExternalAdvance_of_rows (extra := extra) (cost := price (declarationExternalRequest callee vs) rt resp)
      fap found ext nonempty hResKindEq dir read called hLaw hFits hAligned
  obtain ⟨hGe3, hTailSteps⟩ := execSteps_split_of_done hSrc3 steps done
  have hValTyped : SemanticValueAtAbi r.result resp.value := by
    obtain ⟨_, _, _, _, hRespRel⟩ := hRel
    exact (physicalOfLane_related hRespRel.value).semanticValueAtAbi
  refine ⟨vs, resp, r.result, read, called, hResKindEq, r.written, hValTyped, hFits,
    hGe3, hSrc3, hTailSteps, ⟨count - 3, final, hTailSteps, done⟩,
    prefixLength, last, cReq, cResp, hPath, hNext, hExt, hcName, hcParams, hcRes,
    hcKind, hRtAfter, hRel, hExtra⟩

/-- Wide-signature specialization of `paidExternalAdvance_of_returning`:
drops `dir`, drops `resKindEq`, fixes `resKind` directly from
`ExternalTypes.signature`, and removes `ExternalSite.Rows` from `admitted` and
`payable` whenever all parameters are `ExternalSite.wide` and
`resKind ∉ {.object, .tagged}`. -/
theorem paidExternalAdvance_of_returning_wide
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {impl : ExternalImpl} {rt : RuntimeState}
    {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure}
    {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
    {physical : StructuredWasmState Host} {reserve count : Nat}
    {final : MachineState} {obs : Observation} {retVal : Value}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    {params : Array AbiKind} {resKind : AbiKind}
    {admits : ExternalRequest → AbiKind → Prop}
    {price : ExternalRequest → RuntimeState → ExternalResponse → Nat}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    (fap : decl.value = .fap name xs)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    (sig : ExternalTypes.signature { params := callee.params.map (·.type), result := callee.type } =
      .ok { params, results := #[resKind] })
    (wideParams : params.toList.all ExternalSite.wide = true)
    (wideResult : resKind ≠ .object ∧ resKind ≠ .tagged)
    (steps : ExecSteps impl count (sourceCodeState ctx rt env (.let decl tail)) final)
    (done : executeStep impl final = .done obs)
    (returned : obs.outcome = .returned retVal)
    (handler : PaidExternalHandler admits physical.store.host.externals impl price extra)
    (admitted : ∀ vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      admits (declarationExternalRequest callee vs) resKind)
    (payable : ∀ vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      price (declarationExternalRequest callee vs) rt resp ≤ reserve)
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical) :
    ∃ (vs : Array Value) (resp : ExternalResponse),
      let req := declarationExternalRequest callee vs
      let nextRt := semanticExternalRuntimeAfter req rt resp
      let resumed := sourceCodeState ctx nextRt (bind env decl.fvarId resp.value) tail
      let cost := price req rt resp
      evalArgs env xs = .ok vs ∧
      impl.call req rt = .ok resp ∧
      letValueKind decl = .ok resKind ∧
      getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId, resKind) ∧
      SemanticValueAtAbi resKind resp.value ∧
      cost ≤ reserve ∧
      3 ≤ count ∧
      ExecSteps impl 3 (sourceCodeState ctx rt env (.let decl tail)) resumed ∧
      ExecSteps impl (count - 3) resumed final ∧
      ExecEvaluates impl resumed obs ∧
      ∃ prefixLength last cReq cResp,
        FinitePath (StructuredWasmStep target.wasmModule hosts.env)
          (prefixLength + 1 + 1) physical last ∧
        Focus spec impl resumed tail (reserve - cost) last ∧
        last.store.host.externals = physical.store.host.externals ∧
        cReq.name = name ∧
        cReq.paramTypes = callee.params.map (·.type) ∧
        cReq.resultType = callee.type ∧
        cReq.resultKind = resKind ∧
        last.store.host.runtime =
          physical.store.host.runtime.applyExternalResponse cReq cResp ∧
        (∃ w w',
          ConcreteRuntimeRel physical.store.host.runtime w rt ∧
          ConcreteExternalRequestRel w cReq req ∧
          ConcreteExternalResponseRel w w' req rt resKind cResp resp) ∧
        extra cReq physical.store.host.runtime cResp := by
  have hDir : ∀ r : ExternalSite.Rows ctx decl name xs callee, r.profile.directional = true :=
    fun r => (rows_directional_of_signature r sig wideParams wideResult).2.2.2
  have hAdmit : ∀ (r : ExternalSite.Rows ctx decl name xs callee) vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi r.params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      admits (declarationExternalRequest callee vs) r.result := by
    intro r vs resp hRead hTyped hCall
    obtain ⟨hP, hR, _, _⟩ := rows_directional_of_signature r sig wideParams wideResult
    rw [hR]
    exact admitted vs resp hRead (hP ▸ hTyped) hCall
  have hPay : ∀ (r : ExternalSite.Rows ctx decl name xs callee) vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi r.params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      price (declarationExternalRequest callee vs) rt resp ≤ reserve := by
    intro r vs resp hRead hTyped hCall
    obtain ⟨hP, _, _, _⟩ := rows_directional_of_signature r sig wideParams wideResult
    exact payable vs resp hRead (hP ▸ hTyped) hCall
  have hAligned := aligned
  obtain ⟨_, _, _, _, _, _, _, _, current, _⟩ := aligned
  obtain ⟨r0⟩ := ExternalSite.currentRows current fap found ext nonempty
  obtain ⟨_, hR0, hD0, _⟩ := rows_directional_of_signature r0 sig wideParams wideResult
  obtain ⟨vs, resp, rk, hRead, hCall, hLetKind, hWritten, hValTyped, hFits, hGe3, hSrc3,
      hTailSteps, hEval, rest⟩ :=
    paidExternalAdvance_of_returning (extra := extra) fap found ext nonempty hDir
      steps done returned handler hAdmit hPay hAligned
  have hRkEq : rk = resKind := by
    have hAnn : letValueKind decl = .ok resKind := hD0 ▸ r0.annotation
    exact Except.ok.inj (hLetKind.symm.trans hAnn)
  subst hRkEq
  exact ⟨vs, resp, hRead, hCall, hLetKind, hWritten, hValTyped, hFits, hGe3, hSrc3,
    hTailSteps, hEval, rest⟩

/-! ### General typed consumers for inductive tails and single-call exports -/

/-- General inductive-tail continuation combinator over `Rooted.Focus`:
consumes the returning-path external binding step at `(decl, tail, reserve)`,
passes the full step evidence (`3 ≤ count`, `count - 3 < count`, residual
`ExecSteps impl (count - 3) resumed final`, `ExecEvaluates impl resumed obs`,
continuation `Focus` at `reserve - cost`, `cReq` metadata, literal
`applyExternalResponse`, witness/request/response relations, and `extra`) to an
arbitrary tail continuation `k`, and composes the target Wasm `FinitePath` via
`FinitePath.trans`. -/
theorem returningExternalLet_then
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {impl : ExternalImpl} {rt : RuntimeState}
    {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure}
    {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
    {physical : StructuredWasmState Host} {reserve count : Nat}
    {final : MachineState} {obs : Observation} {retVal : Value}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    {admits : ExternalRequest → AbiKind → Prop}
    {price : ExternalRequest → RuntimeState → ExternalResponse → Nat}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    {Post : StructuredWasmState Host → Prop}
    (fap : decl.value = .fap name xs)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    (dir : ∀ r : ExternalSite.Rows ctx decl name xs callee, r.profile.directional = true)
    (steps : ExecSteps impl count (sourceCodeState ctx rt env (.let decl tail)) final)
    (done : executeStep impl final = .done obs)
    (returned : obs.outcome = .returned retVal)
    (handler : PaidExternalHandler admits physical.store.host.externals impl price extra)
    (admitted : ∀ (r : ExternalSite.Rows ctx decl name xs callee) vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi r.params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      admits (declarationExternalRequest callee vs) r.result)
    (payable : ∀ (r : ExternalSite.Rows ctx decl name xs callee) vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi r.params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      price (declarationExternalRequest callee vs) rt resp ≤ reserve)
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical)
    (k : ∀ (vs : Array Value) (resp : ExternalResponse) (resKind : AbiKind)
        (mid : StructuredWasmState Host) (cReq : ConcreteExternalRequest)
        (cResp : ConcreteExternalResponse),
      let req := declarationExternalRequest callee vs
      let nextRt := semanticExternalRuntimeAfter req rt resp
      let resumed := sourceCodeState ctx nextRt (bind env decl.fvarId resp.value) tail
      let cost := price req rt resp
      evalArgs env xs = .ok vs →
      impl.call req rt = .ok resp →
      letValueKind decl = .ok resKind →
      getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId, resKind) →
      SemanticValueAtAbi resKind resp.value →
      cost ≤ reserve →
      3 ≤ count →
      count - 3 < count →
      ExecSteps impl (count - 3) resumed final →
      ExecEvaluates impl resumed obs →
      Focus spec impl resumed tail (reserve - cost) mid →
      mid.store.host.externals = physical.store.host.externals →
      cReq.name = name →
      cReq.paramTypes = callee.params.map (·.type) →
      cReq.resultType = callee.type →
      cReq.resultKind = resKind →
      mid.store.host.runtime =
        physical.store.host.runtime.applyExternalResponse cReq cResp →
      (∃ w w',
        ConcreteRuntimeRel physical.store.host.runtime w rt ∧
        ConcreteExternalRequestRel w cReq req ∧
        ConcreteExternalResponseRel w w' req rt resKind cResp resp) →
      extra cReq physical.store.host.runtime cResp →
      ∃ tailSteps last,
        FinitePath (StructuredWasmStep target.wasmModule hosts.env) tailSteps mid last ∧
        Post last) :
    ∃ totalSteps last,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) totalSteps physical last ∧
      Post last := by
  obtain ⟨vs, resp, resKind, hRead, hCall, hLetKind, hWritten, hValTyped, hFits, hGe3, _,
      hTailSteps, hEval, _, mid, cReq, cResp, hPath1, hNext, hExt,
      hcName, hcParams, hcRes, hcKind, hRtAfter, hRel, hExtra⟩ :=
    paidExternalAdvance_of_returning (extra := extra) fap found ext nonempty dir
      steps done returned handler admitted payable aligned
  obtain ⟨tailSteps, last, hPath2, hPost⟩ :=
    k vs resp resKind mid cReq cResp hRead hCall hLetKind hWritten hValTyped hFits
      hGe3 (by omega) hTailSteps hEval hNext hExt hcName hcParams hcRes hcKind
      hRtAfter hRel hExtra
  exact ⟨_, last, hPath1.trans hPath2, hPost⟩

/-- Wide-signature specialization of `returningExternalLet_then`, fixing
`resKind` from `ExternalTypes.signature` and dropping `dir` and `Rows`. -/
theorem returningExternalLet_then_wide
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {impl : ExternalImpl} {rt : RuntimeState}
    {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure}
    {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
    {physical : StructuredWasmState Host} {reserve count : Nat}
    {final : MachineState} {obs : Observation} {retVal : Value}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    {params : Array AbiKind} {resKind : AbiKind}
    {admits : ExternalRequest → AbiKind → Prop}
    {price : ExternalRequest → RuntimeState → ExternalResponse → Nat}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    {Post : StructuredWasmState Host → Prop}
    (fap : decl.value = .fap name xs)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    (sig : ExternalTypes.signature { params := callee.params.map (·.type), result := callee.type } =
      .ok { params, results := #[resKind] })
    (wideParams : params.toList.all ExternalSite.wide = true)
    (wideResult : resKind ≠ .object ∧ resKind ≠ .tagged)
    (steps : ExecSteps impl count (sourceCodeState ctx rt env (.let decl tail)) final)
    (done : executeStep impl final = .done obs)
    (returned : obs.outcome = .returned retVal)
    (handler : PaidExternalHandler admits physical.store.host.externals impl price extra)
    (admitted : ∀ vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      admits (declarationExternalRequest callee vs) resKind)
    (payable : ∀ vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      price (declarationExternalRequest callee vs) rt resp ≤ reserve)
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical)
    (k : ∀ (vs : Array Value) (resp : ExternalResponse)
        (mid : StructuredWasmState Host) (cReq : ConcreteExternalRequest)
        (cResp : ConcreteExternalResponse),
      let req := declarationExternalRequest callee vs
      let nextRt := semanticExternalRuntimeAfter req rt resp
      let resumed := sourceCodeState ctx nextRt (bind env decl.fvarId resp.value) tail
      let cost := price req rt resp
      evalArgs env xs = .ok vs →
      impl.call req rt = .ok resp →
      letValueKind decl = .ok resKind →
      getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId, resKind) →
      SemanticValueAtAbi resKind resp.value →
      cost ≤ reserve →
      3 ≤ count →
      count - 3 < count →
      ExecSteps impl (count - 3) resumed final →
      ExecEvaluates impl resumed obs →
      Focus spec impl resumed tail (reserve - cost) mid →
      mid.store.host.externals = physical.store.host.externals →
      cReq.name = name →
      cReq.paramTypes = callee.params.map (·.type) →
      cReq.resultType = callee.type →
      cReq.resultKind = resKind →
      mid.store.host.runtime =
        physical.store.host.runtime.applyExternalResponse cReq cResp →
      (∃ w w',
        ConcreteRuntimeRel physical.store.host.runtime w rt ∧
        ConcreteExternalRequestRel w cReq req ∧
        ConcreteExternalResponseRel w w' req rt resKind cResp resp) →
      extra cReq physical.store.host.runtime cResp →
      ∃ tailSteps last,
        FinitePath (StructuredWasmStep target.wasmModule hosts.env) tailSteps mid last ∧
        Post last) :
    ∃ totalSteps last,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) totalSteps physical last ∧
      Post last := by
  have hDir : ∀ r : ExternalSite.Rows ctx decl name xs callee, r.profile.directional = true :=
    fun r => (rows_directional_of_signature r sig wideParams wideResult).2.2.2
  have hAligned := aligned
  obtain ⟨_, _, _, _, _, _, _, _, current, _⟩ := aligned
  obtain ⟨r0⟩ := ExternalSite.currentRows current fap found ext nonempty
  obtain ⟨_, _, hD0, _⟩ := rows_directional_of_signature r0 sig wideParams wideResult
  have hAnn : letValueKind decl = .ok resKind := hD0 ▸ r0.annotation
  exact returningExternalLet_then (extra := extra) (Post := Post)
    fap found ext nonempty hDir steps done returned handler
    (fun r vs resp hRead hTyped hCall => by
      obtain ⟨hP, hR, _, _⟩ := rows_directional_of_signature r sig wideParams wideResult
      rw [hR]; exact admitted vs resp hRead (hP ▸ hTyped) hCall)
    (fun r vs resp hRead hTyped hCall => by
      obtain ⟨hP, _, _, _⟩ := rows_directional_of_signature r sig wideParams wideResult
      exact payable vs resp hRead (hP ▸ hTyped) hCall)
    hAligned
    (fun vs resp rk mid cReq cResp hRead hCall hLetKind hWritten hValTyped hFits
        hGe3 hLt hTailSteps hEval hNext hExt hcName hcParams hcRes hcKind
        hRtAfter hRel hExtra => by
      have hRkEq : rk = resKind := Except.ok.inj (hLetKind.symm.trans hAnn)
      subst hRkEq
      exact k vs resp mid cReq cResp hRead hCall hLetKind hWritten hValTyped hFits
        hGe3 hLt hTailSteps hEval hNext hExt hcName hcParams hcRes hcKind
        hRtAfter hRel hExtra)

/-- Extract the compiled local kind and return compatibility directly from a
validated `Focus` at `.return id`. -/
theorem focus_return_local_compatible
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {impl : ExternalImpl} {body : LCNF.Code .impure}
    {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
    {s : MachineState} {id : FVarId} {reserve : Nat}
    {physical : StructuredWasmState Host}
    (aligned : Focus spec impl s (.return id) reserve physical) :
    ∃ actual, getLocal ctx id = .ok (.localGet id, actual) ∧
      actual.leanCompatible spec.sourceResultKind = true := by
  obtain ⟨_, _, _, _, _, _, _, _, current, _⟩ := aligned
  obtain ⟨_, locals, _, _, valFocus, agrees, _⟩ := current.core.validation
  have hSup := valFocus.supported
  cases hFind : findLocalKind? locals id with
  | none => simp [supportedCodeWithJoins, hFind] at hSup
  | some actual =>
      exact ⟨actual, agrees hFind, by simpa [supportedCodeWithJoins, hFind] using hSup⟩

private theorem refines_of_leanCompatible_of_ne_object_tagged
    {actual expected : AbiKind}
    (hCompat : actual.leanCompatible expected = true)
    (hNe : expected ≠ .object ∧ expected ≠ .tagged) :
    actual.refines expected = true := by
  cases expected with
  | object => exact (hNe.1 rfl).elim
  | tagged => exact (hNe.2 rfl).elim
  | tobject | erased | reuseToken | uint8 | uint16 | uint32 | uint64 | usize | float32 | float =>
      cases actual <;> first | rfl | cases hCompat

/-- General typed export consumer for ANY supported export whose body is a
single ordinary nonempty external call followed immediately by returning the
bound local (`body = .let decl (.return decl.fvarId)`).

Derives `read`, `called`, destination local lookup, continuation `Focus`,
return compatibility via `focus_return_local_compatible`, exact `count = 4`,
and `ConcreteExportTerminatesWith` (exposing full `cReq` metadata and relational
witness to `postOfExtra`) without assuming any target run or program-specific
`ExternalCallShape`. -/
theorem returningExternalLet_return_export
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {exportName : String}
    {impl : ExternalImpl} {rt : RuntimeState}
    {env : Env} {decl : LCNF.LetDecl .impure}
    {spec : ConcreteSupportedExport program ctx (.let decl (.return decl.fvarId))
      sym fn target hosts exportName}
    {st : Wasm.Store Host} {params : List Wasm.Value} {reserve count : Nat}
    {final : MachineState} {obs : Observation} {retVal : Value}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    {admits : ExternalRequest → AbiKind → Prop}
    {price : ExternalRequest → RuntimeState → ExternalResponse → Nat}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    {storePost : Wasm.Store Host → Prop}
    (arity : params.length = spec.targetFunction.numParams)
    (fap : decl.value = .fap name xs)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    (dir : ∀ r : ExternalSite.Rows ctx decl name xs callee, r.profile.directional = true)
    (retRefines : ∀ r : ExternalSite.Rows ctx decl name xs callee,
      r.result.leanCompatible spec.sourceResultKind = true →
      r.result.refines spec.sourceResultKind = true)
    (steps : ExecSteps impl count
      (sourceCodeState ctx rt env (.let decl (.return decl.fvarId))) final)
    (done : executeStep impl final = .done obs)
    (returned : obs.outcome = .returned retVal)
    (handler : PaidExternalHandler admits st.host.externals impl price extra)
    (admitted : ∀ (r : ExternalSite.Rows ctx decl name xs callee) vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi r.params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      admits (declarationExternalRequest callee vs) r.result)
    (payable : ∀ (r : ExternalSite.Rows ctx decl name xs callee) vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi r.params.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      price (declarationExternalRequest callee vs) rt resp ≤ reserve)
    (aligned : Focus spec.toConcreteSupportedFunction impl
      (sourceCodeState ctx rt env (.let decl (.return decl.fvarId)))
      (.let decl (.return decl.fvarId)) reserve
      (concreteStructuredFunctionEntry spec.targetFunction st params))
    (postOfExtra : ∀ vs resp resKind cReq cResp (lastSt : Wasm.Store Host),
      let req := declarationExternalRequest callee vs
      evalArgs env xs = .ok vs →
      impl.call req rt = .ok resp →
      letValueKind decl = .ok resKind →
      cReq.name = name →
      cReq.paramTypes = callee.params.map (·.type) →
      cReq.resultType = callee.type →
      cReq.resultKind = resKind →
      lastSt.host.runtime = st.host.runtime.applyExternalResponse cReq cResp →
      (∃ w w',
        ConcreteRuntimeRel st.host.runtime w rt ∧
        ConcreteExternalRequestRel w cReq req ∧
        ConcreteExternalResponseRel w w' req rt resKind cResp resp) →
      extra cReq st.host.runtime cResp →
      storePost lastSt) :
    ∃ (vs : Array Value) (resp : ExternalResponse),
      let req := declarationExternalRequest callee vs
      let nextRt := semanticExternalRuntimeAfter req rt resp
      evalArgs env xs = .ok vs ∧
      impl.call req rt = .ok resp ∧
      retVal = resp.value ∧
      obs = ReturnedObservation nextRt resp.value ∧
      final.runtime = nextRt ∧
      final.control = .yielded resp.value ∧
      final.frames = [] ∧
      count = 4 ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule exportName st params
        (fun finalSt values =>
          RefinedReturnPost nextRt resp.value spec.sourceResultKind [] finalSt values ∧
          storePost finalSt) := by
  have hAligned := aligned
  obtain ⟨_, _, _, _, _, _, _, _, current0, _⟩ := aligned
  obtain ⟨r0⟩ := ExternalSite.currentRows current0 fap found ext nonempty
  obtain ⟨_, hDecEq0⟩ := (rows_directional_iff r0).mp (dir r0)
  have hEntryStore :
      (concreteStructuredFunctionEntry spec.targetFunction st params).store = st := rfl
  obtain ⟨vs, resp, resKind, hRead, hCall, hLetKind, hWritten, hValTyped, _, _, _,
      hTailSteps, _, _, mid, cReq, cResp, hPath1, hNext, _, hcN, hcP, hcR, hcK,
      hRtAfter, hRel, hExtra⟩ :=
    paidExternalAdvance_of_returning (extra := extra) fap found ext nonempty dir
      steps done returned handler admitted payable hAligned
  obtain ⟨actual, hLoc, hCompat⟩ := focus_return_local_compatible hNext
  have hActEq : actual = resKind :=
    congrArg Prod.snd (Except.ok.inj (hLoc.symm.trans hWritten))
  subst hActEq
  have hRkEq : actual = r0.result := by
    have hAnn : letValueKind decl = .ok r0.result := hDecEq0 ▸ r0.annotation
    exact Except.ok.inj (hLetKind.symm.trans hAnn)
  have hRetRef : actual.refines spec.sourceResultKind = true :=
    hRkEq ▸ retRefines r0 (hRkEq ▸ hCompat)
  have hTypedSpec : SemanticValueAtAbi spec.sourceResultKind resp.value :=
    hValTyped.ofRefines hRetRef
  obtain ⟨src, _, last, _, hSrcRet, hRtEq, hDoneRet, hPathRet, hTerm, hStoreEq⟩ :=
    returnFocus (id := decl.fvarId) (actual := actual)
      (by simp [lookup, Fir.LeanIR.Impure.bind])
      hWritten hCompat hTypedSpec hNext
  have hFinalEq : final = src :=
    ExecSteps.final_eq_of_done hTailSteps done hSrcRet hDoneRet
  have hObsEq : obs = ReturnedObservation
      (semanticExternalRuntimeAfter (declarationExternalRequest callee vs) rt resp) resp.value := by
    rw [hFinalEq, hDoneRet] at done
    exact (ExecResult.done.inj done).symm
  have hRetValEq : retVal = resp.value := by
    rw [hObsEq] at returned
    exact (Outcome.returned.inj returned).symm
  have hCount4 : count = 4 := by
    have hSplit1 := execSteps_split_of_done hSrcRet hTailSteps done
    cases hRem : count - 3 - 1 with
    | zero => omega
    | succ k =>
        have hSt := hSplit1.2
        rw [hRem] at hSt
        cases hSt with
        | step hStep _ =>
            rw [hDoneRet] at hStep
            cases hStep
  have hStorePost : storePost last.store :=
    postOfExtra vs resp actual cReq cResp last.store hRead hCall hLetKind hcN hcP hcR hcK
      (by rw [hStoreEq, hRtAfter, hEntryStore]) hRel hExtra
  obtain ⟨hCtrl, hFrames, hExport⟩ :=
    terminalExport_of_rootedYield (extra := storePost) spec arity hRtEq hDoneRet
      (hPath1.trans hPathRet) hTerm hStorePost
  refine ⟨vs, resp, hRead, hCall, hRetValEq, hObsEq, ?_, ?_, ?_, hCount4, hExport⟩
  · rw [hFinalEq]; exact hRtEq
  · rw [hFinalEq]; exact hCtrl
  · rw [hFinalEq]; exact hFrames

/-- Wide-signature, wide-return specialization of `returningExternalLet_return_export`:
delegates directly to `returningExternalLet_return_export`, dropping both `dir`
and `retRefines` whenever `sig` is wide and `spec.sourceResultKind ∉ {.object, .tagged}`. -/
theorem returningExternalLet_return_export_wide
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {exportName : String}
    {impl : ExternalImpl} {rt : RuntimeState}
    {env : Env} {decl : LCNF.LetDecl .impure}
    {spec : ConcreteSupportedExport program ctx (.let decl (.return decl.fvarId))
      sym fn target hosts exportName}
    {st : Wasm.Store Host} {params : List Wasm.Value} {reserve count : Nat}
    {final : MachineState} {obs : Observation} {retVal : Value}
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    {sigParams : Array AbiKind} {resKind : AbiKind}
    {admits : ExternalRequest → AbiKind → Prop}
    {price : ExternalRequest → RuntimeState → ExternalResponse → Nat}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    {storePost : Wasm.Store Host → Prop}
    (arity : params.length = spec.targetFunction.numParams)
    (fap : decl.value = .fap name xs)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    (sig : ExternalTypes.signature { params := callee.params.map (·.type), result := callee.type } =
      .ok { params := sigParams, results := #[resKind] })
    (wideParams : sigParams.toList.all ExternalSite.wide = true)
    (wideResult : resKind ≠ .object ∧ resKind ≠ .tagged)
    (wideSpecResult : spec.sourceResultKind ≠ .object ∧ spec.sourceResultKind ≠ .tagged)
    (steps : ExecSteps impl count
      (sourceCodeState ctx rt env (.let decl (.return decl.fvarId))) final)
    (done : executeStep impl final = .done obs)
    (returned : obs.outcome = .returned retVal)
    (handler : PaidExternalHandler admits st.host.externals impl price extra)
    (admitted : ∀ vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi sigParams.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      admits (declarationExternalRequest callee vs) resKind)
    (payable : ∀ vs resp,
      evalArgs env xs = .ok vs →
      SemanticValuesAtAbi sigParams.toList vs.toList →
      impl.call (declarationExternalRequest callee vs) rt = .ok resp →
      price (declarationExternalRequest callee vs) rt resp ≤ reserve)
    (aligned : Focus spec.toConcreteSupportedFunction impl
      (sourceCodeState ctx rt env (.let decl (.return decl.fvarId)))
      (.let decl (.return decl.fvarId)) reserve
      (concreteStructuredFunctionEntry spec.targetFunction st params))
    (postOfExtra : ∀ vs resp cReq cResp (lastSt : Wasm.Store Host),
      let req := declarationExternalRequest callee vs
      evalArgs env xs = .ok vs →
      impl.call req rt = .ok resp →
      cReq.name = name →
      cReq.paramTypes = callee.params.map (·.type) →
      cReq.resultType = callee.type →
      cReq.resultKind = resKind →
      lastSt.host.runtime = st.host.runtime.applyExternalResponse cReq cResp →
      (∃ w w',
        ConcreteRuntimeRel st.host.runtime w rt ∧
        ConcreteExternalRequestRel w cReq req ∧
        ConcreteExternalResponseRel w w' req rt resKind cResp resp) →
      extra cReq st.host.runtime cResp →
      storePost lastSt) :
    ∃ (vs : Array Value) (resp : ExternalResponse),
      let req := declarationExternalRequest callee vs
      let nextRt := semanticExternalRuntimeAfter req rt resp
      evalArgs env xs = .ok vs ∧
      impl.call req rt = .ok resp ∧
      retVal = resp.value ∧
      obs = ReturnedObservation nextRt resp.value ∧
      final.runtime = nextRt ∧
      final.control = .yielded resp.value ∧
      final.frames = [] ∧
      count = 4 ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule exportName st params
        (fun finalSt values =>
          RefinedReturnPost nextRt resp.value spec.sourceResultKind [] finalSt values ∧
          storePost finalSt) := by
  have hAligned := aligned
  obtain ⟨_, _, _, _, _, _, _, _, current0, _⟩ := aligned
  obtain ⟨r0⟩ := ExternalSite.currentRows current0 fap found ext nonempty
  obtain ⟨_, hR0, hD0, _⟩ := rows_directional_of_signature r0 sig wideParams wideResult
  have hDir : ∀ r : ExternalSite.Rows ctx decl name xs callee, r.profile.directional = true :=
    fun r => (rows_directional_of_signature r sig wideParams wideResult).2.2.2
  exact returningExternalLet_return_export (extra := extra) (storePost := storePost)
    arity fap found ext nonempty hDir
    (fun _ hCompat => refines_of_leanCompatible_of_ne_object_tagged hCompat wideSpecResult)
    steps done returned handler
    (fun r vs resp hRead hTyped hCall => by
      obtain ⟨hP, hR, _, _⟩ := rows_directional_of_signature r sig wideParams wideResult
      rw [hR]; exact admitted vs resp hRead (hP ▸ hTyped) hCall)
    (fun r vs resp hRead hTyped hCall => by
      obtain ⟨hP, _, _, _⟩ := rows_directional_of_signature r sig wideParams wideResult
      exact payable vs resp hRead (hP ▸ hTyped) hCall)
    hAligned
    (fun vs resp rk cReq cResp lastSt hRead hCall hLetKind hcN hcP hcR hcK hRtAfter hRel hExtra => by
      have hAnn : letValueKind decl = .ok resKind := hD0 ▸ r0.annotation
      have hRkEq : rk = resKind := Except.ok.inj (hLetKind.symm.trans hAnn)
      subst hRkEq
      exact postOfExtra vs resp cReq cResp lastSt hRead hCall hcN hcP hcR hcK hRtAfter hRel hExtra)

end FirBlueprint.Targets.Rooted
