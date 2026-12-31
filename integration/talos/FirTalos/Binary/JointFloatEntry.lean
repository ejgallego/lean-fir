import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.JointFloat
import FirTalos.Binary.FloatNumericAgreement
import FirTalos.Binary.ExternalWordImports
import FirTalos.Binary.JointReleased

/-!
# Complete Joint-Table Entry for All 16 Registered IEEE-754 Float Primitives

Wires the complete Float family into `HelperEntry tablePrimitives tableHost`
(`entry`) and `HelperEntry tablePrimitives tableHostIn` (`released`), covering
all **16** registered `FloatPrimitives.Op` declarations with ZERO extra premises
and ZERO argument conditions:

- **Raw casts & signs (4):** `Float.ofBits`, `Float.ofModel`, `Float.neg`, `Float.abs`
- **Arithmetic & rounding (7):** `Float.add`, `Float.sub`, `Float.mul`, `Float.div`,
  `Float.sqrt`, `Float.floor`, `Float.round`
- **Word conversions (2):** `UInt64.toFloat`, `Float.toUInt64`
- **Comparisons (3):** `Float.beq`, `Float.decLt`, `Float.decLe`

Composition:
- `JointFloat.served` — scalar primitive totality and host agreement
- `LinkerFloat.float_installs_all` — complete 42-step linker placement
- `LinkerFloat.operation_float` + `JointFloat.follows` + `FloatNumericAgreement.agrees_all`
  — Wasm helper execution refinement for all 16 ops on every 64-bit IEEE-754 encoding
- `HelperEntry.released` — lifts cleanly to `tableHostIn` for direct union into `All.entry`
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.Floats

open Lean (Name)
open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalWords
open FirTalos.Binary.LinkerFloat FirTalos.Binary.FloatBridge FirTalos.Binary.FloatNumericAgreement
open FirTalos.Linking FirTalos.Linking.Joint

open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private tags_eq tag_eq from FirTalos.Binary.ExternalWordSignatures
open private decodePhysicalLanes_not_runtime from FirTalos.Binary.LinkerFixedWidth
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker
open private hostReply meaning from FirTalos.Binary.JointFloat

/-! ## 1. PureFloatExt & Name Hygiene -/

private theorem pure_of_op (op : FloatPrimitives.Op) : PureFloatExt op.entry.name := by
  apply Array.contains_iff_mem.mpr
  apply List.mem_toArray.mpr
  exact List.mem_map.mpr ⟨op, List.mem_of_find?_eq_some (FloatPrimitives.find_entry op), rfl⟩

private theorem emitted_of_op (op : FloatPrimitives.Op) :
    emittedFloatHelper op.entry.name = some (ResidentFloat.helper op) := by
  simp [emittedFloatHelper, FloatPrimitives.find_entry]

private theorem not_flat_of_pure {n : Name} (h : PureFloatExt n) :
    ¬ FirTalos.Binary.ExternalNames.Flat n := by
  have hAll : (pureFloatDecls.all fun d =>
      match d with
      | .str .anonymous _ => false
      | _ => true) = true := by decide +kernel
  have hAt := Array.all_eq_true_iff_forall_mem.mp hAll n (Array.contains_iff_mem.mp h)
  rintro ⟨s, rfl⟩
  cases hAt

/-! ## 2. Import ABI Agreement from `JointFloat.Typed` -/

private def FloatImportMatches (src : Fir.Wasm.Module) (decl : Name)
    (helper : Fir.Wasm.Function) : Prop :=
  ∀ imp ∈ src.imports, imp.key = .external decl →
    imp.signature.params = helper.params.map (·.2) ∧
    imp.signature.results = helper.results ∧
    ∀ types, imp.externalTypes? = some types → types.isPanicCore = false

private theorem helper_scalar_signature (op : FloatPrimitives.Op) :
    ∃ (ts : List ScalarType) (r : ScalarType),
      (ResidentFloat.helper op).params.toList.map (fun p => some p.2) = ts.map kind ∧
      (ResidentFloat.helper op).results.toList.map some = [kind r] := by
  have eq := (ResidentFloat.helper_spec op).2
  unfold ResidentFloat.expectedSignature? at eq
  rw [FloatPrimitives.find_entry] at eq
  have sigEq : ResidentFloat.floatSignature op.entry.meaning =
      { params := (ResidentFloat.helper op).params.map (·.2),
        results := (ResidentFloat.helper op).results } := by
    cases op <;> exact Option.some.inj eq
  have hP : (ResidentFloat.helper op).params.toList.map (fun p => some p.2) =
      (ResidentFloat.floatSignature op.entry.meaning).params.toList.map some := by
    have hp := congrArg (fun s : Fir.Wasm.Signature => s.params.toList.map some) sigEq.symm
    simpa [List.map_map, Function.comp_def] using hp
  have hR : (ResidentFloat.helper op).results.toList.map some =
      (ResidentFloat.floatSignature op.entry.meaning).results.toList.map some :=
    congrArg (fun s : Fir.Wasm.Signature => s.results.toList.map some) sigEq.symm
  cases op <;>
    simp only [FloatPrimitives.Op.entry, ResidentFloat.floatSignature, List.map_cons, List.map_nil] at hP hR
  all_goals first
    | exact ⟨[.uint64], .float, hP, hR⟩
    | exact ⟨[.float, .float], .float, hP, hR⟩
    | exact ⟨[.float], .float, hP, hR⟩
    | exact ⟨[.float, .float], .uint8, hP, hR⟩
    | exact ⟨[.float], .uint64, hP, hR⟩

private theorem typed_matchesImport {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (op : FloatPrimitives.Op) (t : Typed mod op) :
    FloatImportMatches art.source op.entry.name (ResidentFloat.helper op) := by
  obtain ⟨d, attr, found, ext, notPanic, declarationSig⟩ := t
  obtain ⟨ts, r, helperParams, helperResults⟩ := helper_scalar_signature op
  have sourceTypes : d.params.toList.map (fun p => ImpureType.ofExpr? p.type) =
      ts.map (fun t => some (.scalar t)) :=
    tags_eq (declarationSig.1.trans helperParams)
  have returnType : ImpureType.ofExpr? d.type = some (.scalar r) :=
    tag_eq (List.cons.inj (declarationSig.2.trans helperResults)).1
  intro imp impMem key
  obtain ⟨d', attr', found', ext', imported⟩ :=
    sourceExternal_of_key accepted compiled impMem key
  have declEq : d' = d := Option.some.inj (found'.symm.trans found)
  subst d'
  have attrEq : attr' = attr := by injection ext'.symm.trans ext
  have dName : d.name = op.entry.name := by
    simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
  let types : ExternalTypes := { params := d.params.map (·.type), result := d.type }
  cases signatureResult : types.signature with
  | error err =>
      simp [Fir.Wasm.externalImport, types, signatureResult] at imported
  | ok signature =>
      let metadata : ExternalTypes := { types with isPanicCore := Spec.isPanicCore d.name attr' }
      let expected : Fir.Wasm.Import := {
        key := .external d.name
        moduleName := "lean.extern"
        itemName := Fir.Wasm.Symbol.spelling d.name
        signature := signature
        externalTypes? := some metadata }
      have fieldsEq : expected = imp := by
        simpa [expected, metadata, Fir.Wasm.externalImport, types, signatureResult, ext']
          using imported
      have signatureEq : signature = imp.signature := by
        simpa using congrArg (fun i : Fir.Wasm.Import => i.signature) fieldsEq
      have metadataEq : imp.externalTypes? = some { types with
          isPanicCore := Spec.isPanicCore d.name attr' } := by
        simpa using congrArg (fun i : Fir.Wasm.Import => i.externalTypes?) fieldsEq.symm
      have panic : Spec.isPanicCore d.name attr' = false := by
        rw [dName, attrEq]; exact notPanic
      have rowSignature :
          ({ params := d.params.toList.toArray.map (·.type), result := d.type,
              isPanicCore := Spec.isPanicCore d.name attr' } : ExternalTypes).signature =
            .ok imp.signature := by
        have initial : types.signature = .ok imp.signature :=
          signatureResult.trans (congrArg Except.ok signatureEq)
        simpa [ExternalTypes.signature, types, Array.toArray_toList] using initial
      obtain ⟨sourceParamAt, sourceParamSize, resultKinds⟩ :=
        externalTypes_signature_params_list (ps := d.params.toList)
          (resExpr := d.type) (isPanic := Spec.isPanicCore d.name attr')
          (sig := imp.signature) rowSignature
      have sourceSize : d.params.size = (ResidentFloat.helper op).params.size := by
        have lengthEq := congrArg List.length declarationSig.1
        simpa using lengthEq
      have importSize : imp.signature.params.size = d.params.size := by
        simpa using sourceParamSize
      have paramsEq : imp.signature.params = (ResidentFloat.helper op).params.map (·.2) := by
        apply Array.ext
        · simpa [sourceSize] using importSize
        · intro i hImport hHelper
          have hSource : i < d.params.size := by rw [← importSize]; exact hImport
          have hFunction : i < (ResidentFloat.helper op).params.size := by simpa using hHelper
          let p := d.params[i]
          let q := (ResidentFloat.helper op).params[i]
          have pAt : d.params.toList[i]? = some p := by simp [p, Array.getElem?_eq_getElem hSource]
          have qAt : (ResidentFloat.helper op).params.toList[i]? = some q := by
            simp [q, Array.getElem?_eq_getElem hFunction]
          have sourceAt := congrArg (fun xs : List (Option ImpureType) => xs[i]?) sourceTypes
          cases tAt : ts[i]? with
          | none => simp [List.getElem?_map, pAt, tAt] at sourceAt
          | some t =>
              have typeEq : ImpureType.ofExpr? p.type = some (.scalar t) := by
                have nested : some (ImpureType.ofExpr? p.type) = some (some (.scalar t)) := by
                  simpa [List.getElem?_map, pAt, tAt] using sourceAt
                injection nested with typeEq
              have importedAt := sourceParamAt i p (.scalar t) pAt typeEq
              have helperAt := congrArg (fun xs : List (Option AbiKind) => xs[i]?) helperParams
              have scalarKind : ∃ k, kind t = some k := by cases t <;> exact ⟨_, rfl⟩
              obtain ⟨k, scalarKind⟩ := scalarKind
              have helperValue : q.2 = k := by
                have nested : some (some q.2) = some (some k) := by
                  simpa [List.getElem?_map, qAt, tAt, scalarKind] using helperAt
                injection nested with nested'
                injection nested' with helperValue
              have abiEq : impureTypeToAbiKind? (.scalar t) = some k := by
                simpa [kind] using scalarKind
              have importedAt' : imp.signature.params[i]? = some k := by
                simpa [abiEq] using importedAt
              have importedValue : imp.signature.params[i] = k := by
                have nested : some imp.signature.params[i] = some k := by
                  simpa only [Array.getElem?_eq_getElem hImport] using importedAt'
                exact Option.some.inj nested
              simpa [Array.getElem_map, q] using importedValue.trans helperValue.symm
      have resultKindEq := Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type (.scalar r) returnType
      have resultKindSome : ∃ k, kind r = some k := by cases r <;> exact ⟨_, rfl⟩
      obtain ⟨resultAbi, resultKindSome⟩ := resultKindSome
      have resultAbiEq : impureTypeToAbiKind? (.scalar r) = some resultAbi := by
        simpa [kind] using resultKindSome
      have resultArray : Fir.Wasm.resultKinds d.type = .ok #[resultAbi] := by
        unfold Fir.Wasm.resultKinds
        rw [resultKindEq, resultAbiEq]
        rfl
      have importResults : imp.signature.results = #[resultAbi] := by
        have same := resultArray.symm.trans resultKinds
        exact (Except.ok.inj same).symm
      have helperResultArray : (ResidentFloat.helper op).results = #[resultAbi] := by
        have helperResults' : (ResidentFloat.helper op).results.toList.map some = [some resultAbi] := by
          simpa [resultKindSome] using helperResults
        apply Array.ext
        · have lengthEq := congrArg List.length helperResults
          simpa using lengthEq
        · intro i hFunction hSingle
          have iZero : i = 0 := by simpa using hSingle
          subst i
          have helperAt := congrArg (fun xs : List (Option AbiKind) => xs[0]?) helperResults'
          have helperListValue : (ResidentFloat.helper op).results.toList[0]? = some resultAbi := by
            have nested : some (some (ResidentFloat.helper op).results.toList[0]?) = some (some resultAbi) := by
              simpa [List.getElem?_map] using helperAt
            injection nested with nested'
            injection nested' with helperListValue
          have helperValue : (ResidentFloat.helper op).results[0]? = some resultAbi := by
            simpa using helperListValue
          rw [Array.getElem?_eq_getElem hFunction] at helperValue
          exact Option.some.inj helperValue
      refine ⟨paramsEq, importResults.trans helperResultArray.symm, ?_⟩
      intro importedTypes selected
      rw [metadataEq] at selected
      cases selected
      simp [panic]

/-! ## 3. Host Silence, `ReadFault`, and `ScalarHelperOperation` -/

private theorem typedTarget_float_not_exhausted {mod : Spec.Module} {entry : Name}
    (p : ProgramFacts mod entry) (tables : ClosureTables) (op : FloatPrimitives.Op)
    (t : Typed mod op) (args : Array ConcreteValue) (mem : MemoryState) (world : Nat)
    (wit : ExhaustionWitness) :
    typedTarget mod tables (tableHost mod) op.entry.name args mem world ≠ .exhausted wit := by
  unfold typedTarget
  by_cases here : TypedCall mod tables op.entry.name args mem
  · rw [ite_eq_left here]
    obtain ⟨q, h, am, eq, wf, _, live, _, mrel, vals⟩ := here
    obtain ⟨_, _, _, reply⟩ := answers p op t eq.symm wf
    have hOk := hostReply p op t eq.symm wf live mrel vals (reply h world)
    rw [eq, hOk]
    intro hC; cases hC
  · rw [ite_eq_right here]
    intro hC; cases hC

private theorem typedTarget_float_observe_none {mod : Spec.Module} {entry : Name}
    (p : ProgramFacts mod entry) (tables : ClosureTables) (op : FloatPrimitives.Op)
    (t : Typed mod op) {q : ConcreteExternalRequest} {hp : MemoryState} {w w' : Nat}
    {val : LaneValue} (hName : q.name = op.entry.name) (hNP : q.isPanicCore = false) :
    hostedServices.observe (typedTarget mod tables (tableHost mod)) (q.event hp w val w') = none := by
  unfold hostedServices
  simp only [ConcreteExternalRequest.event, hNP, Bool.false_eq_true, ↓reduceIte, hName]
  unfold typedTarget
  by_cases here : TypedCall mod tables op.entry.name (q.args.map ConcreteValue.ofLaneValue) hp
  · rw [ite_eq_left here]
    obtain ⟨req, h, am, eq, wf, _, live, _, mrel, vals⟩ := here
    obtain ⟨_, _, _, reply⟩ := answers p op t eq.symm wf
    have hOk := hostReply p op t eq.symm wf live mrel vals (reply h w)
    rw [eq, hOk]
  · rw [ite_eq_right here]

private theorem hostedServices_typedTarget_float_follows {mod : Spec.Module} {entry : Name}
    (p : ProgramFacts mod entry) (tables : ClosureTables) (op : FloatPrimitives.Op)
    (t : Typed mod op) :
    FloatFollows (hostedServices.externals (typedTarget mod tables (tableHost mod))) op.entry.name := by
  intro q rt a hName hNP hCall
  unfold hostedServices at hCall
  simp only [hNP, Bool.false_eq_true, ↓reduceIte] at hCall
  exact follows p tables op t (agrees_all op) hName hNP hCall

private theorem hostedServices_typedTarget_float_readFault {mod : Spec.Module} {entry : Name}
    {start g : Nat} {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    {extOp : ExternalOperation} {kind : AbiKind}
    (p : ProgramFacts mod entry) (tables : ClosureTables) (op : FloatPrimitives.Op)
    (t : Typed mod op)
    (store : ScalarStore (typedTarget mod tables (tableHost mod)) start g R ends)
    (hName : extOp.name = op.entry.name) (hNP : extOp.isPanicCore = false) :
    ReadFault R ends (externalFn extOp kind) := by
  intro a b args a' msg rel hTrap endAt
  have hExt := store.pinned rel
  have hEx := store.exhausted _ endAt
  simp only [externalFn, externalStep] at hTrap
  cases hLanes : decodePhysicalLanes 0 extOp.signature.params.toList args with
  | error e =>
    rw [hLanes] at hTrap
    cases hTrap
    rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩
    · simp only [Option.some.injEq] at hEq
      exact decodePhysicalLanes_not_runtime _ hLanes hEq
    · simp only [Option.some.injEq] at hEq
      exact decodePhysicalLanes_not_runtime _ hLanes hEq
  | ok lanes =>
    rw [hLanes] at hTrap
    dsimp only at hTrap
    unfold ConcreteExternalImpl.invoke at hTrap
    cases hCall : a.host.externals.call (concreteExternalRequest extOp kind lanes.toArray) a.host.runtime with
    | error e =>
      rw [hCall] at hTrap
      cases hTrap
      rw [hExt] at hCall
      have hPC : (concreteExternalRequest extOp kind lanes.toArray).isPanicCore = false := hNP
      simp only [hostedServices, hPC, Bool.false_eq_true, ↓reduceIte] at hCall
      cases hRep : ExternalOracleReply (typedTarget mod tables (tableHost mod))
          (concreteExternalRequest extOp kind lanes.toArray) a.host.runtime with
      | ok _ _ _ _ => rw [hRep] at hCall; cases hCall
      | refuse r =>
        rw [hRep] at hCall; cases hCall
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp [ConcreteError.toTrap] at hEq
      | panic m =>
        rw [hRep] at hCall; cases hCall
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp [ConcreteError.toTrap] at hEq
      | exhausted wit =>
        have hReqName : (concreteExternalRequest extOp kind lanes.toArray).name = op.entry.name := hName
        have hBad : typedTarget mod tables (tableHost mod) op.entry.name
            ((concreteExternalRequest extOp kind lanes.toArray).args.map ConcreteValue.ofLaneValue)
            a.host.runtime.heap a.host.runtime.world = .exhausted wit := by
          simpa [ExternalOracleReply, hReqName] using hRep
        exact typedTarget_float_not_exhausted p tables op t _ _ _ wit hBad
    | ok resp =>
      rw [hCall] at hTrap
      simp only [bind, Except.bind, pure, Except.pure] at hTrap
      split at hTrap
      · cases hTrap
      · cases hTrap
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp at hEq

private theorem float_helper_operation {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {mod : Spec.Module} {entry : Name} {l : Nat}
    {rows} {decoded : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    {i : Nat} {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {nMod : Wasm.Module} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape}
    (p : ProgramFacts mod entry) (tables : ClosureTables)
    (op : FloatPrimitives.Op) (t : Typed mod op)
    (hImp : FloatImportMatches art.source op.entry.name (ResidentFloat.helper op))
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rows decoded)
    (same : hosted.symbolic = art.source)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (orig : hosted.symbolic.imports[l]? = some srcImp)
    (impAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (key : srcImp.key = .external op.entry.name)
    (sameFn : Same (ResidentFloat.helper op) actual)
    (adapt : FirTalos.function art.linked actual = .ok adapted)
    (func : (translated art.linked rows).funcs[i]? = some adapted)
    (store : HelperStore (typedTarget mod tables (tableHost mod)) nMod start
      g dispatch descriptors R view full ends) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view cut ends
      z l [.call i] := by
  have hPure : PureFloatExt op.entry.name := pure_of_op op
  have hf : emittedFloatHelper op.entry.name = some (ResidentFloat.helper op) := emitted_of_op op
  have hSrcMem : srcImp ∈ art.source.imports := same ▸ Array.mem_of_getElem? orig
  obtain ⟨hParams, hResults, hNotPanicOf⟩ := hImp srcImp hSrcMem key
  obtain ⟨types, rKind?, host, hExtTypes, hResEq, _, hHostAt, hHostFn⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at resolved orig key
  have hResSize : (ResidentFloat.helper op).results.size = 1 :=
    emittedFloatHelper_results_size hPure hf
  cases rKind? with
  | none =>
    rw [hResults] at hResEq
    have hSz := congrArg Array.size hResEq
    simp [hResSize] at hSz
  | some rKind =>
    have hNP : types.isPanicCore = false := hNotPanicOf types hExtTypes
    have hEnvAt : hosts.env.funcs[l]? = some (externalFn {
        name := op.entry.name
        paramTypes := types.params
        resultType := types.result
        signature := srcImp.signature
        isPanicCore := types.isPanicCore } rKind) := by
      simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hHostAt, hHostFn]
    have hImpDecl : imp = FirTalos.importDecl srcImp := by
      have hRowsImp := (Linker.rows hosted.adaptedFromSource).imports
      rw [hRowsImp, List.getElem?_map, Array.getElem?_toList, orig] at impAt
      exact (Option.some.inj impAt).symm
    have hImpResLen : imp.results.length = 1 := by
      rw [hImpDecl]
      simp [FirTalos.importDecl, hResults, hResSize]
    exact operation_float
      (op := { name := op.entry.name, paramTypes := types.params, resultType := types.result,
               signature := srcImp.signature, isPanicCore := types.isPanicCore })
      (kind := rKind) hPure hNP hf sameFn hParams
      (fun rel => by
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.allocating.store rel).memory
        have hBase : 0 < heapBase := by decide
        have hPos : 0 < _ := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hBase store.allocating.startBase)
          (store.allocating.startLe rel)
        have hIn := (store.allocating.frontier rel).cursorInBounds
        have hLe : _ ≤ tMem.memory.size := hMir.size
        have hSz : tMem.memory.size = _ * wasmPageBytes := hMemRel.size_eq
        have hPage : wasmPageBytes = 65536 := rfl
        rw [hPage] at hSz
        omega)
      (fun {_ _ q _} hName hNP' hHeap hWorld rel =>
        store.scalar.response rel hHeap hWorld
          (typedTarget_float_observe_none p tables op t hName hNP'))
      (fun rel =>
        store.pinned rel ▸ hostedServices_typedTarget_float_follows p tables op t)
      (hostedServices_typedTarget_float_readFault p tables op t store.scalar rfl hNP)
      (by simp [FirTalos.Binary.CompiledTransport.translated, d.closed])
      (FirTalos.ExecSteps.functions_fit d.translated)
      adapt func impAt hImpResLen hEnvAt

/-! ## 4. Complete Float `HelperEntry` (`tableHost` and `tableHostIn`) -/

/-- All 16 registered `FloatPrimitives.Op` declarations as a single unconditional
`HelperEntry tablePrimitives tableHost`. -/
noncomputable def entry : HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ Covers (fun _ => True) m n
  owns t := ∃ n, t = .declaration n ∧ PureFloatExt n
  owned := fun ⟨n, eq, op, name, _, _⟩ => ⟨n, eq, name ▸ pure_of_op op⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ PureFloatExt n ∧ FloatInstallMaker n f ∧
    p = [.call (.declaration f.name)] ∧ fs = [f]
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names := by rintro m n ⟨_, eq, op, name, _, _⟩; cases eq; exact not_flat_of_pure (name ▸ pure_of_op op)
  ordinary := by
    rintro m n d attr ⟨_, eq, op, name, _, d', attr', found', ext', ok, _⟩ found ext
    cases eq; subst name
    cases Option.some.inj (found'.symm.trans found)
    cases ext'.symm.trans ext
    exact ok
  free := by
    rintro _ _ _ _ ⟨n, f, _, h, made, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact emittedFloatHelper_free h made.2
  falls := by
    rintro _ _ _ _ ⟨n, f, _, _, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact (served (fun _ => True)).total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact (served (fun _ => True)).related p t }
  installed := .of_steps (fun _ _ _ => True) (fun _ _ _ => True) (fun _ => .any) (fun _ => .any)
    (start := fun _ _ _ => ⟨trivial, trivial⟩)
    (step := by
      rintro source _ ⟨n, rfl, h⟩ s nc light ss m out _ run
      exact (StepAt.of_installs (float_installs_all s nc light h) run).imp
        fun p fs ⟨f, made, call, eq⟩ => ⟨n, f, rfl, h, made, call, eq⟩)
    (finish := by
      rintro source t p fs x _ ⟨n, g, _, _, _, _, rfl⟩ _ there
      exact there g rfl)
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, op, name, _, typed⟩ := covered
    subst name
    have key : row.key = .external op.entry.name := by
      have eq : targetOf art.source row = .declaration op.entry.name := eq
      unfold targetOf at eq
      split at eq
      · next k => cases eq; exact k
      · cases eq
    have teq : t = .declaration op.entry.name := eq
    rw [teq] at made
    obtain ⟨_, f, e, hPure, isF, call, rfl⟩ := made
    cases e
    have hEqF : f = ResidentFloat.helper op := Option.some.inj (isF.2.symm.trans (emitted_of_op op))
    subst hEqF
    obtain ⟨_, _, hostRow, _, _, _, hostAt, _⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
    have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
      simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
    refine mode.lift at_ hostAt ?_
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨_, there, move⟩ := moved (ResidentFloat.helper op) (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move (emittedFloatHelper_still hPure isF.2)) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    have hImp := typed_matchesImport site.program.accepted site.compiled op typed
    have hSeenImp : FloatImportMatches (seen art hosted).source op.entry.name (ResidentFloat.helper op) := by
      intro imp' mem' key'
      have mem'' : imp' ∈ art.source.imports := by
        have : (seen art hosted).source.imports = art.source.imports := site.imports.same
        rw [this] at mem'
        exact mem'
      exact hImp imp' mem'' key'
    exact float_helper_operation (art := seen art hosted) (hosted := hosted) (l := l)
      site.program tables op typed hSeenImp site.bytes rfl site.resolved orig at_ key same adapt func store

/-- **Complete 16-op Float family lifted to `tableHostIn`**, ready to union
directly into `FirTalos.Linking.Joint.All.entry`. -/
noncomputable def released : HelperEntry tablePrimitives tableHostIn :=
  entry.released (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) fun w p ⟨_, eq, op, name, _, t⟩ wf _ _ => by
    cases eq
    obtain ⟨_, _, _, reply⟩ := answers p op t name wf
    rw [meaning op name]
    exact .inr ⟨_, reply _ w⟩

end FirTalos.Linking.Joint.Floats
