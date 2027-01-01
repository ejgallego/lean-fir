module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.TailCall
public import FirTalos.Correctness.Adapter
public import FirTalos.ConcreteResolver
import all Fir.Wasm.Emit.TailCall
import all Fir.Wasm.Validate

/-!
# Static Alignment and Analysis Soundness for Tail-Call Elimination

This module establishes the static facts connecting a validated symbolic FIR
Wasm module `m` and its `Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls`
output `res.module` across Talos adaptation (`FirTalos.adapt`) and concrete
host resolution (`FirTalos.Concrete.resolveHosts`):

1. Module-level preservation of imports, exports, globals, memory, source maps,
   resolved hosts, call indices, and unrewritten function bodies.
2. Exact structural description of rewritten function bodies (`[.loop 0 0 ...]`)
   and adapted `restartInstructions` (`parameterAssignments ++ localInitializations ++ [.br depth]`).
3. Monotonicity and soundness of `analyzeInstructions` (definite assignment and
   `needsInitialization`).
-/

@[expose] public section

open Fir.Wasm.Emit.TailCall (zeroValue)

abbrev tcZeroValue := zeroValue

private theorem tcZeroValue_def (kind : Fir.Wasm.AbiKind) :
    tcZeroValue kind = match kind with
      | .object => [.i32Const .object 0]
      | .tagged => [.i32Const .tagged 0]
      | .tobject => [.i32Const .tobject 0]
      | .erased => [.i32Const .erased 0]
      | .reuseToken => [.i32Const .reuseToken 0]
      | .uint8 => [.i32Const .uint8 0]
      | .uint16 => [.i32Const .uint16 0]
      | .uint32 => [.i32Const .uint32 0]
      | .uint64 => [.i64Const .uint64 0]
      | .usize => [.i32Const .usize 0]
      | .float32 => [.i32Const .uint32 0, .f32ReinterpretI32 .float32]
      | .float => [.f64Const 0] := by
  cases kind <;> rfl

namespace FirTalos.TailCallRefinement

open Lean
open Fir.Wasm
open Fir.Wasm.Emit.TailCall
open FirTalos.Correctness

open private freshLoopLabel_not_contains functionBodyFallsThrough_of_checked labels_bound
  from Fir.Wasm.Emit.TailCall
open Fir.Wasm.Emit.TailCall (boundLabels)
open Fir.Wasm.Emit.TailCall (containsLabel)
open Fir.Wasm.Emit.TailCall (isFunctionLocal)
open Fir.Wasm.Emit.TailCall (parameterAssignments FVarNames functionLocalNames containsFVar
  insertFVar intersectFVars AssignmentFlow AssignmentFlow.fallthrough AssignmentFlow.branches
  AssignmentFlow.needsInitialization mergeAssigned analyzeInstructions analyzeInstruction
  localsNeedingInitialization localInitializations)
open Fir.Wasm.Emit.TailCall (sameFVar)
open Fir.Wasm.Emit.TailCall (functionBodyFallsThrough freshLoopLabel rewriteInstructions
  rewriteInstruction containsDirectSelfTailCall instructionContainsDirectSelfTailCall)

open private declarationNames_nodup from Fir.Wasm.Validate
open Fir.Wasm (checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical)

/-! ### Module-level alignment of `eliminateDirectSelfCalls` -/

theorem eliminateDirectSelfCalls_module_eq
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    (h : eliminateDirectSelfCalls m true = .ok res) :
    validateModule m = .ok () ∧
    validateModule res.module = .ok () ∧
    res.module = { m with functions := m.functions.map fun f => (rewriteFunction f).1 } := by
  have hIn := validateInput_of_eliminateDirectSelfCalls h
  have hOut := validateOutput_of_eliminateDirectSelfCalls h
  refine ⟨hIn, hOut, ?_⟩
  unfold eliminateDirectSelfCalls at h
  simp only [ite_true, hIn, Bind.bind, Except.bind] at h
  generalize hFold :
    m.functions.foldl (init := (#[], 0))
      (fun (functions, count) function =>
        let (function, rewritten) := rewriteFunction function
        (functions.push function, count + rewritten)) = folded at h
  have hFns : folded.1 = m.functions.map fun f => (rewriteFunction f).1 := by
    rw [← hFold]
    exact rewriteFold m.functions
  cases hVal : validateModule { m with functions := folded.1 } with
  | error err => simp [hVal] at h
  | ok u =>
    simp only [hVal, pure, Except.pure, Except.ok.injEq] at h
    cases h
    simp [hFns]

theorem resolveHostsIn_eliminateDirectSelfCalls (reuse : FirTalos.Concrete.Hosting)
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    (h : eliminateDirectSelfCalls m true = .ok res) :
    FirTalos.Concrete.resolveHostsIn reuse res.module = FirTalos.Concrete.resolveHostsIn reuse m := by
  obtain ⟨hIn, hOut, hMod⟩ := eliminateDirectSelfCalls_module_eq h
  unfold FirTalos.Concrete.resolveHostsIn
  rw [hIn, hOut, hMod]

theorem resolveHosts_eliminateDirectSelfCalls
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    (h : eliminateDirectSelfCalls m true = .ok res) :
    FirTalos.Concrete.resolveHosts res.module = FirTalos.Concrete.resolveHosts m :=
  resolveHostsIn_eliminateDirectSelfCalls .frontier h

theorem findIdx_map_eq {α β : Type} (xs : Array α) (g : α → β) (p : β → Bool) (q : α → Bool)
    (hpq : ∀ x, p (g x) = q x) :
    (xs.map g).findIdx? p = xs.findIdx? q := by
  rw [Array.findIdx?, Array.findIdx?]
  have hLoop : ∀ (i : Nat),
      Array.findIdx?.loop p (xs.map g) i = Array.findIdx?.loop q xs i := by
    intro i
    induction hDiff : xs.size - i generalizing i with
    | zero =>
      unfold Array.findIdx?.loop
      have hGe : ¬ i < xs.size := by omega
      simp [Array.size_map, hGe]
    | succ d ih =>
      have hlt : i < xs.size := by omega
      unfold Array.findIdx?.loop
      simp only [Array.size_map, hlt, ↓reduceDIte, Array.getElem_map, hpq]
      split
      · rfl
      · exact ih (i + 1) (by omega)
  exact hLoop 0

theorem findFunctionTarget_rewriteModule (m : Fir.Wasm.Module) (name : Name) :
    findFunctionTarget? { m with functions := m.functions.map fun f => (rewriteFunction f).1 } name =
      findFunctionTarget? m name := by
  unfold findFunctionTarget?
  congr 1
  exact findIdx_map_eq m.functions (fun f => (rewriteFunction f).1) (·.name == name) (·.name == name)
    (fun f => by simp [(rewriteFunction_preservesHeader f).1])

theorem callIndex_rewriteModule (m : Fir.Wasm.Module) (target : CallTarget) :
    callIndex? { m with functions := m.functions.map fun f => (rewriteFunction f).1 } target =
      callIndex? m target := by
  cases target with
  | runtime op => rfl
  | declaration name =>
    simp only [callIndex?, findImportTarget?, findFunctionTarget_rewriteModule]

theorem callIndex_eliminateDirectSelfCalls
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    (h : eliminateDirectSelfCalls m true = .ok res) (target : CallTarget) :
    callIndex? res.module target = callIndex? m target := by
  obtain ⟨_, _, hMod⟩ := eliminateDirectSelfCalls_module_eq h
  rw [hMod]
  exact callIndex_rewriteModule m target

/-! ### Adaptation invariance under header-preserving function rewrites -/

mutual

theorem instruction_eq_of_same_tables
    {m₁ m₂ : Fir.Wasm.Module} {f₁ f₂ : Fir.Wasm.Function}
    (hCall : ∀ t, callIndex? m₁ t = callIndex? m₂ t)
    (hParams : f₁.params = f₂.params) (hLocals : f₁.locals = f₂.locals)
    (labels : LabelContext) (op : Fir.Wasm.Instruction) :
    FirTalos.instruction m₁ f₁ labels op = FirTalos.instruction m₂ f₂ labels op := by
  cases op with
  | block label body =>
    simp only [FirTalos.instruction,
      instructions_eq_of_same_tables hCall hParams hLocals (some label :: labels) body]
  | loop label body =>
    simp only [FirTalos.instruction,
      instructions_eq_of_same_tables hCall hParams hLocals (some label :: labels) body]
  | ifElse thenBody elseBody =>
    simp only [FirTalos.instruction,
      instructions_eq_of_same_tables hCall hParams hLocals (none :: labels) thenBody,
      instructions_eq_of_same_tables hCall hParams hLocals (none :: labels) elseBody]
  | localGet _ | localGetObject _ | localSet _ =>
    simp only [FirTalos.instruction, hParams, hLocals]
  | call target =>
    simp only [FirTalos.instruction, hCall target]
  | _ => simp only [FirTalos.instruction]
termination_by sizeOf op
decreasing_by all_goals (simp_wf; first | done | omega)

theorem instructions_eq_of_same_tables
    {m₁ m₂ : Fir.Wasm.Module} {f₁ f₂ : Fir.Wasm.Function}
    (hCall : ∀ t, callIndex? m₁ t = callIndex? m₂ t)
    (hParams : f₁.params = f₂.params) (hLocals : f₁.locals = f₂.locals)
    (labels : LabelContext) (ops : List Fir.Wasm.Instruction) :
    FirTalos.instructions m₁ f₁ labels ops = FirTalos.instructions m₂ f₂ labels ops := by
  cases ops with
  | nil => simp only [FirTalos.instructions]
  | cons op rest =>
    simp only [FirTalos.instructions,
      instruction_eq_of_same_tables hCall hParams hLocals labels op,
      instructions_eq_of_same_tables hCall hParams hLocals labels rest]
termination_by sizeOf ops
decreasing_by all_goals (simp_wf; first | done | omega)

end

/-! ### `checkInstructions` invariance for unindexed contexts (used by `functionTerminal`) -/

mutual

private theorem checkInstruction_eq_of_same_module_tables
    {m₁ m₂ : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (hSig : ∀ t, m₁.callSignature? t = m₂.callSignature? t)
    (hGlobals : m₁.globalKinds = m₂.globalKinds)
    (hMem : m₁.memory = m₂.memory)
    (locals : LocalKinds) (labels : List LabelTarget)
    (stack? : Option OperandStack) (op : Fir.Wasm.Instruction) :
    checkInstruction { module := m₁, function := f, locals, labels } stack? op =
      checkInstruction { module := m₂, function := f, locals, labels } stack? op := by
  cases op with
  | block label body =>
    simp only [checkInstruction,
      checkInstructions_eq_of_same_module_tables hSig hGlobals hMem locals
        ({ fvarId := label, stack? } :: labels) stack? body]
  | loop label body =>
    simp only [checkInstruction,
      checkInstructions_eq_of_same_module_tables hSig hGlobals hMem locals
        ({ fvarId := label, stack? } :: labels) stack? body]
  | ifElse thenBody elseBody =>
    simp only [checkInstruction]
    congr 1
    funext branchInput
    rw [checkInstructions_eq_of_same_module_tables hSig hGlobals hMem locals labels branchInput thenBody,
      checkInstructions_eq_of_same_module_tables hSig hGlobals hMem locals labels branchInput elseBody]
  | call target =>
    simp only [checkInstruction, CheckContext.callSignature?, hSig target]
  | globalGet _ _ | globalSet _ _ =>
    simp only [checkInstruction, CheckContext.globalKinds, hGlobals]
  | i32Store8 _ _ | i32Store16 _ _ | i32Store _ _
  | i64Store8 _ _ | i64Store16 _ _ | i64Store32 _ _ | i64Store _ _
  | f32Store _ | f64Store _
  | memorySize | memoryGrow
  | i32Load _ _ | i32Load8S _ _ | i32Load8U _ _ | i32Load16S _ _ | i32Load16U _ _
  | i64Load _ _ | i64Load8S _ _ | i64Load8U _ _ | i64Load16S _ _ | i64Load16U _ _
  | i64Load32S _ _ | i64Load32U _ _ | f32Load _ | f64Load _ =>
    simp only [checkInstruction, checkLoadPhysical, checkStorePhysical, hMem]
  | _ => simp only [checkInstruction, checkUnaryPhysical, checkBinaryPhysical,
      CheckContext.localKind?, CheckContext.findLabel?]
termination_by sizeOf op
decreasing_by all_goals (simp_wf; first | done | omega)

private theorem checkInstructions_eq_of_same_module_tables
    {m₁ m₂ : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (hSig : ∀ t, m₁.callSignature? t = m₂.callSignature? t)
    (hGlobals : m₁.globalKinds = m₂.globalKinds)
    (hMem : m₁.memory = m₂.memory)
    (locals : LocalKinds) (labels : List LabelTarget)
    (stack? : Option OperandStack) (ops : List Fir.Wasm.Instruction) :
    checkInstructions { module := m₁, function := f, locals, labels } stack? ops =
      checkInstructions { module := m₂, function := f, locals, labels } stack? ops := by
  cases ops with
  | nil => rfl
  | cons op rest =>
    rw [checkInstructions_cons, checkInstructions_cons]
    rw [checkInstruction_eq_of_same_module_tables hSig hGlobals hMem locals labels stack? op]
    cases checkInstruction { module := m₂, function := f, locals, labels } stack? op with
    | error _ => rfl
    | ok flow =>
      simp only [Bind.bind, Except.bind]
      rw [checkInstructions_eq_of_same_module_tables hSig hGlobals hMem locals labels flow.fallthrough rest]
termination_by sizeOf ops
decreasing_by all_goals (simp_wf; first | done | omega)

end

theorem functionTerminal_rewriteModule (m : Fir.Wasm.Module) (f : Fir.Wasm.Function) :
    functionTerminal { m with functions := m.functions.map fun g => (rewriteFunction g).1 } f =
      functionTerminal m f := by
  unfold functionTerminal
  have hSig : ∀ t,
      ({ m with functions := m.functions.map fun g => (rewriteFunction g).1 }).callSignature? t =
        m.callSignature? t := rewriteFunctions_preservesCallSignature m
  have hGlob :
      ({ m with functions := m.functions.map fun g => (rewriteFunction g).1 }).globalKinds =
        m.globalKinds := by
    simp only [Module.globalKinds, rewriteFunctions_preservesCacheGlobalKinds]
  have hCheck := checkInstructions_eq_of_same_module_tables (f := f) hSig hGlob rfl
    (f.params ++ f.locals).toList [] (some []) f.body
  dsimp only
  rw [hCheck]

theorem function_rewriteModule_unchanged
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    (h : eliminateDirectSelfCalls m true = .ok res)
    (f : Fir.Wasm.Function) :
    FirTalos.function res.module f = FirTalos.function m f := by
  obtain ⟨_, _, hMod⟩ := eliminateDirectSelfCalls_module_eq h
  unfold FirTalos.function
  rw [instructions_eq_of_same_tables (callIndex_eliminateDirectSelfCalls h) rfl rfl [] f.body]
  rw [hMod, functionTerminal_rewriteModule]

/-! ### `list_mapM` indexing helper -/

private theorem list_mapM_length {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst ys; rfl
  | cons x rest ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, Bind.bind, Except.bind] at h
    | ok y =>
      cases hrest : rest.mapM f with
      | error e => simp [hx, hrest, Bind.bind, Except.bind] at h
      | ok yrest =>
        simp only [hx, hrest, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst ys
        simp [ih hrest]

private theorem list_mapM_getElem? {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {i : Nat} {x : α} (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons a rest ih =>
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => simp [ha, Bind.bind, Except.bind] at h
    | ok b =>
      cases hrest : rest.mapM f with
      | error e => simp [ha, hrest, Bind.bind, Except.bind] at h
      | ok brest =>
        simp only [ha, hrest, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst ys
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst x
          exact ⟨b, rfl, ha⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hx ⊢
          exact ih hrest hx

/-! ### Theorem 1: Static adaptation & header/import/index alignment -/

/-- Full static alignment between `adapt m spell` and `adapt res.module spell`
when `eliminateDirectSelfCalls m true = .ok res`. -/
structure AdaptedTailCallAlignment
    (m : Fir.Wasm.Module) (res : Fir.Wasm.Emit.TailCall.Result)
    (pre post : AdaptedModule) : Prop where
  inputValid : validateModule m = .ok ()
  outputValid : validateModule res.module = .ok ()
  importsEq : pre.wasmModule.imports = post.wasmModule.imports
  exportsEq : pre.wasmModule.exports = post.wasmModule.exports
  globalsEq : pre.wasmModule.globals = post.wasmModule.globals
  memoryEq : pre.wasmModule.memory = post.wasmModule.memory
  memoryExportsEq : pre.wasmModule.memoryExports = post.wasmModule.memoryExports
  modulePatchEq : post.wasmModule = { pre.wasmModule with funcs := post.wasmModule.funcs }
  funcsLengthEq : pre.wasmModule.funcs.length = post.wasmModule.funcs.length
  funcsLengthSrc : pre.wasmModule.funcs.length = m.functions.size
  sourceMapEq : pre.sourceMap = post.sourceMap
  resolveHostsEq : FirTalos.Concrete.resolveHosts res.module = FirTalos.Concrete.resolveHosts m
  funcAligned : ∀ (i : Nat) (f : Fir.Wasm.Function),
    m.functions[i]? = some f →
    ∃ fPre fPost,
      pre.wasmModule.funcs[i]? = some fPre ∧
      post.wasmModule.funcs[i]? = some fPost ∧
      fPre.params = fPost.params ∧
      fPre.locals = fPost.locals ∧
      fPre.results = fPost.results ∧
      fPre.params.length = f.params.size ∧
      fPre.locals.length = f.locals.size ∧
      fPre.results.length = f.results.size ∧
      FirTalos.function m f = .ok fPre ∧
      FirTalos.function res.module (rewriteFunction f).1 = .ok fPost ∧
      ((rewriteFunction f = (f, 0) → fPost = fPre) ∧
       (containsDirectSelfTailCall f f.body = false → fPost = fPre) ∧
       (containsDirectSelfTailCall f f.body = true →
         ∃ preBody postBody,
           FirTalos.instructions m f [] f.body = .ok preBody ∧
           FirTalos.instructions m f [some (freshLoopLabel f)]
             (rewriteInstructions f (freshLoopLabel f)
               (restartInstructions f (freshLoopLabel f)) f.body).1 = .ok postBody ∧
           fPre.body = preBody ++ functionTerminal m f ∧
           fPost.body =
             [.loop 0 0 (if functionBodyFallsThrough f then postBody ++ [.ret] else postBody)] ++
               functionTerminal res.module (rewriteFunction f).1))

/-- The exact target module assembled by `adapt` after function translation.
Its validation is deliberately not included. -/
def adaptedWasmLayout (source : Fir.Wasm.Module) (spell : Name → String)
    (functions : List Wasm.Function) : Wasm.Module := {
  funcs := functions
  imports := source.imports.toList.map importDecl
  exports := source.exports.toList.filterMap fun name =>
    (source.functions.findIdx? (·.name == name)).map fun index =>
      { name := spell name, funcIdx := source.imports.size + index : Wasm.Export }
  memory := source.memory.map fun memory =>
    { pagesMin := memory.pagesMin
      pagesMax := memory.pagesMax
      data := source.dataSegments.toList.map dataSegment }
  memoryExports := source.memory.toList.filterMap fun memory =>
    memory.exportName.map fun name => (name, 0)
  globals := globalDecls source
}

def adaptedSourceMap (source : Fir.Wasm.Module) : SourceMap := {
  functionOrigins :=
    source.imports.map (FunctionOrigin.import ·.key) ++
    source.functions.map (FunctionOrigin.definition ·.name)
}

/-- Module layout exposed by translation, independent of whether Talos accepts
its resulting physical module. -/
def AdaptedLayout (source : Fir.Wasm.Module) (spell : Name → String)
    (adapted : AdaptedModule) : Prop :=
  ∃ functions : List Wasm.Function,
    source.functions.toList.mapM (function source) = .ok functions ∧
    adapted.wasmModule = adaptedWasmLayout source spell functions ∧
    adapted.sourceMap = adaptedSourceMap source

private theorem sourceMap_of_adapt {source : Fir.Wasm.Module} {spell : Name → String}
    {adapted : AdaptedModule} (ok : FirTalos.adapt source spell = .ok adapted) :
    adapted.sourceMap = adaptedSourceMap source := by
  unfold FirTalos.adapt at ok
  cases hv : validateModule source <;> simp [hv, Bind.bind, Except.bind] at ok
  cases hf : source.functions.toList.mapM (function source) <;> simp [hf] at ok
  split at ok
  · simp [pure, Except.pure] at ok
    subst adapted
    rfl
  · simp at ok

theorem layout_of_adapt {source : Fir.Wasm.Module} {spell : Name → String}
    {adapted : AdaptedModule} (ok : FirTalos.adapt source spell = .ok adapted) :
    AdaptedLayout source spell adapted := by
  obtain ⟨functions, translated, moduleEq⟩ := adapt_preserves_module_layout ok
  refine ⟨functions, translated, ?_, sourceMap_of_adapt ok⟩
  rw [moduleEq]
  rfl

theorem adapt_eliminateDirectSelfCalls_of_layout
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {spell : Name → String} {pre post : AdaptedModule}
    (hElim : eliminateDirectSelfCalls m true = .ok res)
    (hPreLayout : AdaptedLayout m spell pre)
    (hPostLayout : AdaptedLayout res.module spell post) :
    AdaptedTailCallAlignment m res pre post := by
  obtain ⟨preFns, hPreMap, hPreMod, hPreSourceMap⟩ := hPreLayout
  obtain ⟨postFns, hPostMap, hPostMod, hPostSourceMap⟩ := hPostLayout
  obtain ⟨hIn, hOut, hMod⟩ := eliminateDirectSelfCalls_module_eq hElim
  have hGlobals : globalDecls res.module = globalDecls m := by
    rw [hMod]
    simp only [globalDecls, rewriteFunctions_preservesCacheGlobalKinds]
  have hExports :
      (res.module.exports.toList.filterMap fun name =>
        (res.module.functions.findIdx? (·.name == name)).map fun index =>
          { name := spell name, funcIdx := res.module.imports.size + index : Wasm.Export }) =
      (m.exports.toList.filterMap fun name =>
        (m.functions.findIdx? (·.name == name)).map fun index =>
          { name := spell name, funcIdx := m.imports.size + index : Wasm.Export }) := by
    rw [hMod]
    congr 1
    funext name
    rw [findIdx_map_eq m.functions (fun f => (rewriteFunction f).1) (·.name == name) (·.name == name)
      (fun f => by simp [(rewriteFunction_preservesHeader f).1])]
  have hModPatch : post.wasmModule = { pre.wasmModule with funcs := post.wasmModule.funcs } := by
    rw [hPostMod, hPreMod]
    dsimp only [adaptedWasmLayout]
    rw [hGlobals, hExports, hMod]
  have hPreLen : pre.wasmModule.funcs.length = m.functions.size := by
    rw [hPreMod]
    simpa [adaptedWasmLayout] using list_mapM_length hPreMap
  have hPostLen : post.wasmModule.funcs.length = m.functions.size := by
    rw [hPostMod]
    have hl := list_mapM_length hPostMap
    simpa [adaptedWasmLayout, hMod] using hl
  have hSourceMap : pre.sourceMap = post.sourceMap := by
    rw [hPreSourceMap, hPostSourceMap]
    unfold adaptedSourceMap
    rw [hMod]
    congr 2
    rw [Array.map_map]
    congr 1
    funext f
    simp [(rewriteFunction_preservesHeader f).1]
  refine ⟨hIn, hOut,
    by rw [hModPatch], by rw [hModPatch], by rw [hModPatch],
    by rw [hModPatch], by rw [hModPatch], hModPatch,
    hPreLen.trans hPostLen.symm, hPreLen, hSourceMap,
    resolveHosts_eliminateDirectSelfCalls hElim, ?_⟩
  intro i f hf
  have hfList : m.functions.toList[i]? = some f := by simpa using hf
  obtain ⟨fPre, hfPreAt, hfPreOk⟩ := list_mapM_getElem? hPreMap hfList
  have hfPostList : res.module.functions.toList[i]? = some (rewriteFunction f).1 := by
    rw [hMod]
    simp [Array.toList_map, List.getElem?_map, hfList]
  obtain ⟨fPost, hfPostAt, hfPostOk⟩ := list_mapM_getElem? hPostMap hfPostList
  have hPreSig := function_preserves_signature hfPreOk
  have hPostSig := function_preserves_signature hfPostOk
  have hHdr := rewriteFunction_preservesHeader f
  refine ⟨fPre, fPost, by rw [hPreMod]; exact hfPreAt, by rw [hPostMod]; exact hfPostAt,
    by rw [hPreSig.1, hPostSig.1, hHdr.2.1],
    by rw [hPreSig.2.1, hPostSig.2.1, hHdr.2.2.2],
    by rw [hPreSig.2.2, hPostSig.2.2, hHdr.2.2.1],
    by simp [hPreSig.1],
    by simp [hPreSig.2.1],
    by simp [hPreSig.2.2],
    hfPreOk, hfPostOk, ?_, ?_, ?_⟩
  · intro hUnch
    have hEq1 : (rewriteFunction f).1 = f := congrArg Prod.fst hUnch
    rw [hEq1, function_rewriteModule_unchanged hElim f] at hfPostOk
    exact Except.ok.inj (hfPostOk.symm.trans hfPreOk)
  · intro hNo
    have hEq1 : (rewriteFunction f).1 = f := by simp [rewriteFunction, hNo]
    rw [hEq1, function_rewriteModule_unchanged hElim f] at hfPostOk
    exact Except.ok.inj (hfPostOk.symm.trans hfPreOk)
  · intro hYes
    obtain ⟨preBody, hPreBody, hfPreBody⟩ := function_preserves_body hfPreOk
    obtain ⟨postLoopWasm, hPostLoopWasm, hfPostBody⟩ := function_preserves_body hfPostOk
    have hRewDef : (rewriteFunction f).1 =
        { f with body := [.loop (freshLoopLabel f)
            (if functionBodyFallsThrough f then
              (rewriteInstructions f (freshLoopLabel f)
                (restartInstructions f (freshLoopLabel f)) f.body).1 ++ [.ret]
             else
              (rewriteInstructions f (freshLoopLabel f)
                (restartInstructions f (freshLoopLabel f)) f.body).1)] } := by
      simp [rewriteFunction, hYes]
    rw [instructions_eq_of_same_tables (callIndex_eliminateDirectSelfCalls hElim)
        hHdr.2.1 hHdr.2.2.2 [] _] at hPostLoopWasm
    rw [hRewDef] at hPostLoopWasm
    dsimp only at hPostLoopWasm
    simp only [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind,
      pure, Except.pure] at hPostLoopWasm
    cases hBodyAdapt :
        FirTalos.instructions m f [some (freshLoopLabel f)]
          (if functionBodyFallsThrough f then
            (rewriteInstructions f (freshLoopLabel f)
              (restartInstructions f (freshLoopLabel f)) f.body).1 ++ [.ret]
           else
            (rewriteInstructions f (freshLoopLabel f)
              (restartInstructions f (freshLoopLabel f)) f.body).1) with
    | error err => simp [hBodyAdapt] at hPostLoopWasm
    | ok innerWasm =>
      simp only [hBodyAdapt, Except.ok.injEq] at hPostLoopWasm
      subst postLoopWasm
      cases hFall : functionBodyFallsThrough f with
      | false =>
        simp only [hFall, Bool.false_eq_true, ↓reduceIte] at hBodyAdapt
        exact ⟨preBody, innerWasm, hPreBody, hBodyAdapt, hfPreBody, by simp [hfPostBody]⟩
      | true =>
        simp only [hFall, ↓reduceIte] at hBodyAdapt
        rw [instructions_append] at hBodyAdapt
        cases hCore : FirTalos.instructions m f [some (freshLoopLabel f)]
            (rewriteInstructions f (freshLoopLabel f)
              (restartInstructions f (freshLoopLabel f)) f.body).1 with
        | error err => simp [hCore, Bind.bind, Except.bind] at hBodyAdapt
        | ok postBody =>
          simp only [hCore, FirTalos.instructions, FirTalos.instruction,
            Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hBodyAdapt
          subst innerWasm
          exact ⟨preBody, postBody, hPreBody, rfl, hfPreBody, by simp [hfPostBody]⟩

theorem adapt_eliminateDirectSelfCalls
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {spell : Name → String} {pre post : AdaptedModule}
    (hElim : eliminateDirectSelfCalls m true = .ok res)
    (hPre : FirTalos.adapt m spell = .ok pre)
    (hPost : FirTalos.adapt res.module spell = .ok post) :
    AdaptedTailCallAlignment m res pre post := by
  exact adapt_eliminateDirectSelfCalls_of_layout hElim (layout_of_adapt hPre)
    (layout_of_adapt hPost)

/-! ### Validated module lookup facts: self-calls and unique local slots -/

private theorem array_findIdx?_eq_some_of_nodup {α : Type} (xs : Array α) (f : α → Name)
    (hNodup : (xs.toList.map f).Nodup) {i : Nat} {x : α} (hx : xs[i]? = some x) :
    xs.findIdx? (fun a => f a == f x) = some i := by
  have hi : i < xs.size := (Array.getElem?_eq_some_iff.mp hx).1
  have hEq : xs[i]'hi = x := (Array.getElem?_eq_some_iff.mp hx).2
  have hLoop : ∀ k, k ≤ i →
      Array.findIdx?.loop (fun a => f a == f x) xs k = some i := by
    intro k hki
    induction hDiff : i - k generalizing k with
    | zero =>
      have hkEq : k = i := by omega
      subst hkEq
      unfold Array.findIdx?.loop
      simp [hi, hEq]
    | succ d ih =>
      have hkLt : k < i := by omega
      have hkSize : k < xs.size := Nat.lt_trans hkLt hi
      have hNe : f (xs[k]'hkSize) ≠ f x := by
        intro hSame
        have hPair := List.pairwise_iff_getElem.mp hNodup
        have hkMap : k < (xs.toList.map f).length := by simpa using hkSize
        have hiMap : i < (xs.toList.map f).length := by simpa using hi
        have hNeq := hPair k i hkMap hiMap hkLt
        simp only [List.getElem_map, Array.getElem_toList, hEq] at hNeq
        exact hNeq hSame
      unfold Array.findIdx?.loop
      simp only [hkSize, ↓reduceDIte, beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte]
      exact ih (k + 1) (by omega) (by omega)
  exact hLoop 0 (Nat.zero_le i)

private theorem array_findIdx?_eq_none_of_forall {α : Type} (xs : Array α) (p : α → Bool)
    (hAll : ∀ i (h : i < xs.size), p (xs[i]'h) = false) :
    xs.findIdx? p = none := by
  have hLoop : ∀ k, Array.findIdx?.loop p xs k = none := by
    intro k
    induction hDiff : xs.size - k generalizing k with
    | zero =>
      unfold Array.findIdx?.loop
      have hGe : ¬ k < xs.size := by omega
      simp [hGe]
    | succ d ih =>
      have hkLt : k < xs.size := by omega
      unfold Array.findIdx?.loop
      simp only [hkLt, ↓reduceDIte, hAll k hkLt, Bool.false_eq_true, ↓reduceIte]
      exact ih (k + 1) (by omega)
  exact hLoop 0

/-- In a validated module, a direct call to `.declaration f.name` for `m.functions[i]? = some f`
never hits an import and resolves uniquely to function index `m.imports.size + i`. -/
theorem callIndex_self_of_validateModule
    {m : Fir.Wasm.Module} (hValid : validateModule m = .ok ())
    {i : Nat} {f : Fir.Wasm.Function} (hf : m.functions[i]? = some f) :
    findImportTarget? m (.declaration f.name) = none ∧
    findFunctionTarget? m f.name = some (m.imports.size + i) ∧
    callIndex? m (.declaration f.name) = some (m.imports.size + i) := by
  have hNodup := declarationNames_nodup hValid
  rw [Array.toList_append, List.nodup_append] at hNodup
  obtain ⟨_, hFnNodup, hDisj⟩ := hNodup
  have hFnNodup' : (m.functions.toList.map (·.name)).Nodup := by
    simpa [Array.toList_map] using hFnNodup
  have hMemFn : f.name ∈ (m.functions.map (·.name)).toList := by
    rw [Array.toList_map]
    exact List.mem_map.mpr ⟨f, by simpa using Array.mem_of_getElem? hf, rfl⟩
  have hImpNone : findImportTarget? m (.declaration f.name) = none := by
    unfold findImportTarget?
    apply array_findIdx?_eq_none_of_forall
    intro j hj
    cases hDecl : (m.imports[j]'hj).declaration? with
    | none => rfl
    | some extName =>
      simp only [beq_iff_eq, Option.some.injEq, Bool.eq_false_iff, ne_eq]
      intro hEq
      subst hEq
      have hMemExt : f.name ∈ (m.imports.filterMap (·.declaration?)).toList := by
        rw [Array.toList_filterMap]
        exact List.mem_filterMap.mpr ⟨m.imports[j]'hj, Array.getElem_mem_toList hj, hDecl⟩
      exact hDisj f.name hMemExt f.name hMemFn rfl
  have hFnSome : findFunctionTarget? m f.name = some (m.imports.size + i) := by
    unfold findFunctionTarget?
    rw [array_findIdx?_eq_some_of_nodup m.functions (·.name) hFnNodup' hf]
    rfl
  exact ⟨hImpNone, hFnSome, by simp [callIndex?, hImpNone, hFnSome]⟩

/-! ### `findFVar?` positional slot theorems -/

theorem findFVar?_eq_some_at {α : Type} (xs : List (FVarId × α))
    (hNodup : (xs.map (·.1.name)).Nodup) {i : Nat} {entry : FVarId × α}
    (hAt : xs[i]? = some entry) :
    findFVar? xs entry.1 = some i := by
  induction xs generalizing i with
  | nil => simp at hAt
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
      subst hAt
      simp [findFVar?]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hAt
      have hMem : entry.1.name ∈ tail.map (·.1.name) :=
        List.mem_map.mpr ⟨entry, List.mem_of_getElem? hAt, rfl⟩
      have hNe : head.1.name ≠ entry.1.name := fun hEq => hNodup.1 (hEq ▸ hMem)
      simp [findFVar?, beq_eq_false_iff_ne.mpr hNe, ih hNodup.2 hAt]

theorem findFVar?_eq_some_inv {α : Type} {xs : List (FVarId × α)} {x : FVarId} {i : Nat}
    (h : findFVar? xs x = some i) :
    ∃ entry, xs[i]? = some entry ∧ entry.1.name = x.name := by
  induction xs generalizing i with
  | nil => simp [findFVar?] at h
  | cons head tail ih =>
    simp only [findFVar?] at h
    split at h
    · rename_i hEq
      simp only [Option.some.injEq] at h
      subst i
      exact ⟨head, rfl, beq_iff_eq.mp hEq⟩
    · cases hTail : findFVar? tail x with
      | none => simp [hTail] at h
      | some j =>
        simp only [hTail, Option.map_some, Option.some.injEq] at h
        subst i
        exact ih hTail

theorem findFVar?_param_at {f : Fir.Wasm.Function}
    (hNodup : ((f.params ++ f.locals).toList.map (·.1.name)).Nodup)
    {j : Nat} (hj : j < f.params.size) :
    findFVar? (f.params.toList ++ f.locals.toList) (f.params[j]'hj).1 = some j := by
  have hNodup' : ((f.params.toList ++ f.locals.toList).map (·.1.name)).Nodup := by
    simpa [Array.toList_append] using hNodup
  have hAt : (f.params.toList ++ f.locals.toList)[j]? = some (f.params[j]'hj) := by
    rw [List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  exact findFVar?_eq_some_at _ hNodup' hAt

theorem findFVar?_local_at {f : Fir.Wasm.Function}
    (hNodup : ((f.params ++ f.locals).toList.map (·.1.name)).Nodup)
    {j : Nat} (hj : j < f.locals.size) :
    findFVar? (f.params.toList ++ f.locals.toList) (f.locals[j]'hj).1 = some (f.params.size + j) := by
  have hNodup' : ((f.params.toList ++ f.locals.toList).map (·.1.name)).Nodup := by
    simpa [Array.toList_append] using hNodup
  have hAt : (f.params.toList ++ f.locals.toList)[f.params.size + j]? = some (f.locals[j]'hj) := by
    rw [List.getElem?_append_right (by simp)]
    simp [hj]
  exact findFVar?_eq_some_at _ hNodup' hAt

/-! ### Label context shifting and `restartInstructions` adaptation -/

def LabelFreshIn (lbl : FVarId) (labels : LabelContext) : Prop :=
  ∀ c, some c ∈ labels → c.name ≠ lbl.name

theorem findLabel?_append_of_some {labels extra : LabelContext} {lbl : FVarId} {d : Nat}
    (h : findLabel? labels lbl = some d) :
    findLabel? (labels ++ extra) lbl = some d := by
  induction labels generalizing d with
  | nil => simp [findLabel?] at h
  | cons head tail ih =>
    cases head with
    | none =>
      simp only [List.cons_append, findLabel?] at h ⊢
      cases hTail : findLabel? tail lbl with
      | none => simp [hTail] at h
      | some d' =>
        simp only [hTail, Option.map_some, Option.some.injEq] at h
        subst d
        rw [ih hTail]; rfl
    | some c =>
      simp only [List.cons_append, findLabel?] at h ⊢
      split at h
      · rename_i hEq
        simp [hEq, h]
      · rename_i hNe
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]
        cases hTail : findLabel? tail lbl with
        | none => simp [hTail] at h
        | some d' =>
          simp only [hTail, Option.map_some, Option.some.injEq] at h
          subst d
          rw [ih hTail]; rfl

theorem findLabel?_append_fresh {labels : LabelContext} {lbl : FVarId}
    (hFresh : LabelFreshIn lbl labels) :
    findLabel? (labels ++ [some lbl]) lbl = some labels.length := by
  induction labels with
  | nil => simp [findLabel?]
  | cons head tail ih =>
    have hTailFresh : LabelFreshIn lbl tail := fun c hc => hFresh c (List.mem_cons_of_mem _ hc)
    cases head with
    | none =>
      simp only [List.cons_append, findLabel?, ih hTailFresh, Option.map_some, List.length_cons]
    | some c =>
      have hNe : c.name ≠ lbl.name := hFresh c (List.mem_cons_self ..)
      simp only [List.cons_append, findLabel?, beq_eq_false_iff_ne.mpr hNe,
        Bool.false_eq_true, ↓reduceIte, ih hTailFresh, Option.map_some, List.length_cons]

/-- Physical Wasm instructions emitted by `TailCall.zeroValue` for a given `AbiKind`. -/
def wasmZeroValue : Fir.Wasm.AbiKind → Wasm.Program
  | .object | .tagged | .tobject | .erased | .reuseToken
  | .uint8 | .uint16 | .uint32 | .usize => [.const 0]
  | .uint64 => [.constI64 0]
  | .float32 => [.const 0, .f32ReinterpretI32]
  | .float => [.f64Const 0]

theorem instructions_zeroValue (m : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (labels : LabelContext) (kind : AbiKind) :
    FirTalos.instructions m f labels (tcZeroValue kind) =
      .ok (wasmZeroValue kind) := by
  rw [tcZeroValue_def]
  cases kind <;>
    simp [wasmZeroValue, FirTalos.instructions, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure]

/-- Physical Wasm parameter-assignment instructions: `local.set (p-1), ..., local.set 0`. -/
def wasmParamSets (numParams : Nat) : Wasm.Program :=
  (List.range numParams).reverse.map Wasm.Instruction.localSet

theorem instructions_parameterAssignments
    (m : Fir.Wasm.Module) (f : Fir.Wasm.Function) (labels : LabelContext)
    (hNodup : ((f.params ++ f.locals).toList.map (·.1.name)).Nodup) :
    FirTalos.instructions m f labels (parameterAssignments f) =
      .ok (wasmParamSets f.params.size) := by
  unfold parameterAssignments wasmParamSets
  have hGo : ∀ (k : Nat), k ≤ f.params.size →
      FirTalos.instructions m f labels
        ((f.params.toList.take k).reverse.map fun p => Fir.Wasm.Instruction.localSet p.1) =
        .ok ((List.range k).reverse.map Wasm.Instruction.localSet) := by
    intro k hk
    induction k with
    | zero => simp [FirTalos.instructions]; rfl
    | succ k ih =>
      have hlt : k < f.params.size := by omega
      have hTake : f.params.toList.take (k + 1) =
          f.params.toList.take k ++ [f.params[k]'hlt] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hlt]
        simp
      rw [hTake, List.reverse_append, List.reverse_singleton, List.map_append,
        List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append]
      rw [instructions_append_of_success _ (ih (Nat.le_of_succ_le hk))]
      simp only [List.map_cons, List.map_nil, FirTalos.instructions,
        instruction_localSet (findFVar?_param_at hNodup hlt),
        Bind.bind, Except.bind, pure, Except.pure]
  have hFull := hGo f.params.size (Nat.le_refl _)
  have hTakeAll : f.params.toList.take f.params.size = f.params.toList := by simp
  rw [hTakeAll] at hFull
  exact hFull

/-- Physical Wasm local-reinitialization instructions for `f`, parameterized by index. -/
def wasmLocalInits (f : Fir.Wasm.Function) : Wasm.Program :=
  let needed := localsNeedingInitialization f
  (List.range f.locals.size).flatMap fun j =>
    match f.locals[j]? with
    | some (fvarId, kind) =>
      if containsFVar needed fvarId then
        wasmZeroValue kind ++ [.localSet (f.params.size + j)]
      else []
    | none => []

theorem instructions_localInitializations
    (m : Fir.Wasm.Module) (f : Fir.Wasm.Function) (labels : LabelContext)
    (hNodup : ((f.params ++ f.locals).toList.map (·.1.name)).Nodup) :
    FirTalos.instructions m f labels (localInitializations f) =
      .ok (wasmLocalInits f) := by
  unfold localInitializations wasmLocalInits
  let needed := localsNeedingInitialization f
  have hGo : ∀ (k : Nat), k ≤ f.locals.size →
      FirTalos.instructions m f labels
        ((f.locals.toList.take k).flatMap fun (fvarId, kind) =>
          if containsFVar needed fvarId then
            tcZeroValue kind ++ [Fir.Wasm.Instruction.localSet fvarId]
          else []) =
        .ok ((List.range k).flatMap fun j =>
          match f.locals[j]? with
          | some (fvarId, kind) =>
            if containsFVar needed fvarId then wasmZeroValue kind ++ [.localSet (f.params.size + j)]
            else []
          | none => []) := by
    intro k hk
    induction k with
    | zero => simp [FirTalos.instructions]; rfl
    | succ k ih =>
      have hlt : k < f.locals.size := by omega
      have hTake : f.locals.toList.take (k + 1) =
          f.locals.toList.take k ++ [f.locals[k]'hlt] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hlt]
        simp
      rw [hTake, List.flatMap_append, List.range_succ, List.flatMap_append]
      apply instructions_append_of_success (ih (Nat.le_of_succ_le hk))
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Array.getElem?_eq_getElem hlt]
      cases hEntry : f.locals[k]'hlt with
      | mk fvarId kind =>
        dsimp only
        split
        · apply instructions_append_of_success (instructions_zeroValue m f labels kind)
          have hSlot : findFVar? (f.params.toList ++ f.locals.toList) fvarId =
              some (f.params.size + k) := by
            have h1 := findFVar?_local_at hNodup hlt
            rw [hEntry] at h1
            exact h1
          simp only [FirTalos.instructions, instruction_localSet hSlot,
            Bind.bind, Except.bind, pure, Except.pure]
        · simp [FirTalos.instructions]; rfl
  have hFull := hGo f.locals.size (Nat.le_refl _)
  have hTakeAll : f.locals.toList.take f.locals.size = f.locals.toList := by simp
  rw [hTakeAll] at hFull
  exact hFull

theorem instructions_restartInstructions
    (m : Fir.Wasm.Module) (f : Fir.Wasm.Function) (labels : LabelContext)
    (loopLabel : FVarId)
    (hNodup : ((f.params ++ f.locals).toList.map (·.1.name)).Nodup)
    (hFresh : LabelFreshIn loopLabel labels) :
    FirTalos.instructions m f (labels ++ [some loopLabel]) (restartInstructions f loopLabel) =
      .ok (wasmParamSets f.params.size ++ wasmLocalInits f ++ [.br labels.length]) := by
  unfold restartInstructions
  apply instructions_append_of_success
  · apply instructions_append_of_success
    · exact instructions_parameterAssignments m f (labels ++ [some loopLabel]) hNodup
    · exact instructions_localInitializations m f (labels ++ [some loopLabel]) hNodup
  · simp only [FirTalos.instructions, instruction_br (findLabel?_append_fresh hFresh),
      Bind.bind, Except.bind, pure, Except.pure]

/-! ### `analyzeInstructions` static soundness -/

def FVarSubset (a b : FVarNames) : Prop :=
  ∀ n, a.contains n = true → b.contains n = true

theorem FVarSubset.refl (a : FVarNames) : FVarSubset a a := fun _ h => h

theorem FVarSubset.trans {a b c : FVarNames} (hab : FVarSubset a b) (hbc : FVarSubset b c) :
    FVarSubset a c := fun n h => hbc n (hab n h)

theorem FVarSubset.insert_self (a : FVarNames) (x : FVarId) :
    FVarSubset a (insertFVar a x) := by
  intro n h
  simp [insertFVar, Std.HashSet.contains_insert, h]

theorem FVarSubset.mem_insert (a : FVarNames) (x : FVarId) :
    (insertFVar a x).contains x.name = true := by
  simp [insertFVar, Std.HashSet.contains_insert]

theorem intersectFVars_subset_left (a b : FVarNames) :
    FVarSubset (intersectFVars a b) a := by
  intro n hn
  unfold intersectFVars at hn
  have hFold : ∀ (xs : List Name) (acc : FVarNames),
      (∀ m, acc.contains m = true → a.contains m = true) →
      (∀ m ∈ xs, a.contains m = true) →
      (xs.foldl (fun common name => if b.contains name then common.insert name else common) acc).contains n = true →
      a.contains n = true := by
    intro xs acc hAcc hMem hRes
    induction xs generalizing acc with
    | nil => exact hAcc n hRes
    | cons x rest ih =>
      rw [List.foldl_cons] at hRes
      apply ih _ _ (fun m hm => hMem m (List.mem_cons_of_mem _ hm)) hRes
      intro m hm
      split at hm
      · rw [Std.HashSet.contains_insert] at hm
        rcases Bool.or_eq_true_iff.mp hm with hEq | hOld
        · have : x = m := beq_iff_eq.mp hEq
          subst this
          exact hMem x (List.mem_cons_self ..)
        · exact hAcc m hOld
      · exact hAcc m hm
  rw [Std.HashSet.fold_eq_foldl_toList] at hn
  exact hFold a.toList _ (by intro m hm; simp at hm)
    (fun m hm => Std.HashSet.mem_toList.mp hm) hn

theorem intersectFVars_subset_right (a b : FVarNames) :
    FVarSubset (intersectFVars a b) b := by
  intro n hn
  unfold intersectFVars at hn
  have hFold : ∀ (xs : List Name) (acc : FVarNames),
      (∀ m, acc.contains m = true → b.contains m = true) →
      (xs.foldl (fun common name => if b.contains name then common.insert name else common) acc).contains n = true →
      b.contains n = true := by
    intro xs acc hAcc hRes
    induction xs generalizing acc with
    | nil => exact hAcc n hRes
    | cons x rest ih =>
      rw [List.foldl_cons] at hRes
      apply ih _ _ hRes
      intro m hm
      split at hm
      · rename_i hbx
        rw [Std.HashSet.contains_insert] at hm
        rcases Bool.or_eq_true_iff.mp hm with hEq | hOld
        · have : x = m := beq_iff_eq.mp hEq
          subst this; exact hbx
        · exact hAcc m hOld
      · exact hAcc m hm
  rw [Std.HashSet.fold_eq_foldl_toList] at hn
  exact hFold a.toList _ (by intro m hm; simp at hm) hn

theorem intersectFVars_mono {s a b : FVarNames} (ha : FVarSubset s a) (hb : FVarSubset s b) :
    FVarSubset s (intersectFVars a b) := by
  intro n hn
  have hna := ha n hn
  have hnb := hb n hn
  unfold intersectFVars
  rw [Std.HashSet.fold_eq_foldl_toList]
  have hPres : ∀ (xs : List Name) (acc : FVarNames),
      acc.contains n = true →
      (xs.foldl (fun common name => if b.contains name then common.insert name else common) acc).contains n = true := by
    intro xs acc hAcc
    induction xs generalizing acc with
    | nil => exact hAcc
    | cons x rest ih =>
      rw [List.foldl_cons]
      apply ih
      split
      · simp [Std.HashSet.contains_insert, hAcc]
      · exact hAcc
  have hHit : ∀ (xs : List Name) (acc : FVarNames),
      n ∈ xs →
      (xs.foldl (fun common name => if b.contains name then common.insert name else common) acc).contains n = true := by
    intro xs acc hMem
    induction xs generalizing acc with
    | nil => cases hMem
    | cons x rest ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hMem with rfl | hRest
      · apply hPres
        simp [hnb, Std.HashSet.contains_insert]
      · exact ih _ hRest
  exact hHit a.toList _ (Std.HashSet.mem_toList.mpr hna)

theorem mergeAssigned_subset_prev {prev : Option FVarNames} {a m : FVarNames}
    (h : mergeAssigned prev a = some m) :
    FVarSubset m a ∧ (∀ p, prev = some p → FVarSubset m p) := by
  cases prev with
  | none =>
    simp only [mergeAssigned, Option.some.injEq] at h
    subst m
    exact ⟨FVarSubset.refl _, fun _ h' => by cases h'⟩
  | some p =>
    simp only [mergeAssigned, Option.some.injEq] at h
    subst m
    refine ⟨intersectFVars_subset_right p a, ?_⟩
    intro p' hp'
    cases hp'
    exact intersectFVars_subset_left p a

theorem mergeAssigned_mono {s : FVarNames} {prev : Option FVarNames} {a m : FVarNames}
    (hPrev : ∀ p, prev = some p → FVarSubset s p)
    (ha : FVarSubset s a)
    (h : mergeAssigned prev a = some m) :
    FVarSubset s m := by
  cases prev with
  | none =>
    simp only [mergeAssigned, Option.some.injEq] at h
    subst m; exact ha
  | some p =>
    simp only [mergeAssigned, Option.some.injEq] at h
    subst m
    exact intersectFVars_mono (hPrev p rfl) ha

theorem exits_foldl_subset {exits : List (FVarId × FVarNames)} {init : Option FVarNames} :
    (∀ p, init = some p →
      ∃ m, exits.foldl (fun acc (_, a) => mergeAssigned acc a) init = some m ∧ FVarSubset m p) ∧
    (∀ lbl a, (lbl, a) ∈ exits →
      ∃ m, exits.foldl (fun acc (_, a) => mergeAssigned acc a) init = some m ∧ FVarSubset m a) := by
  induction exits generalizing init with
  | nil =>
    refine ⟨fun p hp => ⟨p, by simp [hp], FVarSubset.refl _⟩, fun _ _ hm => by cases hm⟩
  | cons hd tl ih =>
    rcases hd with ⟨l0, a0⟩
    have hMergeSome : ∃ mid, mergeAssigned init a0 = some mid := by
      cases init <;> exact ⟨_, rfl⟩
    obtain ⟨mid, hMid⟩ := hMergeSome
    obtain ⟨hMidA0, hMidInit⟩ := mergeAssigned_subset_prev hMid
    obtain ⟨hTlInit, hTlMem⟩ := ih (init := some mid)
    obtain ⟨m, hFoldM, hSubMid⟩ := hTlInit mid rfl
    refine ⟨?_, ?_⟩
    · intro p hp
      refine ⟨m, by simp [List.foldl_cons, hMid, hFoldM], hSubMid.trans (hMidInit p hp)⟩
    · intro lbl a hMem
      rcases List.mem_cons.mp hMem with hEq | hTail
      · cases hEq
        exact ⟨m, by simp [List.foldl_cons, hMid, hFoldM], hSubMid.trans hMidA0⟩
      · obtain ⟨m', hFold', hSub'⟩ := hTlMem lbl a hTail
        exact ⟨m', by simp [List.foldl_cons, hMid, hFold'], hSub'⟩

theorem exits_foldl_mono {s : FVarNames} {exits : List (FVarId × FVarNames)}
    {init : Option FVarNames} {m : FVarNames}
    (hInit : ∀ p, init = some p → FVarSubset s p)
    (hExits : ∀ lbl a, (lbl, a) ∈ exits → FVarSubset s a)
    (hFold : exits.foldl (fun acc (_, a) => mergeAssigned acc a) init = some m) :
    FVarSubset s m := by
  induction exits generalizing init with
  | nil =>
    simp only [List.foldl_nil] at hFold
    exact hInit m hFold
  | cons hd tl ih =>
    rcases hd with ⟨l0, a0⟩
    rw [List.foldl_cons] at hFold
    have hMidExists : ∃ mid, mergeAssigned init a0 = some mid := by
      cases init <;> exact ⟨_, rfl⟩
    obtain ⟨mid, hMid⟩ := hMidExists
    dsimp only at hFold
    rw [hMid] at hFold
    have hMidMono := mergeAssigned_mono hInit (hExits l0 a0 (List.mem_cons_self ..)) hMid
    exact ih (fun p hp => by cases hp; exact hMidMono)
      (fun lbl a hm => hExits lbl a (List.mem_cons_of_mem _ hm)) hFold

mutual

/-- Monotonicity of both `needsInitialization` and `assigned` in `analyzeInstructions`. -/
theorem analyzeInstructions_mono (localNames assigned needs : FVarNames)
    (ops : List Fir.Wasm.Instruction) :
    let flow := analyzeInstructions localNames assigned needs ops
    FVarSubset needs (AssignmentFlow.needsInitialization flow) ∧
    (∀ a, AssignmentFlow.fallthrough flow = some a → FVarSubset assigned a) ∧
    (∀ lbl a, (lbl, a) ∈ AssignmentFlow.branches flow → FVarSubset assigned a) := by
  cases ops with
  | nil =>
    simp only [analyzeInstructions]
    exact ⟨FVarSubset.refl _, fun _ h => by cases h; exact FVarSubset.refl _,
      fun _ _ h => by cases h⟩
  | cons op rest =>
    have hOp := analyzeInstruction_mono localNames assigned needs op
    dsimp only at hOp
    rw [analyzeInstructions]
    cases hFall : AssignmentFlow.fallthrough (analyzeInstruction localNames assigned needs op) with
    | none =>
      simp only [hFall]
      exact ⟨hOp.1, (fun _ h => by cases h), hOp.2.2⟩
    | some assigned' =>
      have hRest := analyzeInstructions_mono localNames assigned'
        (AssignmentFlow.needsInitialization (analyzeInstruction localNames assigned needs op)) rest
      dsimp only at hRest
      have hSubA : FVarSubset assigned assigned' := hOp.2.1 assigned' hFall
      simp only [hFall]
      refine ⟨hOp.1.trans hRest.1,
        (fun a ha => hSubA.trans (hRest.2.1 a ha)), ?_⟩
      intro lbl a hMem
      rcases List.mem_append.mp hMem with h1 | h2
      · exact hOp.2.2 lbl a h1
      · exact hSubA.trans (hRest.2.2 lbl a h2)
termination_by sizeOf ops
decreasing_by all_goals (simp_wf; first | done | omega)

theorem analyzeInstruction_mono (localNames assigned needs : FVarNames)
    (op : Fir.Wasm.Instruction) :
    let flow := analyzeInstruction localNames assigned needs op
    FVarSubset needs (AssignmentFlow.needsInitialization flow) ∧
    (∀ a, AssignmentFlow.fallthrough flow = some a → FVarSubset assigned a) ∧
    (∀ lbl a, (lbl, a) ∈ AssignmentFlow.branches flow → FVarSubset assigned a) := by
  cases op
  case localGet fvarId | localGetObject fvarId =>
    simp only [analyzeInstruction]
    split
    · exact ⟨FVarSubset.insert_self _ _, fun _ h => by cases h; exact FVarSubset.refl _,
        fun _ _ h => by cases h⟩
    · exact ⟨FVarSubset.refl _, fun _ h => by cases h; exact FVarSubset.refl _,
        fun _ _ h => by cases h⟩
  case localSet fvarId =>
    simp only [analyzeInstruction]
    split
    · exact ⟨FVarSubset.refl _, fun _ h => by cases h; exact FVarSubset.insert_self _ _,
        fun _ _ h => by cases h⟩
    · exact ⟨FVarSubset.refl _, fun _ h => by cases h; exact FVarSubset.refl _,
        fun _ _ h => by cases h⟩
  case block label body =>
    have hBody := analyzeInstructions_mono localNames assigned needs body
    dsimp only at hBody
    simp only [analyzeInstruction]
    refine ⟨hBody.1, ?_, ?_⟩
    · intro a ha
      exact exits_foldl_mono hBody.2.1
        (fun lbl b hm => hBody.2.2 lbl b (List.mem_filter.mp hm).1) ha
    · intro lbl a hm
      exact hBody.2.2 lbl a (List.mem_filter.mp hm).1
  case loop label body =>
    have hBody := analyzeInstructions_mono localNames assigned needs body
    dsimp only at hBody
    simp only [analyzeInstruction]
    exact ⟨hBody.1, hBody.2.1, fun lbl a hm => hBody.2.2 lbl a (List.mem_filter.mp hm).1⟩
  case ifElse thenBody elseBody =>
    have hThen := analyzeInstructions_mono localNames assigned needs thenBody
    have hElse := analyzeInstructions_mono localNames assigned
      (AssignmentFlow.needsInitialization (analyzeInstructions localNames assigned needs thenBody))
      elseBody
    dsimp only at hThen hElse
    simp only [analyzeInstruction]
    refine ⟨hThen.1.trans hElse.1, ?_, ?_⟩
    · intro a ha
      cases ht : AssignmentFlow.fallthrough (analyzeInstructions localNames assigned needs thenBody) <;>
        cases he : AssignmentFlow.fallthrough (analyzeInstructions localNames assigned
          (AssignmentFlow.needsInitialization (analyzeInstructions localNames assigned needs thenBody))
          elseBody) <;> simp [ht, he] at ha
      · subst ha; exact hElse.2.1 _ he
      · subst ha; exact hThen.2.1 _ ht
      · subst ha; exact intersectFVars_mono (hThen.2.1 _ ht) (hElse.2.1 _ he)
    · intro lbl a hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hThen.2.2 lbl a h1
      · exact hElse.2.2 lbl a h2
  case br label =>
    simp only [analyzeInstruction]
    refine ⟨FVarSubset.refl _, (fun _ h => by cases h), ?_⟩
    intro lbl a hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    rw [hm.2]; exact FVarSubset.refl _
  case ret | unreachable =>
    simp only [analyzeInstruction]
    exact ⟨FVarSubset.refl _, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  all_goals
    simp only [analyzeInstruction]
    exact ⟨FVarSubset.refl _, (fun _ h => by cases h; exact FVarSubset.refl _),
      (fun _ _ h => by cases h)⟩
termination_by sizeOf op
decreasing_by all_goals (simp_wf; first | done | omega)

end

theorem functionLocalNames_contains_iff (f : Fir.Wasm.Function) (n : Name) :
    (functionLocalNames f).contains n = true ↔
      ∃ (j : Nat) (h : j < f.locals.size), (f.locals[j]'h).1.name = n := by
  unfold functionLocalNames
  rw [← Array.foldl_toList]
  have hFold : ∀ (xs : List (FVarId × AbiKind)) (acc : FVarNames),
      (xs.foldl (fun names (fvarId, _) => names.insert fvarId.name) acc).contains n = true ↔
        acc.contains n = true ∨ ∃ p ∈ xs, p.1.name = n := by
    intro xs acc
    induction xs generalizing acc with
    | nil => simp
    | cons hd tl ih =>
      rw [List.foldl_cons, ih]
      simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      constructor
      · rintro ((rfl | hAcc) | ⟨p, hp, rfl⟩)
        · exact Or.inr ⟨hd, Or.inl rfl, rfl⟩
        · exact Or.inl hAcc
        · exact Or.inr ⟨p, Or.inr hp, rfl⟩
      · rintro (hAcc | ⟨p, rfl | hp, rfl⟩)
        · exact Or.inl (Or.inr hAcc)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨p, hp, rfl⟩
  rw [hFold]
  simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨j, by simpa using hj, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨f.locals[j]'hj, Array.getElem_mem_toList hj, rfl⟩

end FirTalos.TailCallRefinement
