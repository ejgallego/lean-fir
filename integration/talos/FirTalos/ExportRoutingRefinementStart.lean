module

public import FirTalos.ExportRoutingRefinementReorder
import all FirTalos.ExportRoutingRefinementStore

/-!
# Initialization across both export routing and self-call elimination

The translated store reserves the private evaluator indices while keeping
all global, memory and cache sections. The same proof covers incomplete
and invalid restores.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport
open Fir.Compiler.Contract Fir.Wasm.Concrete
open FirTalos.Correctness FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.TailCallRefinement
open FirTalos.HostedSteps (initializeCacheSlots)
open private reserve_slots from FirTalos.ExportRoutingRefinementStore

private theorem mappedLength {α β ε : Type} {f : α → Except ε β}
    {xs : List α} {ys : List β} (ok : xs.mapM f = .ok ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
      rw [List.mapM_cons] at ok
      cases head : f x with
      | error error => simp [head, Bind.bind, Except.bind] at ok
      | ok y =>
          cases tail : xs.mapM f with
          | error error => simp [head, tail, Bind.bind, Except.bind] at ok
          | ok rest =>
              rw [head, tail] at ok
              cases ok
              simp [ih tail]

private theorem map_getElemBang {α β : Type} [Inhabited α] [Inhabited β]
    (f : α → β) {xs : Array α} {i : Nat} (hi : i < xs.size) :
    (xs.map f)[i]! = f xs[i]! := by
  have mapped : (xs.map f)[i]? = some (f xs[i]!) := by
    rw [Array.getElem?_map]
    rw [Array.getElem?_eq_some_getElem! _ _ hi]
    rfl
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, mapped]
  rfl

private theorem initialStore_updateFuncs (module : Wasm.Module) (functions : List Wasm.Function) :
    ({module with funcs := functions} : Wasm.Module).initialStore (α := Host) =
      {module.initialStore (α := Host) with
        functionIds := List.range (module.imports.length + functions.length)} := by
  simp [Wasm.Module.initialStore]

private theorem eliminate_extends
    {n : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    (eliminated : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls n true = .ok res) :
    Extends n res.module := by
  obtain ⟨inputValid, _, moduleEq⟩ := eliminateDirectSelfCalls_module_eq eliminated
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [moduleEq]
  · rw [moduleEq]
    simp
  · intro i hi
    rw [moduleEq]
    rw [map_getElemBang _ hi]
    exact (Fir.Wasm.Emit.TailCall.rewriteFunction_preservesHeader n.functions[i]!).1
  · intro i hi
    rw [moduleEq]
    rw [map_getElemBang _ hi]
    exact (Fir.Wasm.Emit.TailCall.rewriteFunction_preservesHeader n.functions[i]!).2.1
  · intro i hi
    rw [moduleEq]
    rw [map_getElemBang _ hi]
    exact (Fir.Wasm.Emit.TailCall.rewriteFunction_preservesHeader n.functions[i]!).2.2.1

private theorem routeTailData
    {m n : Fir.Wasm.Module} {entries : Array Name}
    {res : Fir.Wasm.Emit.TailCall.Result}
    (image : Image m n (plan m entries))
    (eliminated : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls n true = .ok res) :
    res.module = {m with functions := res.module.functions} := by
  obtain ⟨inputValid, _, moduleEq⟩ := eliminateDirectSelfCalls_module_eq eliminated
  rw [moduleEq, image.data]

private theorem cacheDeclarations_extends
    {m n : Fir.Wasm.Module} (extension : Extends m n)
    (valid : validateModule m = .ok ())
    (initializers : n.initializers = m.initializers) :
    cacheDeclarations n = cacheDeclarations m := by
  unfold cacheDeclarations
  rw [initializers]
  refine List.filterMap_congr rfl ?_
  intro name member
  obtain ⟨_, selected⟩ := initializerResultKind_of_validateModule valid member
  rw [extension.known (name := name) (by intro absent; rw [absent] at selected; contradiction)]

set_option maxRecDepth 10000 in
private theorem routeTailStartWasm
    {m n : Fir.Wasm.Module} {entries : Array Name}
    {res : Fir.Wasm.Emit.TailCall.Result} {after : HostedArtifact} {pre : AdaptedModule}
    (image : Image m n (plan m entries))
    (valid : validateModule m = .ok ())
    (eliminated : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls n true = .ok res)
    (output : after.symbolic = res.module)
    (layout : TailCallRefinement.AdaptedLayout m Fir.Wasm.Symbol.spelling pre) :
    after.adapted.wasmModule.initialStore (α := Host) =
      (plan m entries).reserve pre.wasmModule.imports.length pre.wasmModule.initialStore := by
  obtain ⟨inputValid, _, moduleEq⟩ := eliminateDirectSelfCalls_module_eq eliminated
  have sameData := routeTailData image eliminated
  have tailExtension := eliminate_extends eliminated
  obtain ⟨preFns, preMap, preLayout, _⟩ := layout
  have afterLayout : TailCallRefinement.AdaptedLayout res.module Fir.Wasm.Symbol.spelling after.adapted := by
    simpa [output] using TailCallRefinement.layout_of_adapt after.adaptedFromSource
  obtain ⟨postFns, postMap, postLayout, _⟩ := afterLayout
  have preLen : preFns.length = m.functions.size := by
    simpa [TailCallRefinement.adaptedWasmLayout] using mappedLength preMap
  have postLen : postFns.length = res.module.functions.size := by
    simpa [TailCallRefinement.adaptedWasmLayout] using mappedLength postMap
  have resLen : res.module.functions.size = n.functions.size := by
    rw [moduleEq]
    exact Array.size_map
  have planLen : (plan m entries).names.size = n.functions.size := image.length
  have tailInitializers : res.module.initializers = n.initializers := by rw [moduleEq]
  have cacheSame := image.stable.cache valid image.initializers
  have cacheTail := tailExtension.cache (by simpa using inputValid) tailInitializers
  have cacheEq : m.cacheGlobalKinds = res.module.cacheGlobalKinds := cacheSame.trans cacheTail
  have globalsEq : FirTalos.globalDecls res.module = FirTalos.globalDecls m := by
    unfold FirTalos.globalDecls
    rw [← cacheEq, sameData]
  have importsEq : res.module.imports = m.imports := by rw [sameData]
  have memoryEq : res.module.memory = m.memory := by rw [sameData]
  have segmentsEq : res.module.dataSegments = m.dataSegments := by rw [sameData]
  have sourceExports : res.module.exports = m.exports := by rw [sameData]
  have exportsEq :
      (res.module.exports.toList.filterMap fun name =>
        (res.module.functions.findIdx? (·.name == name)).map fun index =>
          { name := Fir.Wasm.Symbol.spelling name,
            funcIdx := res.module.imports.size + index : Wasm.Export }) =
      (m.exports.toList.filterMap fun name =>
        (m.functions.findIdx? (·.name == name)).map fun index =>
          { name := Fir.Wasm.Symbol.spelling name,
            funcIdx := m.imports.size + index : Wasm.Export }) := by
    rw [sourceExports]
    refine List.filterMap_congr rfl ?_
    intro name member
    obtain ⟨i, found⟩ := valid_export valid (Array.mem_toList_iff.mp member)
    have foundRes := tailExtension.index (image.stable.index found)
    have importsEq : res.module.imports.size = m.imports.size := by rw [sameData]
    rw [importsEq, foundRes, found]
  have postTarget : TailCallRefinement.adaptedWasmLayout res.module
      Fir.Wasm.Symbol.spelling postFns =
      {TailCallRefinement.adaptedWasmLayout m Fir.Wasm.Symbol.spelling preFns with funcs := postFns} := by
    unfold TailCallRefinement.adaptedWasmLayout
    rw [exportsEq]
    simp only [importsEq, globalsEq, memoryEq, segmentsEq]
  rw [postLayout, postTarget, preLayout]
  have count : postFns.length = (plan m entries).names.size :=
    postLen.trans (resLen.trans planLen.symm)
  rw [initialStore_updateFuncs]
  unfold Plan.reserve
  simp [count, TailCallRefinement.adaptedWasmLayout]

/-- The original input and protocol completely determine restoration and
the cache projection used at return. -/
theorem route_tail_start
    {m n : Fir.Wasm.Module} {entries : Array Name}
    {res : Fir.Wasm.Emit.TailCall.Result} {after : HostedArtifact} {pre : AdaptedModule}
    (valid : validateModule m = .ok ())
    (routed : route m entries = .ok n)
    (eliminated : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls n true = .ok res)
    (output : after.symbolic = res.module)
    (layout : TailCallRefinement.AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (init : TargetInit) (externals : ConcreteExternalImpl) :
    initializeInstance after init externals =
        (plan m entries).reserve pre.wasmModule.imports.length
          (restoreInput m pre.wasmModule init externals) ∧
      readInstance after init = projectInput m init := by
  have image := (route_image valid routed).1
  obtain ⟨inputValid, _, moduleEq⟩ := eliminateDirectSelfCalls_module_eq eliminated
  have tailExtension := eliminate_extends eliminated
  have data := routeTailData image eliminated
  have initializers : res.module.initializers = n.initializers := by rw [moduleEq]
  have declarations : cacheDeclarations res.module = cacheDeclarations m :=
    (cacheDeclarations_extends tailExtension inputValid initializers).trans
      (image.declarations valid)
  have declarationsAfter : cacheDeclarations after.symbolic = cacheDeclarations m := by
    rw [output]
    exact declarations
  have dispatch : after.symbolic.closureDispatch = m.closureDispatch := by
    rw [output, data]
  have descriptors : after.symbolic.closureDescriptors = m.closureDescriptors := by
    rw [output, data]
  have start := routeTailStartWasm image valid eliminated output layout
  have entry : entryStore after init externals =
      (plan m entries).reserve pre.wasmModule.imports.length
        (let store := FirTalos.Concrete.initialStore m pre.wasmModule externals
         {store with host.runtime.heap := init.state.mem, host.runtime.world := init.world}) := by
    simp only [entryStore, FirTalos.Concrete.initialStore, start, initialHost,
      declarationsAfter, FirTalos.Concrete.closureDispatch, FirTalos.Concrete.closureDescriptors,
      dispatch, descriptors, Plan.reserve]
  have initialized : initializeInstance after init externals =
      (plan m entries).reserve pre.wasmModule.imports.length (restoreInput m pre.wasmModule init externals) := by
    rw [initializeInstance, entry, declarationsAfter, reserve_slots]
    rfl
  have projected : readInstance after init = projectInput m init := by
    funext store
    simp only [readInstance, projectInput, declarationsAfter]
  exact ⟨initialized, projected⟩

end FirTalos.ExportRoutingRefinement
