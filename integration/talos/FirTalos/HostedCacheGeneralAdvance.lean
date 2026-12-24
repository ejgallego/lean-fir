import FirTalos.HostedCacheReturnImage

/-!
# A closed lazy call through a terminating initializer

The recursive obligation begins at the actual internal entry and ends at its
reached return instruction. It does not assume publication or caller resumption.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


variable {mod : Spec.Module} {tables : ClosureTables} {seed : AddrMap}
  {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame}
  {before start : StructuredWasmState Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {wm : Wasm.Module}
  {env : Wasm.HostEnv Host} {time slot n : Nat} {name entry : Name}
  {rt : Spec.Runtime .bits32} {sc : Spec.Scope .bits32} {tail : Spec.Code}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl} {ty : ImpureType} {kind : AbiKind}
  {saved : List (Spec.Frame .bits32)} {v : Spec.Value .bits32}
  {c : ConcreteValue} {store : Wasm.Store Host} {ls : Wasm.Locals}
  {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {rel : E → Observed → Prop}


variable {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {spell : Name → String} {body : Spec.Code} {calleeCtx : Fir.Wasm.Context}
  {callee : Fir.Wasm.Function} {wasmFn : Wasm.Function} {program : Wasm.Program}
  {idx : Nat}

theorem CodeImage.advanceCacheGeneralMiss
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view rel
      ⟨.code sc (.let d tail),saved,rt⟩ before)
    (startAt : atTime (returnMachine cache trap target.wasmModule hosts.env)
      start time = .inr before)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail),saved,rt⟩)
    (call : GeneralLazyCall mod name d decl ty) (code : decl.value = .code body)
    (same : ctx.program = mod.program)
    (result : effectiveDeclarationResultKind? decl = some kind)
    (index : ctx.cachedDeclarations.findIdx? (· == name) = some slot)
    (miss : rt.globals.lookup name = none)
    (cold : EmptySlot before.store name slot kind)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (compiled : compileCode calleeCtx body = .ok callee.body)
    (emitted : instructions source callee [] callee.body = .ok program)
    (bodyEq : wasmFn.body = program ++ functionTerminal source callee)
    (params : callee.params = #[])
    (arity : wasmFn.numParams = 0)
    (resultArity : wasmFn.results.length = 1)
    (localCount : wasmFn.locals.length = callee.locals.size)
    (internal : callIndex? source (.declaration name) = some (source.imports.size + idx))
    (functionAt : target.wasmModule.funcs[idx]? = some wasmFn)
    (abi : impureTypeToAbiKind? ty = some kind) (used : ty ≠ .erased)
    (evaluator : ∀ (s : CacheSite mod tables seed ctx source fn labels stack outer frames
        sc d tail rt before name slot kind) (after : StructuredWasmState Host),
      let src : Spec.State .bits32 := ⟨.code {result := some ty} body,
        .cache name :: .bind sc d.fvarId ty tail :: saved,rt⟩
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 2) = .inr src →
      atTime (returnMachine cache trap target.wasmModule hosts.env)
        start (time + 3) = .inr after →
      CodeImage mod tables s.am calleeCtx source callee [] [] (functionTerminal source callee)
        (.call 1 s.ls.values s.ls s.continuation :: s.guardLabel :: frames)
        view rel src after →
      ∃ i j st a lc residual inner scope y ret value persisted,
        n + 2 ≤ i ∧ time + 3 ≤ j ∧
        Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) i = .inr st ∧
        atTime (returnMachine cache trap target.wasmModule hosts.env) start j = .inr a ∧
        CodeImage mod tables s.am calleeCtx source callee lc [] residual
          (inner ++ (.call 1 s.ls.values s.ls s.continuation :: s.guardLabel :: frames))
          view rel st a ∧
        st.control = .code scope (.return y) ∧
        st.frames = .cache name :: .bind sc d.fvarId ty tail :: saved ∧
        Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr ret ∧
        KeepsResult scope ∧ scope.get y = .ok value ∧
        Spec.checkedValue value ty = .ok value ∧
        Spec.persistAt st.rt.heap.size st.rt.heap value = .ok persisted ∧
        EmptySlot a.store name slot kind ∧
        a.store.host.closureDescriptors = tables.descriptors ∧ AllLabels inner) :
    ∃ n' time' v c next after am,
      let src : Spec.State .bits32 :=
        ⟨.code (Spec.boundScope sc d.fvarId v) tail,saved,next⟩
      n < n' ∧ time < time' ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) n' = .inr src ∧
      next.globals.lookup name = some v ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start time' = .inr after ∧
      seed.Extends am ∧ SpecValueRel am c v ∧
      PublishedSlot after.store name slot kind c ∧
      CodeImage mod tables seed ctx source fn labels stack outer frames view rel src after := by
  obtain ⟨s⟩ := current.cacheSite call same result index
  obtain ⟨started,atCall⟩ := s.enterMiss call code sourceAt startAt miss cold.flag
  have callIndex := Option.some.inj (s.evaluatorAt.symm.trans internal)
  have imports : target.wasmModule.imports.length = source.imports.size := by
    obtain ⟨_,_,layout⟩ := adapt_preserves_module_layout adapted
    simp [layout]
  have noImport : target.wasmModule.imports[source.imports.size + idx]? = none :=
    List.getElem?_eq_none (by omega)
  obtain ⟨ls,src,tgt,image⟩ := CodeImage.enter_nullary compiled emitted bodyEq params arity
    resultArity localCount s.evaluatorAt callIndex imports noImport functionAt
    started atCall (.refl _) s.heap s.charge current.trace current.world
  obtain ⟨i,j,st,a,lc,residual,inner,scope,y,ret,value,persisted,hi,hj,srcAt,tgtAt,
    img,ctrl,fs,step,kept,read,typed,persist,slotFree,descriptors,valid⟩ :=
    evaluator s _ src tgt image
  obtain ⟨r⟩ := CacheReturn.ofReturnImage (s := s) img ctrl fs srcAt step kept read typed
    abi used persist slotFree descriptors valid tgtAt hi hj
  obtain ⟨next,after,src',global,_,tgt',warm,image'⟩ := r.resume call adapted resolved
  have := r.sourceLater
  have := r.later
  exact ⟨_,_,_,_,next,after,r.am,by omega,by omega,src',global,tgt',s.ext.trans r.ext,
    r.payload.related,warm,image'⟩

end FirTalos.HostedSteps
