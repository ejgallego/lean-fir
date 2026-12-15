import FirBlueprint.Targets.NamedPaid
import FirBlueprint.Targets.TaggedCallsBoundary

/-! A single generated export works for every pair of 32-bit payloads. -/

open private validationExternals from Fir.Validation.LCNF
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.TaggedCalls

variable {test : Test} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {fn : Fir.Wasm.Function}
  {rt : RuntimeState} {env : Env} {impl : ExternalImpl} {a b : Nat}

def Invocation (spec : Export test ctx sym fn target hosts) (a b : Nat) : Prop :=
  let start := initialStore sym target.wasmModule (handler test)
  let cost := price (answer test a b)
  let fuel := 6
  let rt : RuntimeState := {}
  (∀ tail after val bytes, ¬ PureExternalSupported ctx validationExternals rt (inputs a b)
      (binder test) tail after val bytes) ∧
  (∀ k obs, runProgram k validationExternals (program test) name #[input a,input b] rt = .done obs ↔
      fuel ≤ k ∧ obs = expected test a b rt) ∧
  ∃ middle heap l r w,
    let st := replaceHeap start heap
    allocateNatural start.host.runtime.heap a = .ok (middle,l) ∧
    allocateNatural middle b = .ok (heap,r) ∧
    heap.heapCursor = heapBase + naturalAllocationBytes a + naturalAllocationBytes b ∧
    LCNFEntryCondition spec (implementation test) [] cost rt (inputs a b) st w (params l r) ∧
    ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString st (params l r)
      (RefinedReturnPost (final test a b rt) (output test a b rt) .tobject []) ∧
    (∀ tail, Wasm.run 0 target.wasmModule 1 st (params l r ++ tail) hosts.env = .OutOfFuel) ∧
    (∀ gas tail, ∃ vs last,
      Wasm.run (gas+1) target.wasmModule 1 st (params l r ++ tail) hosts.env = .Success vs last ∧
      Success test a b rt st l r tail last vs)

/-- The same terminal state determines the exact named run and the
refinement at every caller suffix, with the charge paid after input setup. -/
theorem namedInvocation (row : Row test ctx sym fn target)
    (spec : Export test ctx sym fn target hosts)
    (same : spec.targetFunction = row.targetFunction) (root : spec.sourceResultKind = .tobject)
    (localEq : ctx.localKinds = bindings)
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    let start := initialStore sym target.wasmModule (handler test)
    let cost := price (answer test a b)
    ∃ middle heap l r w src,
      let st := replaceHeap start heap
      allocateNatural start.host.runtime.heap a = .ok (middle,l) ∧
      allocateNatural middle b = .ok (heap,r) ∧
      heap.heapCursor = heapBase + naturalAllocationBytes a + naturalAllocationBytes b ∧
      ValueRel w .tobject (.word32 l) (input a) ∧ ValueRel w .tobject (.word32 r) (input b) ∧
      LCNFEntryCondition spec (implementation test) [] cost {} (inputs a b) st w (params l r) ∧
      ExecSteps validationExternals 5 (initialState (program test) name #[input a,input b] {}) src ∧
      src.runtime = final test a b {} ∧ src.control = .yielded (output test a b {}) ∧
      src.frames = [] ∧ executeStep validationExternals src = .done (expected test a b {}) ∧
      (∀ k obs, runProgram k validationExternals (program test) name #[input a,input b] {} =
        .done obs ↔ 6 ≤ k ∧ obs = expected test a b {}) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
        st (params l r ++ tail) (fun last vs =>
          RefinedReturnPost src.runtime (output test a b {}) .tobject tail last vs ∧
          last.host.runtime.heap.heapCursor = heap.heapCursor + cost) := by
  obtain ⟨middle,heap,l,r,w,first,second,cursor,left,right,ready⟩ :=
    prepare row spec same ha hb
  have route := (path spec.contextProgram localEq ha hb (response test {} ha hb).2.1).1
  have paid : Rooted.PaidBody ctx (implementation test) spec.sourceResultKind {}
      (inputs a b) (code test) (final test a b {}) (output test a b {}) 4 (price (answer test a b)) :=
    root.symm ▸ route
  have start : executeStep validationExternals (initialState (program test) name #[input a,input b] {}) =
      .next (sourceCodeState ctx {} (inputs a b) (code test)) := by
    simp only [sourceCodeState, spec.contextProgram]
    rfl
  have priced : Rooted.Priced (code test) :=
    ⟨Or.inr ⟨symbol test, args test, rfl⟩, trivial⟩
  obtain ⟨src,steps,runtime,control,empty,done,runs,exported⟩ :=
    paid.named spec row.contextCaches ready start (included test) le_rfl priced
  rw [root] at exported
  exact ⟨middle,heap,l,r,w,src,first,second,cursor,left,right,ready,steps,runtime,
    control,empty,done,runs,exported⟩

theorem invocation (low : lowerSupported (program test) = .ok sym)
    (ad : FirTalos.adapt sym = .ok target) (res : resolveHosts sym = .ok hosts)
    (row : Row test ctx sym fn target) (spec : Export test ctx sym fn target hosts)
    (same : spec.targetFunction = row.targetFunction) (root : spec.sourceResultKind = .tobject)
    (localEq : ctx.localKinds = bindings)
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    Invocation spec a b := by
  let start := initialStore sym target.wasmModule (handler test)
  obtain ⟨middle,heap,l,r,w,src,first,second,cursor,left,right,ready,_,runtime,_,_,_,runs,exported⟩ :=
    namedInvocation row spec same root localEq ha hb
  have excluded := (path spec.contextProgram localEq ha hb (response test {} ha hb).2.2).2
  refine ⟨excluded,runs,middle,heap,l,r,w,first,second,cursor,ready,?_,?_⟩
  · have empty := exported []
    rw [runtime, List.append_nil] at empty
    obtain ⟨idx,found,n,run⟩ := empty
    refine ⟨idx,found,n,fun k enough => ?_⟩
    obtain ⟨vs,last,success,post,_⟩ := run k enough
    exact ⟨vs,last,success,post⟩
  have room : heap.AddressSpaceBudget (price (answer test a b)) := by
    have old := enough test ha hb
    have positive : 0 < heapBase := by decide
    exact ⟨by omega,by omega⟩
  have ok : heap.AddressSpaceBudget 0 := ⟨room.1,by have := room.2; omega⟩
  have raw := boundary (st := replaceHeap start heap) low ad res
    ready.2.cacheFrame.stateRelated.stateRelated.1 rfl left right ha hb ok
  refine ⟨fun tail => (raw 0 tail).1 rfl,?_⟩
  intro gas tail
  obtain ⟨_,_,existsRun,post⟩ := raw (gas+1) tail
  obtain ⟨vs,last,success⟩ := existsRun.mpr ⟨by omega, room.2⟩
  exact ⟨_,_,success,post _ _ success⟩

theorem generated (test : Test) :
    ∃ sym target hosts ctx fn,
      lowerSupported (program test) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      target.wasmModule.findExport name.toString = some 1 ∧
      ∃ spec : Export test ctx sym fn target hosts,
        ∀ a b, a ≤ 4294967295 → b ≤ 4294967295 → Invocation spec a b := by
  obtain ⟨sym,target,hosts,ctx,fn,low,valid,ad,res,row,spec,same,root,localEq⟩ := compiled test
  refine ⟨_,_,_,_,_,low,valid,ad,res,?_,spec,fun _ _ => invocation low ad res row spec same root localEq⟩
  rw [layout low ad]
  simp [physical, Wasm.Module.findExport]

/-! Run the selected export and read the two answers and final cursor from the store. -/

def execute? (test : Test) (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (gas a b : Nat) : Option (Int × Int × Nat) := do
  let start := initialStore sym target.wasmModule (handler test)
  let index ← target.wasmModule.findExport name.toString
  let (middle,l) ← (allocateNatural start.host.runtime.heap a).toOption
  let (heap,r) ← (allocateNatural middle b).toOption
  match Wasm.run gas target.wasmModule index (replaceHeap start heap) (params l r) hosts.env with
  | .Success vs last =>
    let returned ← read? test last vs
    let recorded ← last? test last
    return (returned, recorded, last.host.runtime.heap.heapCursor)
  | _ => none

def prediction (test : Test) (a b : Nat) :=
  let z := answer test a b
  (z, z, heapBase + naturalAllocationBytes a + naturalAllocationBytes b + price z)

theorem executes {spec : Export test ctx sym fn target hosts}
    (found : target.wasmModule.findExport name.toString = some 1)
    (run : Invocation spec a b) (gas : Nat) :
    execute? test sym target hosts gas a b =
      if gas = 0 then none else some (prediction test a b) := by
  obtain ⟨_,_,middle,heap,l,r,w,first,second,cursor,_,_,zero,positive⟩ := run
  simp only [execute?,found,first,second,Except.toOption,Option.bind_eq_bind,Option.bind]
  cases gas with
  | zero =>
    have ran := zero []
    rw [List.append_nil] at ran
    rw [ran]
    rfl
  | succ k =>
    obtain ⟨vs,last,ran,_,cost,read,trace,word,rfl,_⟩ := positive k []
    rw [List.append_nil] at ran
    change last.host.runtime.heap.heapCursor = heap.heapCursor + _ at cost
    rw [cursor] at cost
    simp only [ran, List.take_succ_cons, List.take_zero] at read ⊢
    rw [read,trace,cost]
    rfl

theorem executable (test : Test) :
    ∃ sym target hosts,
      lowerSupported (program test) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ gas a b, a ≤ 4294967295 → b ≤ 4294967295 →
        execute? test sym target hosts gas a b =
          if gas = 0 then none else some (prediction test a b) := by
  obtain ⟨_,_,_,_,_,low,valid,ad,res,found,_,invocations⟩ := generated test
  exact ⟨_,_,_,low,valid,ad,res,fun gas a b ha hb => executes found (invocations a b ha hb) gas⟩

theorem examples :
    prediction .plus 4294967295 1 = (4294967296,4294967296,1104) ∧
    prediction .cast 4294967295 1 = (4294967295,4294967295,1104) ∧
    prediction .neg 4294967295 1 = (1,1,1064) ∧
    prediction .add 4294967295 1 = (0,0,1064) ∧
    prediction .sub 4294967295 1 = (-2,-2,1104) ∧
    prediction .add 2147483648 2147483648 = (-4294967296,-4294967296,1144) := by
  decide

end FirBlueprint.Targets.TaggedCalls
