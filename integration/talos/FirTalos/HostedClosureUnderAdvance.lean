import FirTalos.HostedClosureDispatchSite
import FirTalos.HostedClosureUnder

/-!
# Resuming the caller after extending a partial application

Follow the generated chain, project the old captures, append the supplied
arguments and allocate the longer closure. The match consumes the old
closure before allocation and the source return is bound in the caller.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {source : Fir.Wasm.Module} {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {d : LCNF.LetDecl .impure} {x : FVarId} {raw : Array Spec.Arg}
  {tail : Spec.Code} {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
  {saved : List (Spec.Frame .bits32)} {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
  {policy : Spec.ExclusivityPolicy .bits32} {pending next : Spec.State .bits32}
  {seed m : AddrMap} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
  {table : ClosureTables} {code : List Fir.Wasm.Instruction} {program : Wasm.Program}
  {site : ClosureSite (.ofModule source) seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before}
  {kinds : Array AbiKind}


open private split_program reenter from FirTalos.HostedContinuation

variable {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {start : StructuredWasmState Host} {time : Nat} {spell : Name → String}

set_option maxHeartbeats 1000000 in
theorem CodeImage.advanceUnder
    (current : CodeImage mod (.ofModule source) seed ctx source fn labels stack outer frames view event
      ⟨.code sc (.let d tail),saved,rt⟩ before)
    {roots : Spec.Roots} {v : Spec.Value .bits32}
    (rhs : d.value = .fvar x raw) (nonempty : raw.isEmpty = false)
    (wf : Spec.HeapWF mod rt roots)
    (suspend : Spec.step mod policy oracle ⟨.code sc (.let d tail),saved,rt⟩ = .inr pending)
    (step : Spec.step mod policy oracle pending = .inr next)
    (returned : next.control = .ret v)
    (supported : ∀ (site : ClosureSite (.ofModule source) seed ctx source fn labels stack outer
        frames sc d tail x raw rt saved pending before) (t : ClosureTransfer site mod next),
      ∃ kinds, t.Eligible kinds ∧ (site.ty = .object ∨ site.ty = .tobject) ∧
        site.resultKind.isObjectLike = true ∧ ProjectionKinds t.ks kinds ∧
        (∀ k ∈ (kinds.extract 0 (t.fixed.size + site.args.size)).toList, k.isObjectField = true) ∧
        (t.f,kinds.extract 0 (t.fixed.size + site.args.size)) ∈ moduleClosures source)
    (room : heapBase + heapBytes next.rt.heap ≤ wordModulus)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (dispatchEq : before.store.host.closureDispatch = source.closureDispatch)
    (descriptors : before.store.host.closureDescriptors = source.closureDescriptors)
    (clean : before.store.host.failure? = none)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr before) :
    ∃ src n after, Spec.step mod policy oracle next = .inr src ∧ time < n ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start n = .inr after ∧
      CodeImage mod (.ofModule source) seed ctx source fn labels stack outer frames view event
        src after := by
  obtain ⟨site⟩ := current.closureSite rhs nonempty suspend step
  obtain ⟨t⟩ := site.consume wf step
  have less := t.less_of_ret returned
  obtain ⟨kinds,abi,obj,returns,fit,fields,shape⟩ := supported site t
  have branch := t.underBranch abi less returns
  obtain ⟨depth,body,emitted,run⟩ := t.dispatch adapted resolved dispatchEq descriptors
    clean branch reached
  obtain ⟨_,call,parts,partialEq,rfl⟩ := split_program emitted
  obtain ⟨fixed,args,projected,loaded,rfl⟩ := split_program parts
  let all := t.fixed ++ site.args
  let combined := kinds.extract 0 (t.fixed.size + site.args.size)
  have len : t.fixed.size + site.args.size = combined.size := by
    simp [combined,abi.count,Nat.le_of_lt less]
  obtain ⟨mem,ptr,am,allocated,ext,heap,val,charge⟩ :=
    t.allocateExtension less len fields (fun _ _ atKind _ => absurd rfl (fit.kept atKind))
      (mem_moduleClosures.mp shape).2 room
  rw [← t.nameEq] at partialEq
  have snap : t.afterMatch.host.closureApplication? =
      some ⟨site.ptr,t.decl.name,t.arity,t.ks,t.lanes⟩ := by rw [t.nameEq]; rfl
  have alloc : allocateClosure t.afterMatch.host.runtime.heap source.closureDispatch
      source.closureDescriptors t.decl.name t.arity combined
      (closurePartialLanes site.am t.lanes site.args) = .ok (mem,ptr) := by
    rw [t.nameEq,closurePartialLanes_eq_append t.captures]
    exact allocated
  have startBody : atTime (returnMachine cache trap target.wasmModule hosts.env) start
      (time + 3 * (depth + 1)) = .inr ⟨t.afterMatch,.running site.ls (fixed ++ args ++ call),
        List.replicate depth (.label 0 stack []) ++
          [.label 0 stack (.localGet site.dest :: .localSet site.dest :: (site.last ++ outer))] ++
            frames⟩ := by
    simpa only [ClosureSite.branchFrames,List.append_assoc,List.singleton_append] using run
  obtain ⟨out,_,_,_,_,_,_,update,pars,locals,values,done⟩ :=
    closureUnderCandidate_body_segment (depth := depth) (outer := site.last ++ outer)
      (base := stack) (localsTarget := site.ls)
      site.compiled (site.image.arguments (fun _ _ => trivial)) site.mapped
      (t.objects (Nat.le_of_lt less)) loaded t.captures fit snap rfl site.located
      site.physical adapted resolved projected partialEq dispatchEq descriptors len len fields
      alloc site.image.shape site.wordMap (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      site.resultSlot site.stackEq startBody
  let result := Spec.alloc t.heap (.closure t.f t.arity all)
  let after : StructuredWasmState Host :=
    ⟨replaceHeap t.afterMatch mem,.running out (site.last ++ outer),frames⟩
  let src : Spec.State .bits32 :=
    ⟨.code (Spec.boundScope sc d.fvarId result.2) tail,saved,{rt with heap := result.1}⟩
  have binding : BindingAfter (.ofModule source) ⟨.code sc (.let d tail),saved,rt⟩
      sc d.fvarId tail site.am (fun _ => True) fn t.afterMatch site.ls
      (site.last ++ outer) frames src after :=
    ⟨result.2,out,am,rfl,rfl,rfl,values.trans site.stackEq.symm,.inr rfl,ext,heap,charge,
      ⟨site.image.assign site.resultSlot ext val update pars locals⟩⟩
  refine ⟨src,_,after,t.resume less obj policy oracle,?_,done,?_⟩
  · omega
  · exact reenter (decl := d) (initial := t.afterMatch) current.trace current.world site.continuation site.adapted
      site.stackEq site.extendsSeed binding

end FirTalos.HostedSteps
