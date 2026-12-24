import FirTalos.HostedClosureUnaryBehavior
import FirTalos.HostedClosureOwnership

/-!
# Returning a partial application from the hosted machine

The entry stores its sole argument in a fresh closure. Its generated code
has a single local for the result. The proof allows every legal heap cursor,
including the case where allocation produces a finite exhaustion witness.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


open Fir.Compiler.Primitives
open UnaryClosure
open private execute_return from FirTalos.HostedReturn
open private genuineCaches_of_persistentPreserved from FirTalos.HostedBalancedRC

namespace ReturnedClosure

variable {mod : Spec.Module} {entries : Array Name} {entry f : Name} {arity : Nat}
  {art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry}
  {input : SourceInput} {init : TargetInit} {x : Spec.Value .bits32}
  {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {p : Spec.Param}

def program (id : Nat) : Wasm.Program :=
  [.localGet 0,.call id,.localSet 1,.localGet 1,.ret]

structure Routed (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (f : Name) (arity : Nat) : Prop where
  empty : art.artifact.symbolic.initializers = #[]
  hosts : ∃ hosts, FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts
  shape : (f,#[.tobject]) ∈ moduleClosures art.artifact.symbolic
  code : ∃ fn id, art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some fn ∧
    fn.locals = [.i32] ∧ fn.body = program id ∧
    callIndex? art.artifact.symbolic
      (.runtime (.partialApply f arity 1 #[.tobject] .object)) = some id

theorem Routed.behavior
    (route : Routed art f arity) (more : 1 < arity) (fits : arity < UInt32.size)
    (args : input.args = #[x]) (typed : x.matchesType .tobject = true)
    (services : HostServices) (tgt : TargetOracle)
    (start : RelatedStart (HeapRel (.ofModule art.artifact.symbolic)) art input init) :
    Outcome art input init services tgt (Spec.alloc input.rt.heap (.closure f arity #[x])) := by
  obtain ⟨empty,⟨hosts,resolved⟩,shape,fn,id,selected,locals,body,call⟩ := route
  apply outcome_of_run empty resolved selected args typed services tgt start
  intro m arg initial val store first wm caches image
  let ls : Wasm.Locals := ⟨[word arg],[.i32 0],[]⟩
  let machine := returnMachine (fun _ => caches) (services.trap tgt) wm hosts.env
  have atEntry : first = ⟨store,.running ls (program id),[]⟩ := by
    simp only [first,entryFrame,entryLocals,Wasm.Function.toLocals,initial,locals,body]
    rfl
  have reached : atTime machine first 1 =
      .inr ⟨store,.running {ls with values := [word arg]} [.call id,.localSet 1,.localGet 1,.ret],
        []⟩ := by
    have atZero : atTime machine first 0 = .inr ⟨store,.running ls (program id),[]⟩ :=
      congrArg Sum.inr atEntry
    rw [atTime_succ,atZero]
    simp [program,machine,returnMachine,targetStepWithTerminal,hostedAtomic,Wasm.execOne.eq_def,
      ls,Wasm.Locals.get]
  have caps : Captures m #[.tobject] #[x] #[.word32 arg] := by
    refine ⟨rfl,rfl,?_⟩
    intro i k y hk hy
    cases i with
    | zero =>
      simp at hk hy
      subst k y
      exact ⟨rfl,arg,rfl,val⟩
    | succ => simp at hk
  have decode : decodePhysicalLanes 0 [.tobject] [word arg] = .ok [.word32 arg] := by
    simp [word,decodePhysicalLanes,decodePhysicalLane,AbiKind.valueType,Word32.ofUInt32_ofNat_value,
      bind,Except.bind,pure,Except.pure]
  rcases partialApply_at (ls := ls) (args := [word arg])
      (rest := [.localSet 1,.localGet 1,.ret]) (frames := [])
      (cache := fun _ => caches) (trap := services.trap tgt)
      art.artifact.adaptedFromSource resolved call rfl rfl rfl image shape caps more fits
      rfl rfl decode reached with
    ⟨mem,a,ext,heap,out,_,returned⟩ | cut
  · let bound : Wasm.Locals := ⟨[word arg],[word a],[]⟩
    have atRet : atTime machine first 3 =
        .inr ⟨replaceHeap store mem,.running bound [.localGet 1,.ret],[]⟩ := by
      rw [atTime_succ,returned]
      simp [machine,returnMachine,targetStepWithTerminal,hostedAtomic,Wasm.execOne.eq_def,
        bound,ls,word,Wasm.Locals.set?]
    exact .inl ⟨_,mem,_,7,ext,heap,out,execute_return (c := .word32 a) atRet rfl rfl⟩
  · exact .inr ⟨_,cut,by rw [heapBytes_alloc]⟩

theorem preserve
    (found : mod.program.findDecl? entry = some decl)
    (unary : decl.params = #[p]) (own : p.borrow = false)
    (args : input.args = #[x])
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (genuine : GenuineCaches mod oracle input.rt)
    (formed : Spec.ObjectWF mod (.closure f arity #[x])) :
    let ret := Spec.alloc input.rt.heap (.closure f arity #[x])
    Spec.Owned mod ⟨.ret ret.2,[],{input.rt with heap := ret.1}⟩ [] Spec.noSlots input.base ∧
      GenuineCaches mod oracle {input.rt with heap := ret.1} := by
  constructor
  · apply pap_allocation_return_owned initial _ formed
    have roots := start_roots_shares_of_unborrowed (args := input.args)
      (base := input.base) (rt := input.rt) found (by simp [unary,own]) (by rw [args,unary]; rfl)
    exact roots.trans (by rw [args])
  · apply genuineCaches_of_persistentPreserved (rt := input.rt)
      (finalRt := {input.rt with heap := (Spec.alloc input.rt.heap (.closure f arity #[x])).1})
      initial.heap genuine rfl
    intro i c old _ _
    have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp old).1
    simp [Spec.alloc,Array.getElem?_push,ne,old]

end ReturnedClosure
end FirTalos.HostedSteps
