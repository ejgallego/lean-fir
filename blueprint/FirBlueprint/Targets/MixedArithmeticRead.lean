import FirBlueprint.Targets.MixedArithmeticExport

/-! Check the actual event names and decode all five results from final linear memory. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts
open private validationExternals from Fir.Validation.LCNF

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.TaggedCalls

namespace FirBlueprint.Targets.MixedArithmetic

variable {ctx : Fir.Wasm.Context} {a b : Nat}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts}

def event? (c : ConcreteRuntimeState) (idx : Nat) (test : Test) : Option Int := do
  let e ← c.trace[idx]?
  guard (e.name == symbol test)
  match test with
  | .plus => (decodeNaturalLane c.heap e.result).toOption.map Int.ofNat
  | _ => (Signed.read c.heap e.result).toOption

def inspect? (c : ConcreteRuntimeState) : Option (List Int) := do
  guard (c.trace.size == 5)
  return [← event? c 0 .plus, ← event? c 1 .cast, ← event? c 2 .neg,
    ← event? c 3 .sub, ← event? c 4 .add]

def history (z : Int) := [z,z,-z,-z-z,-z]

theorem inspect {c : ConcreteRuntimeState} {w : RefinementWitness}
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    (rel : ConcreteRuntimeRel c w (prediction a b).runtime) :
    inspect? c = some (history ↑(a+b)) := by
  have size : c.trace.size = 5 := rel.trace.size
  have get {i : Nat} {e : ExternalEvent} (h : i < 5) (found : (events a b)[i]? = some e) :
      ∃ ce, c.trace[i]? = some ce ∧ ConcreteExternalEventRel w ce e := by
    have haveIt := Array.getElem?_eq_getElem (show i < c.trace.size by omega)
    exact ⟨_,haveIt,rel.trace.events i _ _ haveIt found⟩
  have first : event? c 0 .plus = some ↑(a+b) := by
    obtain ⟨ce,at0,event⟩ := get (i := 0) (e := ⟨``Nat.add,parameters a b,(s1 a b).value⟩)
      (by decide) rfl
    have small : a+b ≤ maxTaggedPayload := by unfold maxTaggedPayload; omega
    have tag : (s1 a b).value = input (a+b) := by
      change (literal {} (.nat (a+b))).2 = _
      rw [literal,ite_eq_left small]; rfl
    have arg : NatArgument (prediction a b).runtime (input (a+b)) (a+b) := by
      have n := NatArgument.tagged (before := (prediction a b).runtime) (UInt64.ofNat (a+b))
      rw [show (UInt64.ofNat (a+b)).toNat = a+b by simp; omega] at n
      exact n
    have result : ValueRel w ce.resultKind ce.result (s1 a b).value := event.result
    rw [tag] at result
    have wide : ValueRel w .tobject ce.result (input (a+b)) := by
      generalize ce.resultKind = k at result
      generalize ce.result = lane at *
      cases result with
      | tagged t => exact .tobject (.tagged t)
      | tobject t => exact .tobject t
    have ok := decodeNaturalLane_refines rel.heap wide arg
    simp [event?,at0,event.name,ok,Except.toOption,symbol]
  have entry (i : Nat) (test : Test) (args : Array Value) (v : Value) (z : Int)
      (h : i < 5) (ne : test ≠ .plus)
      (found : (events a b)[i]? = some ⟨symbol test,args,v⟩)
      (arg : Signed.Argument (prediction a b).runtime v z) : event? c i test = some z := by
    obtain ⟨ce,atI,ev⟩ := get h found
    have ok := Signed.read_refines rel.heap ev.result arg
    cases test <;> first | contradiction | simp [event?,atI,ev.name,ok,Except.toOption]
  obtain ⟨p,n,d,r⟩ := retained a b
  have second := entry 1 .cast #[(s1 a b).value] _ _ (by decide) (by intro h; cases h) rfl p
  have third := entry 2 .neg #[(s2 a b).value] _ _ (by decide) (by intro h; cases h) rfl n
  have fourth := entry 3 .sub #[(s3 a b).value,(s2 a b).value] _ _ (by decide)
    (by intro h; cases h) rfl d
  have fifth := entry 4 .add #[(s4 a b).value,(s2 a b).value] _ _ (by decide)
    (by intro h; cases h) rfl r
  simp [inspect?,size,first,second,third,fourth,fifth,history]

/-! Run the selected export and read both the result and the complete history. -/

def execute? (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts)
    (gas a b : Nat) : Option (Int × List Int × Nat) := do
  let start := initialStore symbolic target.wasmModule NumericBody.provider
  let index ← target.wasmModule.findExport name.toString
  let (middle,l) ← (allocateNatural start.host.runtime.heap a).toOption
  let (heap,r) ← (allocateNatural middle b).toOption
  match Wasm.run gas target.wasmModule index (replaceHeap start heap) (params l r) hosts.env with
  | .Success vs last =>
    let returned ← read? .add last vs
    let recorded ← inspect? last.host.runtime
    return (returned, recorded, last.host.runtime.heap.heapCursor)
  | _ => none

def endCursor (a b : Nat) :=
  heapBase + naturalAllocationBytes a + naturalAllocationBytes b + cost (a+b)

theorem executes {spec : Compiled ctx fn target hosts} (layout : target.wasmModule = physical)
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) (run : Invocation spec a b) (gas : Nat) :
    execute? target hosts gas a b =
      if gas = 0 then none else some (-↑(a+b),history ↑(a+b),endCursor a b) := by
  obtain ⟨_,_,_,middle,heap,l,r,w,first,second,start,_,zero,positive⟩ := run
  have found : target.wasmModule.findExport name.toString = some 5 := by
    rw [layout]; simp [physical,Wasm.Module.findExport]
  simp only [execute?,found,first,second,Except.toOption,Option.bind_eq_bind,Option.bind]
  cases gas with
  | zero => rw [zero]; rfl
  | succ k =>
    obtain ⟨vs,last,success,⟨⟨_,_,rel,_⟩,moved⟩,decoded⟩ := positive k
    change last.host.runtime.heap.heapCursor = heap.heapCursor + cost (a+b) at moved
    simp [success,decoded,inspect ha hb rel,moved,start,endCursor]

theorem agreement :
    ∃ target hosts,
      lowerSupported prog = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ a b, a ≤ 4294967295 → b ≤ 4294967295 →
        let result := prediction a b
        (∀ fuel obs, runProgram fuel validationExternals prog name (parameters a b) {} = .done obs ↔
          18 ≤ fuel ∧ obs = ReturnedObservation result.runtime result.value) ∧
        Signed.Argument result.runtime result.value (-↑(a+b)) ∧
        result.runtime.nextLocation = count (a+b) ∧ result.bytes = cost (a+b) ∧
        ∀ gas, execute? target hosts gas a b =
          if gas = 0 then none else some (-↑(a+b),history ↑(a+b),endCursor a b) := by
  obtain ⟨t,hs,ctx,fn,ad,res,layout,spec,all⟩ := generated
  refine ⟨_,_,lowered,checked,ad,res,?_⟩
  intro a b ha hb
  have run := all a b ha hb
  exact ⟨run.2.2.1,value a b,cursor ha hb,rfl,executes layout ha hb run⟩

end FirBlueprint.Targets.MixedArithmetic
