import FirTalos.HostedClosureUnary

/-!
# Final ownership after a unary closure application

On the identity path the argument becomes the result. On the partial path
its share moves into a newly allocated capture. Both paths leave the empty
closure dead, with no outgoing live edges or open slots.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


namespace UnaryClosure
open Fir.LeanIR.Spec
open private PersistentPreserved genuineCaches_of_persistentPreserved from
  FirTalos.HostedBalancedRC

variable {mod : Spec.Module} {entry f : Name} {arity : Nat} {x : Spec.Value .bits32}
  {decl : Spec.Decl} {p : Spec.Param} {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}

private theorem maintained_retired
    {h : Spec.Heap .bits32} {r : Shares}
    (old : Maintained mod h noSlots r) :
    Maintained mod (retireFresh h f arity #[]) noSlots r := by
  constructor
  · intro l
    have slots : slotCount (retireFresh h f arity #[]) noSlots l = slotCount h noSlots l := by
      simp only [retireFresh,slotCount,Array.size_push,List.range_succ,List.map_append,
        List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      rw [Array.getElem?_push,ite_eq_left rfl]
      simp only [outgoing,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt (List.mem_range.mp hj))]
    have prev := old.account l
    rw [slots,retireFresh,Array.getElem?_push]
    split
    next eq =>
      subst l
      rw [Array.getElem?_eq_none (Nat.le_refl _)] at prev
      exact prev
    · exact prev
  · obtain ⟨rank,edges⟩ := old.forest
    refine ⟨rank,fun i c j v l e lc ev cl ptr => ?_⟩
    rw [retireFresh,Array.getElem?_push] at e
    split at e
    · cases e; contradiction
    · obtain ⟨lt,per⟩ := edges i c j v l e lc ev cl ptr
      exact ⟨lt,fun pc => (per pc).push⟩

private theorem shares_return {base : List Spec.Location} (v : Spec.Value .bits32) :
    (({owned := base} : Roots).add v false).shares = pay (fun i => base.count i) v := by
  apply tokenShares (r := {owned := base})
  cases h : v.loc? <;> simp [Roots.add,tokens,h]

private theorem result_paid
    {h : Spec.Heap .bits32} {base : List Spec.Location}
    (old : Maintained mod h noSlots (pay (fun i => base.count i) x))
    (formed : 1 < arity → ObjectWF mod (.closure f arity #[x])) :
    let ret := result h f arity x
    Maintained mod ret.1 noSlots (pay (fun i => base.count i) ret.2) := by
  have retired := maintained_retired (f := f) (arity := arity) old
  simp only [result]
  split
  next more =>
    have paid : Maintained mod (retireFresh h f arity #[]) noSlots
        (give (fun i => base.count i) (HeapObject.closure f arity #[x]).fields.toList) := by
      simpa [HeapObject.fields,give_cons] using retired
    exact paid.alloc (formed more) (fun _ => rfl)
  · exact retired

theorem resultOwned
    (found : mod.program.findDecl? entry = some decl)
    (unary : decl.params = #[p]) (own : p.borrow = false)
    (args : input.args = #[x])
    (started : Owned mod (Spec.start mod entry input.args input.rt) [] noSlots input.base)
    (formed : 1 < arity → ObjectWF mod (.closure f arity #[x])) :
    let ret := result input.rt.heap f arity x
    Owned mod ⟨.ret ret.2,[],{input.rt with heap := ret.1}⟩ [] noSlots input.base := by
  let ret := result input.rt.heap f arity x
  have paid : Maintained mod input.rt.heap noSlots (pay (fun i => input.base.count i) x) := by
    have before := started.heap.maintained
    change Maintained mod input.rt.heap noSlots
      (Roots.arguments {owned := input.base} mod entry input.args).shares at before
    simp only [args,Roots.arguments,found,unary] at before
    rw [← Array.foldl_toList,Array.toList_zip] at before
    simp only [List.zip_cons_cons,List.zip_nil_left,
      List.foldl_cons,List.foldl_nil] at before
    rwa [own,shares_return] at before
  have after := result_paid (base := input.base) paid formed
  have gl : Globals input.rt := started.heap.global
  refine ⟨rfl,?_⟩
  change Ownership mod {input.rt with heap := ret.1}
    (({owned := input.base} : Roots).add ret.2 false) noSlots
  refine Maintained.ownership ?_ ?_ (gl.move rfl ?_)
  · rw [shares_return]
    exact after
  · constructor
    · intro i
      cases e : ret.2.loc? <;> simp [Roots.add,e]
    · intro i j hj
      contradiction
  · intro i live
    change Permanent ret.1 i
    simp only [ret,result]
    split
    · exact live.push.push
    · exact live.push

theorem resultGenuine
    (started : Owned mod (Spec.start mod entry input.args input.rt) [] noSlots input.base)
    (caches : GenuineCaches mod oracle input.rt) :
    GenuineCaches mod oracle {input.rt with heap := (result input.rt.heap f arity x).1} := by
  apply genuineCaches_of_persistentPreserved (rt := input.rt)
    (finalRt := {input.rt with heap := (result input.rt.heap f arity x).1}) started.heap caches rfl
  intro i c old _ _
  have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp old).1
  have ne' : i ≠ input.rt.heap.size + 1 := by
    exact Nat.ne_of_lt (Nat.lt_succ_of_lt (Array.getElem?_eq_some_iff.mp old).choose)
  unfold result
  dsimp only
  split <;> simp [retireFresh,Spec.alloc,Array.getElem?_push,ne,ne',old]

end UnaryClosure
end FirTalos.HostedSteps
