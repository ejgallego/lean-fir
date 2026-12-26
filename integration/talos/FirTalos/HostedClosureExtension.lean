import FirTalos.HostedClosureTransfer

/-!
# Repacking a partial application

A new closure stores the old snapshot followed by the supplied arguments.
The emitted descriptor is for this combined array. The available charge
covers a new block without recovering space from the consumed closure.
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
  {site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before}
  {kinds : Array AbiKind}

/-- Each word has the same address map and index as its source value
before any attempt to allocate the extended block. A slot that was erased
stays erased. -/
theorem ClosureTransfer.combined (t : ClosureTransfer site mod next)
    (within : t.fixed.size + site.args.size ≤ t.arity)
    (count : t.fixed.size + site.args.size = kinds.size)
    (objects : ∀ k ∈ kinds.toList, k.isObjectField = true)
    (erased : ∀ (i : Nat) k, t.ks[i]? = some .erased → kinds[i]? = some k → k = .erased) :
    Captures site.am kinds (t.fixed ++ site.args)
      (t.lanes ++ site.args.map (fun v => LaneValue.word32 (wordOf site.am v))) := by
  obtain ⟨_,_,_,values⟩ := (site.image.arguments (raw := raw) (fun _ _ => trivial)).fields
    site.mapped (t.objects within)
  refine ⟨by simp [count],by simp [t.captures.size],?_⟩
  intro i k v hk hv
  refine ⟨objects k (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hk)),?_⟩
  by_cases old : i < t.fixed.size
  · rw [Array.getElem?_append_left old] at hv
    have present : i < t.ks.size := by rwa [t.captures.count]
    obtain ⟨_,w,read,rel⟩ :=
      t.captures.slot i _ v (Array.getElem?_eq_getElem present) hv
    rw [Array.getElem?_append_left (show i < t.lanes.size by rwa [t.captures.size])]
    refine ⟨w,read,rel.elim .inl fun ⟨old,zero,plain⟩ => .inr ⟨?_,zero,plain⟩⟩
    exact erased i k (by rw [Array.getElem?_eq_getElem present,old]) hk
  · rw [Array.getElem?_append_right (Nat.le_of_not_gt old)] at hv
    obtain ⟨w,atWord,rel⟩ := values _ _ hv
    simp only [Array.toArray_toList,Array.getElem?_map,hv,Option.map_some,Option.some.injEq]
      at atWord
    refine ⟨w,?_,.inl rel⟩
    rw [Array.getElem?_append_right (by rw [t.captures.size]; omega),t.captures.size]
    simp [hv,atWord]

theorem ClosureTransfer.allocateExtension (t : ClosureTransfer site mod next)
    (less : t.fixed.size + site.args.size < t.arity)
    (count : t.fixed.size + site.args.size = kinds.size)
    (objects : ∀ k ∈ kinds.toList, k.isObjectField = true)
    (erased : ∀ (i : Nat) k, t.ks[i]? = some .erased → kinds[i]? = some k → k = .erased)
    (keys : table.resolves t.f kinds = true)
    (room : heapBase + heapBytes next.rt.heap ≤ wordModulus) :
    let all := t.fixed ++ site.args
    let result := Spec.alloc t.heap (.closure t.f t.arity all)
    ∃ mem ptr am, allocateClosure t.mem table.dispatch table.descriptors t.f t.arity kinds
        (t.lanes ++ site.args.map (fun v => LaneValue.word32 (wordOf site.am v))) = .ok (mem,ptr) ∧
      site.am.Extends am ∧ HeapRel table result.1 mem am ∧
      SpecValueRel am (.word32 ptr) result.2 ∧ WithinCharge mem result.1 := by
  have atRet := t.under less
  have h := congrArg (fun s => s.rt.heap) atRet
  rw [h] at room
  simpa only using t.related.closure_of_captures t.charge
    (t.combined (Nat.le_of_lt less) count objects erased) keys
    (by simpa using less) t.arityFits room

/-- The returned pointer passes an object or boxed let binder unchanged. -/
theorem ClosureTransfer.resume (t : ClosureTransfer site mod next)
    (less : t.fixed.size + site.args.size < t.arity)
    (obj : site.ty = .object ∨ site.ty = .tobject)
    (policy : Spec.ExclusivityPolicy .bits32) (oracle : Spec.ExternalOracle .bits32) :
    let all := t.fixed ++ site.args
    let result := Spec.alloc t.heap (.closure t.f t.arity all)
    Spec.step mod policy oracle next =
      .inr ⟨.code (Spec.boundScope sc d.fvarId result.2) tail,saved,
        {rt with heap := result.1}⟩ := by
  have atRet := t.under less
  let result := Spec.alloc t.heap (.closure t.f t.arity (t.fixed ++ site.args))
  have run : Spec.step mod policy oracle
      ⟨.ret result.2,.bind sc d.fvarId site.ty tail :: saved,{rt with heap := result.1}⟩ =
      .inr ⟨.code (Spec.boundScope sc d.fvarId result.2) tail,saved,
        {rt with heap := result.1}⟩ := by
    rcases obj with eq | eq <;> rw [eq] <;> rfl
  exact (congrArg (Spec.step mod policy oracle) atRet).trans run

end FirTalos.HostedSteps
