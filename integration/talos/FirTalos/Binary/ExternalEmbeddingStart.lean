module

public import FirTalos.Binary.ExternalEmbedding

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

private def initialRenaming (h : H) : Renaming where
  pairs i j := i = j ∧ i < h.size
  unique := by
    intro x y z xy xz
    exact xy.1.symm.trans xz.1
  injective := by
    intro x y z xz yz
    exact xz.1.trans yz.1.symm

private theorem valueSelf {m : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} (_own : Spec.Ownership m rt roots Spec.noSlots)
    (v : Val)
    (live : ∀ l, Spec.pointsTo v l → Spec.LiveAt rt.heap l) :
    V (initialRenaming rt.heap) v v := by
  cases v with
  | erased => exact .erased
  | scalar x => exact .scalar x
  | object ref =>
    cases ref with
    | tagged n bound => exact .tagged n bound
    | heap l =>
      obtain ⟨c, heapAt, _⟩ := live l rfl
      exact .heap ⟨rfl, (Array.getElem?_eq_some_iff.mp heapAt).1⟩

private theorem fieldLive {m : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} (own : Spec.Ownership m rt roots Spec.noSlots)
    {i : Nat} {c : Cell} (heapAt : rt.heap[i]? = some c) (live : c.live = true)
    {v : Val} (member : v ∈ c.object.fields) :
    ∀ l, Spec.pointsTo v l → Spec.LiveAt rt.heap l := by
  intro l points
  cases v with
  | erased => simp [Spec.pointsTo, Spec.Value.loc?] at points
  | scalar x => simp [Spec.pointsTo, Spec.Value.loc?] at points
  | object ref =>
    cases ref with
    | tagged n bound => simp [Spec.pointsTo, Spec.Value.loc?] at points
    | heap child =>
      have childEq : child = l := by
        simpa [Spec.pointsTo, Spec.Value.loc?] using points
      subst l
      obtain ⟨j, jLt, valueAt⟩ := Array.mem_iff_getElem.mp member
      have fieldAt : c.object.fields[j]? = some (.object (.heap child)) := by
        rw [Array.getElem?_eq_getElem jLt]
        simpa using valueAt
      obtain ⟨rank, graph⟩ := own.graph
      obtain ⟨childCell, childAt, childLive, _, _⟩ :=
        graph i c j (.object (.heap child)) child heapAt live fieldAt rfl rfl
      exact ⟨childCell, childAt, childLive⟩

private theorem fieldsSelf {m : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} (own : Spec.Ownership m rt roots Spec.noSlots)
    {i : Nat} {c : Cell} (heapAt : rt.heap[i]? = some c) (live : c.live = true)
    (xs : Array Val) (members : ∀ v, v ∈ xs → v ∈ c.object.fields) :
    Vs (initialRenaming rt.heap) xs xs := by
  refine ⟨rfl, ?_⟩
  intro j jLt _
  apply valueSelf own
  intro l points
  exact fieldLive own heapAt live (members xs[j] (Array.getElem_mem jLt)) l points

private theorem objectSelf {m : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} (own : Spec.Ownership m rt roots Spec.noSlots)
    {i : Nat} {c : Cell} (heapAt : rt.heap[i]? = some c) (live : c.live = true)
    : ObjRel (initialRenaming rt.heap) c.object c.object := by
  cases obj : c.object with
  | ctor ctor =>
    have fields : Vs (initialRenaming rt.heap) ctor.objectFields ctor.objectFields := by
      apply fieldsSelf own heapAt live
      · intro v member
        simpa [obj, Spec.HeapObject.fields] using member
    exact .ctor ⟨rfl, fields, rfl, rfl⟩
  | closure f n xs =>
    have fields : Vs (initialRenaming rt.heap) xs xs := by
      apply fieldsSelf own heapAt live
      · intro v member
        simpa [obj, Spec.HeapObject.fields] using member
    exact .closure f n fields
  | array xs =>
    have fields : Vs (initialRenaming rt.heap) xs xs := by
      apply fieldsSelf own heapAt live
      · intro v member
        simpa [obj, Spec.HeapObject.fields] using member
    exact .array fields
  | boxed scalar => exact .boxed scalar
  | string string => exact .string string
  | natural natural => exact .natural natural
  | integer integer => exact .integer integer
  | byteArray bytes => exact .byteArray bytes
  | «opaque» opaqueObj => exact .opaque_ opaqueObj

private theorem cellSelf {m : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} (own : Spec.Ownership m rt roots Spec.noSlots)
    {i : Nat} {c : Cell} (heapAt : rt.heap[i]? = some c) :
    CellRel (initialRenaming rt.heap) c c := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro live
  exact objectSelf own heapAt live

private theorem heapsSelf {m : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} (own : Spec.Ownership m rt roots Spec.noSlots) :
    Heaps (initialRenaming rt.heap) rt.heap rt.heap := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_⟩
  · intro i iLt
    exact ⟨i, rfl, iLt⟩
  · intro i j pair
    have iLt : i < rt.heap.size := pair.2
    have same : i = j := pair.1
    subst j
    have heapAt : rt.heap[i]? = some (rt.heap[i]'iLt) := Array.getElem?_eq_getElem iLt
    exact ⟨rt.heap[i]'iLt, rt.heap[i]'iLt, heapAt, heapAt,
      cellSelf own heapAt⟩

private theorem globalsSelfAux {m : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} (own : Spec.Ownership m rt roots Spec.noSlots) :
    ∀ xs : List (Name × Val), (∀ p ∈ xs, p ∈ rt.globals) →
      Globals (initialRenaming rt.heap) xs xs := by
  intro xs
  induction xs with
  | nil => intro _; exact .nil
  | cons entry rest ih =>
    intro included
    rcases entry with ⟨name, value⟩
    refine .cons ⟨rfl, ?_⟩ (ih (fun p member => included p (List.mem_cons_of_mem _ member)))
    apply valueSelf own
    intro l points
    obtain ⟨cell, heapAt, live, _⟩ :=
      own.global (name, value) (included (name, value) (by simp)) l points
    exact ⟨cell, heapAt, live⟩

private theorem globalsSelf {m : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} (own : Spec.Ownership m rt roots Spec.noSlots) :
    Globals (initialRenaming rt.heap) rt.globals rt.globals :=
  globalsSelfAux own rt.globals (fun _ member => member)

private theorem argsSelf {m : Spec.Module} {input : SourceInput} {roots : Spec.Roots}
    (own : Spec.Ownership m input.rt roots Spec.noSlots)
    (argLive : ∀ v ∈ input.args.toList, ∀ l, Spec.pointsTo v l →
      Spec.LiveAt input.rt.heap l) :
    Vs (initialRenaming input.rt.heap) input.args input.args := by
  refine ⟨rfl, ?_⟩
  intro i iLt _
  apply valueSelf own
  intro l points
  have inputLive := argLive input.args[i]
    (Array.mem_toList_iff.mpr (Array.getElem_mem iLt)) l points
  exact inputLive

/-- Starting from the same legal input, equality on the initial heap is a
partial injective embedding of the initial specification state in itself. -/
theorem start_related {m : Spec.Module} {entry : Name} {slots : List Name}
    {src : Spec.ExternalOracle .bits32} {HeapRel : HeapRelation}
    {Abi : Type} {AbiMatches : Abi → Spec.Module → Name → Prop}
    {abi : Abi} {input : SourceInput}
    (legal : LegalInput m entry slots src HeapRel AbiMatches abi input) :
    Next (Spec.start m entry input.args input.rt)
      (Spec.start m entry input.args input.rt) := by
  have own : Spec.Ownership m input.rt
      (Spec.Roots.arguments { owned := input.base } m entry input.args) Spec.noSlots := by
    simpa [Spec.start, Spec.State.roots, Spec.savedRoots, Spec.locals] using legal.owned.heap
  refine ⟨initialRenaming input.rt.heap, ?_⟩
  refine ⟨?_, Pairs.nil, ?_⟩
  · change Controls (initialRenaming input.rt.heap)
      (.initialize m.initOrder entry input.args) (.initialize m.initOrder entry input.args)
    have inputLive : ∀ v ∈ input.args.toList, ∀ l, Spec.pointsTo v l →
        Spec.LiveAt input.rt.heap l := legal.live.1
    exact .initialize m.initOrder entry (argsSelf own inputLive)
  · refine ⟨heapsSelf own, globalsSelf own, rfl, rfl⟩

end FirTalos.Binary.ExternalEmbedding
