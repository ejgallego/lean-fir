import Fir.Compiler.Contract

/-!
# Fixed semantics for nonnumeric private primitives

This file gives the first slice of the fixed `Contract.Primitives` table.  It
covers Lean's `String.decEq`, the real external used by compiled `String`
comparison code.  The imported function takes two borrowed strings and returns
its decision as a `UInt8` (`0` or `1`).
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract
open Lean.Compiler.LCNF.ImpureType (object uint8)

def stringPairParams (ps : List Spec.Param) : Bool :=
  match ps with
  | [p, q] => p.borrow && q.borrow
  | _ => false

def stringEqRequestShape (req : Spec.Request .bits32) : Bool :=
  decide (req.name = ``String.decEq) && decide (req.result = .scalar .uint8) &&
    decide (req.resultMode = .owned) && stringPairParams req.params.toList

def stringPair (h : Spec.Heap .bits32) (args : Array (Spec.Value .bits32)) :
    Option (String × String) := do
  let [.object (.heap i), .object (.heap j)] := args.toList | none
  let some c := h[i]? | none
  let some d := h[j]? | none
  if !c.live || !d.live then none else
  let .string left := c.object | none
  let .string right := d.object | none
  return (left, right)

def stringDecEqMeaning : Spec.ExternalOracle .bits32 := fun req h w =>
  if stringEqRequestShape req then
    match stringPair h req.args with
    | some (left, right) => .ok (.scalar (.uint8 (if left == right then 1 else 0))) h w
    | none => .refuse "String.decEq: expected two live String objects"
  else
    .refuse "unsupported private primitive"

theorem stringPair_sound {h : Spec.Heap .bits32} {args : Array (Spec.Value .bits32)}
    {left right : String} (hit : stringPair h args = some (left, right)) :
    ∃ i j c d, args = #[.object (.heap i), .object (.heap j)] ∧
      h[i]? = some c ∧ h[j]? = some d ∧ c.live = true ∧ d.live = true ∧
      c.object = .string left ∧ d.object = .string right := by
  unfold stringPair at hit
  cases hs : args.toList with
  | nil => simp [hs] at hit
  | cons x xs =>
    cases hs' : xs with
    | nil => simp [hs, hs'] at hit
    | cons y ys =>
      cases hs'' : ys with
      | cons z zs => simp [hs, hs', hs''] at hit
      | nil =>
        cases x with
        | erased => simp [hs, hs', hs''] at hit
        | scalar s => simp [hs, hs', hs''] at hit
        | object xref =>
          cases xref with
          | tagged n b => simp [hs, hs', hs''] at hit
          | heap i =>
            cases y with
            | erased => simp [hs, hs', hs''] at hit
            | scalar s => simp [hs, hs', hs''] at hit
            | object yref =>
              cases yref with
              | tagged n b => simp [hs, hs', hs''] at hit
              | heap j =>
                cases hc : h[i]? with
                | none => simp [hs, hs', hs'', hc] at hit
                | some c =>
                  cases hd : h[j]? with
                  | none => simp [hs, hs', hs'', hc, hd] at hit
                  | some d =>
                    cases hl : c.live <;> cases hr : d.live <;>
                      simp [hs, hs', hs'', hc, hd, hl, hr] at hit
                    cases hco : c.object <;> cases hdo : d.object <;>
                      simp [hco, hdo] at hit
                    case string.string left' right' =>
                      rcases hit with ⟨rfl, rfl⟩
                      refine ⟨i, j, c, d, ?_, hc, hd, hl, hr, hco, hdo⟩
                      apply Array.toList_inj.mp
                      simp [hs, hs', hs'']

theorem stringPair_complete {h : Spec.Heap .bits32} {i j : Nat}
    {c d : Spec.HeapCell .bits32} {left right : String}
    (ci : h[i]? = some c) (dj : h[j]? = some d)
    (cl : c.live = true) (dl : d.live = true)
    (cs : c.object = .string left) (ds : d.object = .string right) :
    stringPair h #[.object (.heap i), .object (.heap j)] = some (left, right) := by
  simp [stringPair, ci, dj, cl, dl, cs, ds]

theorem stringPairParams_sound {ps : List Spec.Param}
    (supported : stringPairParams ps = true) :
    ∃ p q, ps = [p, q] ∧ p.borrow = true ∧ q.borrow = true := by
  cases ps with
  | nil => simp [stringPairParams] at supported
  | cons p rest =>
    cases rest with
    | nil => simp [stringPairParams] at supported
    | cons q rest =>
      cases rest with
      | nil =>
        change (p.borrow && q.borrow) = true at supported
        cases hp : p.borrow with
        | false => simp [hp] at supported
        | true =>
          cases hq : q.borrow with
          | false => simp [hp, hq] at supported
          | true => exact ⟨p, q, rfl, hp, hq⟩
      | cons r tail => simp [stringPairParams] at supported

private def BorrowedExtends (r s : Spec.Roots) : Prop :=
  s.owned = r.owned ∧ ∃ extra, s.borrowed = extra ++ r.borrowed

theorem Ownership.dropBorrowed {m : Spec.Module} {rt : Spec.Runtime .bits32}
    {r s : Spec.Roots} {o : Spec.OpenSlots}
    (owned : s.owned = r.owned)
    (borrowed : ∃ extra, s.borrowed = extra ++ r.borrowed)
    (valid : Spec.Ownership m rt s o) : Spec.Ownership m rt r o := by
  refine ⟨?_, ?_, valid.global, ?_, ?_, valid.graph⟩
  · intro l member
    have member' : l ∈ s.owned ++ s.borrowed := by
      rcases List.mem_append.mp member with own | loan
      · rw [owned]
        exact List.mem_append_left _ own
      · obtain ⟨extra, eq⟩ := borrowed
        rw [owned, eq]
        exact List.mem_append_right _ (List.mem_append_right _ loan)
    exact valid.rootsLive l member'
  · intro l member
    obtain ⟨extra, eq⟩ := borrowed
    obtain ⟨c, cellEq, property⟩ := valid.loans l (by rw [eq]; exact List.mem_append_right _ member)
    exact ⟨c, cellEq, by simpa [owned] using property⟩
  · intro l c cellEq isLive
    simpa [owned] using valid.coherent l c cellEq isLive
  · intro l j opened
    obtain ⟨c, obj, cellEq, exclusive, notBorrowed, wasOwned, objectEq, index⟩ :=
      valid.opened l j opened
    refine ⟨c, obj, cellEq, exclusive, ?_, ?_, objectEq, index⟩
    · intro member
      obtain ⟨extra, eq⟩ := borrowed
      apply notBorrowed
      rw [eq]
      exact List.mem_append_right _ member
    · simpa [owned] using wasOwned

private theorem requestRoots_twoBorrowed
    {caller : Spec.Roots} {req : Spec.Request .bits32}
    {p q : Spec.Param} {i j : Nat}
    (params : req.params = #[p, q])
    (args : req.args = #[.object (.heap i), .object (.heap j)])
    (pBorrow : p.borrow = true) (qBorrow : q.borrow = true) :
    requestRoots caller req = { caller with borrowed := [j, i] ++ caller.borrowed } := by
  simp [requestRoots, params, args, Roots.add, Spec.Value.loc?, pBorrow, qBorrow]

private theorem Same.stringImage {h k : Spec.Heap .bits32} {i : Nat}
    {v : Spec.Value .bits32} {c : Spec.HeapCell .bits32} {left : String}
    (same : Same h k (.object (.heap i)) v)
    (ci : h[i]? = some c) (cs : c.object = .string left) :
    ∃ j d, v = .object (.heap j) ∧ k[j]? = some d ∧ d.live = true ∧
      d.object = .string left := by
  cases same with
  | heap hi hj liveLeft liveRight shapeEq fields =>
    rename_i j' c' d'
    have cEq : c = c' := Option.some.inj (ci.symm.trans hi)
    subst c'
    cases obj : d'.object with
    | string right =>
      have eq : left = right := by
        simpa [Fir.Compiler.Contract.shape, obj, cs] using shapeEq
      subst right
      exact ⟨j', d', rfl, hj, liveRight, obj⟩
    | _ => simp [Fir.Compiler.Contract.shape, obj, cs] at shapeEq

private theorem Same.symm {h k : Spec.Heap .bits32} {v w : Spec.Value .bits32}
    (same : Same h k v w) : Same k h w v := by
  induction same with
  | erased => exact .erased
  | scalar s => exact .scalar s
  | tagged n p q => exact .tagged n q p
  | heap hi hj leftLive rightLive sameShape relatedFields ih =>
    refine .heap hj hi rightLive leftLive sameShape.symm ?_
    intro n v w hv hw
    exact ih n w v hw hv

private theorem stringPair_respectsSame
    {h k : Spec.Heap .bits32} {args ys : Array (Spec.Value .bits32)}
    {left right : String}
    (related : TraceRel (Same h k) args ys)
    (source : stringPair h args = some (left, right)) :
    stringPair k ys = some (left, right) := by
  obtain ⟨i, j, c, d, argsEq, ci, dj, cl, dl, cs, ds⟩ := stringPair_sound source
  have sizeArgs : args.size = 2 := by rw [argsEq]; rfl
  have sizeYs : ys.size = 2 := related.1.symm.trans sizeArgs
  have i0 : 0 < args.size := by rw [sizeArgs]; omega
  have j0 : 0 < ys.size := by rw [sizeYs]; omega
  have i1 : 1 < args.size := by rw [sizeArgs]; omega
  have j1 : 1 < ys.size := by rw [sizeYs]; omega
  let v0 := ys[0]'j0
  let v1 := ys[1]'j1
  have same0 : Same h k (.object (.heap i)) v0 := by
    have related0 := related.2 0 i0 j0
    simpa [argsEq, v0] using related0
  have same1 : Same h k (.object (.heap j)) v1 := by
    have related1 := related.2 1 i1 j1
    simpa [argsEq, v1] using related1
  obtain ⟨i', c', v0Eq, hc', live0, string0⟩ := Same.stringImage same0 ci cs
  obtain ⟨j', d', v1Eq, hd', live1, string1⟩ := Same.stringImage same1 dj ds
  have ysEq : ys = #[.object (.heap i'), .object (.heap j')] := by
    apply Array.ext
    · simpa using sizeYs
    · intro n hn₁ hn₂
      have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl
      · simpa [v0] using v0Eq
      · simpa [v1] using v1Eq
  rw [ysEq]
  exact stringPair_complete hc' hd' live0 live1 string0 string1

private theorem Renaming.valueHeapTarget {ρ : Spec.Renaming} {i : Nat}
    {v : Spec.Value .bits32}
    (related : ρ.value (.object (.heap i)) v) :
    ∃ j, v = .object (.heap j) ∧ ρ.pairs i j := by
  cases v with
  | erased => simp [Spec.Renaming.value] at related
  | scalar s => simp [Spec.Renaming.value] at related
  | object ref =>
    cases ref with
    | tagged n bound => simp [Spec.Renaming.value] at related
    | heap j => exact ⟨j, rfl, related⟩

private theorem Renaming.valueHeapSource {ρ : Spec.Renaming} {j : Nat}
    {v : Spec.Value .bits32}
    (related : ρ.value v (.object (.heap j))) :
    ∃ i, v = .object (.heap i) ∧ ρ.pairs i j := by
  cases v with
  | erased => simp [Spec.Renaming.value] at related
  | scalar s => simp [Spec.Renaming.value] at related
  | object ref =>
    cases ref with
    | tagged n bound => simp [Spec.Renaming.value] at related
    | heap i => exact ⟨i, rfl, related⟩

private theorem Renaming.stringCellTarget {ρ : Spec.Renaming}
    {h k : Spec.Heap .bits32} {i j : Nat}
    {c : Spec.HeapCell .bits32} {left : String}
    (heapRelated : ρ.heap h k) (pair : ρ.pairs i j)
    (ci : h[i]? = some c) (cl : c.live = true) (cs : c.object = .string left) :
    ∃ d, k[j]? = some d ∧ d.live = true ∧ d.object = .string left := by
  obtain ⟨c', d', ci', dj', _, liveEq, _, _, objectRel⟩ := heapRelated.2.2 i j pair
  have cEq : c' = c := Option.some.inj (ci'.symm.trans ci)
  subst c'
  cases objectEq : d'.object with
  | string right =>
    have eq : left = right := by
      have objects : c.object = d'.object := by simpa [cs, objectEq] using objectRel
      rw [cs, objectEq] at objects
      injection objects
    subst right
    exact ⟨d', dj', liveEq.symm.trans cl, objectEq⟩
  | _ => simp [cs, objectEq] at objectRel

private theorem Renaming.stringCellSource {ρ : Spec.Renaming}
    {h k : Spec.Heap .bits32} {i j : Nat}
    {d : Spec.HeapCell .bits32} {right : String}
    (heapRelated : ρ.heap h k) (pair : ρ.pairs i j)
    (dj : k[j]? = some d) (dl : d.live = true) (ds : d.object = .string right) :
    ∃ c, h[i]? = some c ∧ c.live = true ∧ c.object = .string right := by
  obtain ⟨c', d', ci', dj', _, liveEq, _, _, objectRel⟩ := heapRelated.2.2 i j pair
  have dEq : d' = d := Option.some.inj (dj'.symm.trans dj)
  subst d'
  cases objectEq : c'.object with
  | string left =>
    have eq : left = right := by
      have objects : c'.object = d.object := by simpa [ds, objectEq] using objectRel
      rw [objectEq, ds] at objects
      injection objects
    subst left
    exact ⟨c', ci', liveEq.trans dl, objectEq⟩
  | _ => simp [ds, objectEq] at objectRel

private theorem stringPair_respectsRenaming
    {ρ : Spec.Renaming} {h k : Spec.Heap .bits32}
    {args ys : Array (Spec.Value .bits32)} {left right : String}
    (heapRelated : ρ.heap h k)
    (related : TraceRel ρ.value args ys)
    (source : stringPair h args = some (left, right)) :
    stringPair k ys = some (left, right) := by
  obtain ⟨i, j, c, d, argsEq, ci, dj, cl, dl, cs, ds⟩ := stringPair_sound source
  have sizeArgs : args.size = 2 := by rw [argsEq]; rfl
  have sizeYs : ys.size = 2 := related.1.symm.trans sizeArgs
  have i0 : 0 < args.size := by rw [sizeArgs]; omega
  have j0 : 0 < ys.size := by rw [sizeYs]; omega
  have i1 : 1 < args.size := by rw [sizeArgs]; omega
  have j1 : 1 < ys.size := by rw [sizeYs]; omega
  let v0 := ys[0]'j0
  let v1 := ys[1]'j1
  have related0 : ρ.value (.object (.heap i)) v0 := by
    have item := related.2 0 i0 j0
    simpa [argsEq, v0] using item
  have related1 : ρ.value (.object (.heap j)) v1 := by
    have item := related.2 1 i1 j1
    simpa [argsEq, v1] using item
  obtain ⟨i', v0Eq, pair0⟩ := Renaming.valueHeapTarget related0
  obtain ⟨j', v1Eq, pair1⟩ := Renaming.valueHeapTarget related1
  obtain ⟨c', hc', live0, string0⟩ := Renaming.stringCellTarget heapRelated pair0 ci cl cs
  obtain ⟨d', hd', live1, string1⟩ := Renaming.stringCellTarget heapRelated pair1 dj dl ds
  have ysEq : ys = #[.object (.heap i'), .object (.heap j')] := by
    apply Array.ext
    · simpa using sizeYs
    · intro n hn₁ hn₂
      have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl
      · simpa [v0] using v0Eq
      · simpa [v1] using v1Eq
  rw [ysEq]
  exact stringPair_complete hc' hd' live0 live1 string0 string1

private theorem stringPair_hasRenamedSource
    {ρ : Spec.Renaming} {h k : Spec.Heap .bits32}
    {args ys : Array (Spec.Value .bits32)} {left right : String}
    (heapRelated : ρ.heap h k)
    (related : TraceRel ρ.value args ys)
    (target : stringPair k ys = some (left, right)) :
    stringPair h args = some (left, right) := by
  obtain ⟨i, j, c, d, ysEq, ci, dj, cl, dl, cs, ds⟩ := stringPair_sound target
  have sizeYs : ys.size = 2 := by rw [ysEq]; rfl
  have sizeArgs : args.size = 2 := related.1.trans sizeYs
  have i0 : 0 < args.size := by rw [sizeArgs]; omega
  have j0 : 0 < ys.size := by rw [sizeYs]; omega
  have i1 : 1 < args.size := by rw [sizeArgs]; omega
  have j1 : 1 < ys.size := by rw [sizeYs]; omega
  let v0 := args[0]'i0
  let v1 := args[1]'i1
  have related0 : ρ.value v0 (.object (.heap i)) := by
    have item := related.2 0 i0 j0
    simpa [ysEq] using item
  have related1 : ρ.value v1 (.object (.heap j)) := by
    have item := related.2 1 i1 j1
    simpa [ysEq] using item
  obtain ⟨i', v0Eq, pair0⟩ := Renaming.valueHeapSource related0
  obtain ⟨j', v1Eq, pair1⟩ := Renaming.valueHeapSource related1
  obtain ⟨c', hc', live0, string0⟩ := Renaming.stringCellSource heapRelated pair0 ci cl cs
  obtain ⟨d', hd', live1, string1⟩ := Renaming.stringCellSource heapRelated pair1 dj dl ds
  have argsEq : args = #[.object (.heap i'), .object (.heap j')] := by
    apply Array.ext
    · simpa using sizeArgs
    · intro n hn₁ hn₂
      have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl
      · simpa [v0] using v0Eq
      · simpa [v1] using v1Eq
  rw [argsEq]
  exact stringPair_complete hc' hd' live0 live1 string0 string1

private theorem stringDecEq_admissible (m : Spec.Module) :
    Spec.ExternalOracle.Admissible m stringDecEqMeaning := by
  constructor
  · intro rt caller req o reqWf call v h w report reply
    have pre := call.owned
    by_cases shape : stringEqRequestShape req = true
    · cases pair : stringPair rt.heap req.args with
      | none => simp [stringDecEqMeaning, shape, pair] at reply
      | some values =>
        obtain ⟨left, right⟩ := values
        simp [stringDecEqMeaning, shape, pair] at reply
        rcases reply with ⟨valueEq, stateEq⟩
        cases valueEq
        rcases stateEq with ⟨rfl, rfl, rfl⟩
        have shapeTrue : stringEqRequestShape req = true := shape
        change (decide (req.name = ``String.decEq) && decide (req.result = .scalar .uint8) &&
          decide (req.resultMode = .owned) && stringPairParams req.params.toList) = true at shapeTrue
        have parts := shapeTrue
        rw [Bool.and_eq_true_iff] at parts
        obtain ⟨parts, paramsTrue⟩ := parts
        rw [Bool.and_eq_true_iff] at parts
        obtain ⟨parts, modeTrue⟩ := parts
        rw [Bool.and_eq_true_iff] at parts
        obtain ⟨nameTrue, resultTrue⟩ := parts
        have nameEq : req.name = ``String.decEq := of_decide_eq_true nameTrue
        have resultEq : req.result = .scalar .uint8 := of_decide_eq_true resultTrue
        have modeEq : req.resultMode = .owned := of_decide_eq_true modeTrue
        obtain ⟨p, q, paramsList, pBorrow, qBorrow⟩ := stringPairParams_sound paramsTrue
        have paramsEq : req.params = #[p, q] := by
          apply Array.toList_inj.mp
          simpa using paramsList
        obtain ⟨i, j, c, d, argsEq, ci, dj, cl, dl, cs, ds⟩ := stringPair_sound pair
        have rootsEq := requestRoots_twoBorrowed (caller := caller) paramsEq argsEq pBorrow qBorrow
        have rootOwned : (requestRoots caller req).owned = caller.owned := by
          rw [rootsEq]
        have rootBorrowed : ∃ extra, (requestRoots caller req).borrowed = extra ++ caller.borrowed := by
          rw [rootsEq]
          exact ⟨[j, i], rfl⟩
        have post : Spec.Ownership m rt caller o :=
          Ownership.dropBorrowed rootOwned rootBorrowed pre
        refine {
          bounds := ?_
          loan := ?_
          typed := ?_
          monotone := ?_
          privateWorld := ?_
          preserved := ?_
          frame := ?_
          immutable := ?_ }
        · intro bounds
          simp [Spec.Request.boundsPanic, nameEq] at bounds
        · intro borrowed
          rw [modeEq] at borrowed
          cases borrowed
        · change (req.result == .scalar .uint8) = true
          rw [resultEq]
          rfl
        · exact Nat.le_refl _
        · intro isPrivate
          rfl
        · simpa [Roots.add, Spec.Value.loc?] using post
        · intro l below notReachable
          rfl
        · intro l cell cellEq live protectedCell
          exact ⟨cell, cellEq, live, rfl, fun x => x, fun x => Or.inl x⟩
    · have shapeFalse : stringEqRequestShape req = false := by
        cases eq : stringEqRequestShape req <;> simp_all
      unfold stringDecEqMeaning at reply
      rw [shapeFalse] at reply
      cases reply
  · intro ρ req args h k w heapRelated argsRelated
    have shape : stringEqRequestShape req = stringEqRequestShape { req with args := args } := rfl
    by_cases supported : stringEqRequestShape req = true
    · have supported' : stringEqRequestShape { req with args := args } = true := by
        rw [← shape]
        exact supported
      cases source : stringPair h req.args with
      | none =>
        cases target : stringPair k args with
        | none => simp [stringDecEqMeaning, Spec.Renaming.reply, supported, supported', source, target]
        | some targetValues =>
          have source' := stringPair_hasRenamedSource heapRelated argsRelated target
          rw [source] at source'
          cases source'
      | some sourceValues =>
        obtain ⟨left, right⟩ := sourceValues
        cases target : stringPair k args with
        | none =>
          have target' := stringPair_respectsRenaming heapRelated argsRelated source
          rw [target] at target'
          cases target'
        | some targetValues =>
          obtain ⟨left', right'⟩ := targetValues
          have target' := stringPair_respectsRenaming heapRelated argsRelated source
          rw [target] at target'
          cases target'
          simp only [stringDecEqMeaning, supported, supported', source, target]
          refine ⟨rfl, rfl, ρ, ?_, ?_, ?_, heapRelated⟩
          · intro i j pair
            exact pair
          · intro i j pair
            exact Or.inl pair
          · simp [Spec.Renaming.value]
    · have supported' : stringEqRequestShape { req with args := args } = false := by
        rw [← shape]
        cases eq : stringEqRequestShape req <;> simp_all
      simp [stringDecEqMeaning, Spec.Renaming.reply, supported, supported']

private theorem stringDecEqPure :
    ∀ (req : Spec.Request .bits32) ys h k w z,
      TraceRel (Same h k) req.args ys →
      match stringDecEqMeaning req h w,
        stringDecEqMeaning { req with args := ys } k z with
      | .ok v h' w' r, .ok u k' z' s =>
          Same h' k' v u ∧ r = s ∧ w' = w ∧ z' = z
      | .refuse a, .refuse b | .panic a, .panic b => a = b
      | _, _ => False := by
  intro req ys h k w z related
  have reverse : TraceRel (Same k h) ys req.args := by
    refine ⟨related.1.symm, ?_⟩
    intro i hy hx
    exact Same.symm (related.2 i hx hy)
  by_cases shape : stringEqRequestShape req = true
  · have shape' : stringEqRequestShape { req with args := ys } = true := by
      simpa [stringEqRequestShape] using shape
    cases pair : stringPair h req.args with
    | none =>
      have pair' : stringPair k ys = none := by
        cases target : stringPair k ys with
        | none => rfl
        | some values =>
          have source := stringPair_respectsSame reverse target
          rw [pair] at source
          cases source
      simp [stringDecEqMeaning, shape, shape', pair, pair']
    | some values =>
      obtain ⟨left, right⟩ := values
      have pair' := stringPair_respectsSame related pair
      simp only [stringDecEqMeaning, shape, shape', pair, pair']
      exact ⟨Same.scalar _, rfl, rfl, rfl⟩
  · have shape' : stringEqRequestShape { req with args := ys } = false := by
      simpa [stringEqRequestShape] using shape
    simp [stringDecEqMeaning, shape, shape']

def stringDecEqPrimitives : Primitives where
  meaning := stringDecEqMeaning
  admissible := stringDecEq_admissible
  pure _ q ys := fun _ _ _ _ same => stringDecEqPure q ys _ _ _ _ same

end Fir.Compiler.Primitives
