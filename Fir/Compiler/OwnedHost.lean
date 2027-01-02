module

public import Fir.Compiler.OwnedArguments
public import Fir.Compiler.ArrayWriteHost
public import Fir.Compiler.ByteArrayWriteHost
public import Fir.Compiler.ByteArrayPushHost
public import Fir.Compiler.ByteArrayCopySliceHost

/-!
# The host for primitives that consume arguments

`callHost` uses the same `CallRoute` as the source. Array allocation and
push use the array host. Other borrowed calls use `tableHostIn`, and
consuming scalar calls release their arguments after building the result.
`callHost_related` proves refinement for all three cases.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap

variable {tables : ClosureTables} {s t : MemoryState} {am : AddrMap} {h k : Heap .bits32}

/-! ## The release does not look at closures -/

/-- The kinds of the objects without references. -/
def leafKind (hdr : Header) : Prop :=
  hdr.kind = .string ∨ hdr.kind = .natural ∨ hdr.kind = .integer ∨ hdr.kind = .boxed ∨ hdr.kind = .byteArray

theorem leafKind.owned {hdr : Header} (kind : leafKind hdr) (s : MemoryState) (a : Word32) (d : ClosureDescriptorTable) :
    readOwnedReferences s a hdr d = .ok [] := by
  unfold readOwnedReferences
  rcases kind with e | e | e | e | e <;> rw [e]

theorem releaseOnce_leaf {r : MemoryState × ReleasedBlockIndex} {a : Word32} {hdr : Header} (heap : a.classify = .heap)
    (read : r.1.readLiveHeader a = .ok hdr) (kind : leafKind hdr) (check : Bool) (d d' : ClosureDescriptorTable) :
    releaseOnce r a check d = releaseOnce r a check d' := by
  unfold releaseOnce
  simp only [releaseFuel, heap, read, decrementReferenceOnceFuel, liftMemory, bind, Except.bind, kind.owned, List.foldlM_nil]

theorem leaf_kind {c : HeapCell .bits32} {a : Word32} {hdr : Header} (leaf : isLeaf c.object = true)
    (obj : ObjectRel tables s am a hdr c) : leafKind hdr := by
  unfold ObjectRel at obj
  unfold leafKind
  cases e : c.object <;> rw [e] at leaf obj <;> first
    | (cases leaf; done)
    | simp_all

/-! ## Releasing a list of objects -/

def releaseWords (s : MemoryState) (ws : List Word32) : Except ConcreteError MemoryState :=
  ws.foldlM (fun s w => (releaseOnce (s, s.released) w true).map fun (t, blocks) => { t with released := blocks }) s

/-- The addresses of the objects that the call consumes. -/
def takenAt (ps : List Spec.Param) (cs : List ConcreteValue) : List Word32 :=
  (ps.zip cs).filterMap fun (p, c) =>
    if p.borrow then none else match c with
      | .word32 w => if isRef (paramType p) c then some w else none
      | _ => none

def IsLeafAt (h : Heap .bits32) (l : Location) : Prop := ∃ c, h[l]? = some c ∧ isLeaf c.object = true

inductive Words (am : AddrMap) : List Word32 → List Location → Prop where
  | nil : Words am [] []
  | cons {w l ws ls} : SpecObjectRel am w (.object (.heap l)) → Words am ws ls → Words am (w :: ws) (l :: ls)

theorem isLeaf_fields {o : HeapObject .bits32} (leaf : isLeaf o = true) : o.fields = #[] := by
  cases o <;> first | rfl | (cases leaf)

theorem releaseWords_related {ws : List Word32} {ls : List Location} (words : Words am ws ls)
    (leaves : ∀ l ∈ ls, IsLeafAt h l) (rel : MemRel true tables h s am) (ok : releaseAll h ls = .ok k) :
    ∃ t, releaseWords s ws = .ok t ∧ MemRel true tables k t am ∧ t.heapCursor = s.heapCursor := by
  induction words generalizing h s with
  | nil => cases ok; exact ⟨s, rfl, rel, rfl⟩
  | @cons w l ws ls val _ ih =>
    obtain ⟨c, cell, leaf⟩ := leaves l List.mem_cons_self
    have no := isLeaf_fields leaf
    rw [releaseAll_cons cell no] at ok
    split at ok
    case h_2 => cases ok
    next d gone =>
    have step : release h (.object (.heap l)) = .ok (h.setIfInBounds l d) := by rw [release_leaf cell no, gone]
    obtain ⟨object, _, _, alive, _⟩ := drop_same gone
    obtain ⟨heaps, free⟩ := rel
    obtain ⟨t, blocks, ran, cursor, next, ⟨headers, numbers⟩, free'⟩ :=
      heaps.dec_blocks (CountStable.and (CanonicalFrom.stable (low := 0)) Numbers.stable)
        ⟨free.headers, free.numbers⟩ free.blocks val step
    cases val with
    | heap _ _ map heap =>
    obtain ⟨hdr, read, _, _, obj⟩ := heaps.at_live cell alive map
    have ran : releaseOnce (s, s.released) w true = .ok (t, blocks) :=
      (releaseOnce_leaf (r := (s, s.released)) heap read (leaf_kind leaf obj) true _ _).trans ran
    have after : MemRel true tables (h.setIfInBounds l d) { t with released := blocks } am :=
      ⟨next.withReleased blocks, Free.withReleased ⟨free', headers, numbers⟩ blocks⟩
    obtain ⟨u, rest, last, cursor'⟩ := ih (fun i mem => by
      obtain ⟨b, at_, lf⟩ := leaves i (List.mem_cons_of_mem _ mem)
      unfold IsLeafAt
      rw [Array.getElem?_setIfInBounds]
      split
      · next e =>
        subst e
        cases cell.symm.trans at_
        exact ⟨d, by simp [(Array.getElem?_eq_some_iff.mp cell).1], object ▸ lf⟩
      · exact ⟨b, at_, lf⟩) after ok
    refine ⟨u, ?_, last, cursor'.trans cursor⟩
    unfold releaseWords
    rw [List.foldlM_cons, ran]
    exact rest

/-- One release, whatever closure table the caller uses. -/
theorem releaseWords_one {w : Word32} {l : Location} {c : HeapCell .bits32} {d : ClosureDescriptorTable}
    {blocks : ReleasedBlockIndex} (rel : HeapRel tables h s am) (val : SpecObjectRel am w (.object (.heap l)))
    (cell : h[l]? = some c) (alive : c.live = true) (leaf : isLeaf c.object = true)
    (ran : releaseOnce (s, s.released) w true d = .ok (t, blocks)) :
    releaseWords s [w] = .ok { t with released := blocks } := by
  cases val with
  | heap _ _ map heap =>
  obtain ⟨hdr, read, _, _, obj⟩ := rel.at_live cell alive map
  unfold releaseWords
  rw [List.foldlM_cons, (releaseOnce_leaf (r := (s, s.released)) heap read (leaf_kind leaf obj) true _ _).trans ran]
  rfl

/-! ## The host -/

/-- Release the consumed arguments after the answer. -/
def settle (ws : List Word32) : TargetReply → TargetReply
  | .ok x t w r =>
    match releaseWords t ws with
    | .ok t => .ok x t w r
    | .error _ => .refuse "unsupported ownership"
  | reply => reply

def ownedHost (m : Spec.Module) (table : Name → List Content → Option Content) : TargetOracle := fun f args s w =>
  match m.program.findDecl? f with
  | none => .refuse "undeclared primitive"
  | some d =>
    match (contentsAt s d.params args).bind (table f) with
    | none => .refuse "unsupported arguments"
    | some c => settle (takenAt d.params.toList args.toList) (answerIn s w c)

def CallRoute.host {n : Name} (route : CallRoute n) (m : Spec.Module)
    (args : Array ConcreteValue) (s : MemoryState) (w : Nat) :=
  match route with
  | .table => tableHostIn m n args s w
  | .scalar => ownedHost m scalarTable n args s w
  | .array _ => arrayWriteHostIn #[] m n args s w
  | .byteArrayEmpty _ => byteArrayEmptyHostIn m n args s w
  | .byteArrayPush _ => byteArrayPushHostIn m n args s w
  | .byteArrayCopySlice _ => byteArrayCopySliceHostIn m n args s w

def callHost (m : Spec.Module) : TargetOracle := fun f args s w =>
  (callRoute f ((m.program.findDecl? f).all fun d => allLentAt d.params args)).host m args s w

/-- On a related call, the source route determines the exact host branch. -/
theorem callHost_route (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) :
    callHost m q.name args s w = (callRoute q.name (allLent q.params q.args)).host m args s w := by
  obtain ⟨_, d, found, _, params, _, _, _, _, typed⟩ := wf
  obtain ⟨_, lent⟩ := arguments_eq rel (fun _ mem => LiveArgs.value live mem) typed vals
  simp only [callHost, found, ← params, Option.all_some, lent]

theorem taken_words {ps : Array Spec.Param} {vs : Array (Value .bits32)} {cs : Array ConcreteValue}
    {env out : Env .bits32} (rel : HeapRel tables h s am) (live : LiveArgs h vs)
    (typed : bindParams env ps vs = .ok out) (vals : TraceRel (SpecValueRel am) cs vs) :
    Words am (takenAt ps.toList cs.toList) (taken ps.toList vs.toList) := by
  have pairs := typed_pairs live typed vals
  unfold takenAt taken
  generalize ps.toList.zip cs.toList = xs at pairs
  generalize ps.toList.zip vs.toList = ys at pairs
  induction pairs with
  | nil => exact .nil
  | @cons p c v _ _ first _ ih =>
    obtain ⟨val, alive, w, ok⟩ := first
    have same := (decode_eq rel (LiveArgs.value alive (by simp)) val ok).2
    simp only [List.filterMap_cons]
    cases p.borrow with
    | true => exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases val with
      | heap l a map heap =>
        have : isRef (paramType p) (.word32 a) = true := by rw [same]; rfl
        simp only [this, ↓reduceIte, Value.loc?]
        exact .cons (.heap l a map heap) ih
      | tagged q b =>
        have : isRef (paramType p) (.word32 (.encodeImmediate q b)) = false := by rw [same]; rfl
        simpa only [this, Bool.false_eq_true, ↓reduceIte, Value.loc?] using ih
      | erased =>
        have : isRef (paramType p) (.word32 .zero) = false := by rw [same]; rfl
        simpa only [this, Bool.false_eq_true, ↓reduceIte, Value.loc?] using ih
      | _ =>
        first
        | exact ih
        | (simp only [same, Value.loc?, Option.isNone_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ih)

theorem taken_isLeaf {q : Request .bits32} {cs : List Content}
    (read : contents h q.args = some cs) : ∀ l ∈ taken q.params.toList q.args.toList, IsLeafAt h l := by
  intro l mem
  obtain ⟨x, ok⟩ := content_of_mem read _ (taken_mem mem)
  simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨c, cell, fine⟩ := ok
  split at fine
  · next both => exact ⟨c, cell, (Bool.and_eq_true _ _ ▸ both).2⟩
  · cases fine

/-- A push enters the array host as a transfer. In particular it cannot
trigger the leaf cleanup in `ownedHost`. -/
theorem callHost_push (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) (gives : allLent q.params q.args = false)
    (name : q.name = ``Array.push) :
    callHost m q.name args s w = arrayWriteHostIn #[] m q.name args s w := by
  rw [callHost_route m w wf live rel vals, gives, callRoute_push name]
  rfl

theorem callHost_alloc (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) (lends : allLent q.params q.args = true)
    (alloc : isArrayAlloc q.name = true) :
    callHost m q.name args s w = arrayAllocHostIn m q.name args s w := by
  rw [callHost_route m w wf live rel vals, lends, callRoute_alloc alloc]
  simp only [CallRoute.host, arrayAllocHostIn, alloc, ite_true]

theorem callHost_byteArrayEmpty (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) (lends : allLent q.params q.args = true)
    (name : q.name = ``ByteArray.emptyWithCapacity) :
    callHost m q.name args s w = byteArrayEmptyHostIn m q.name args s w := by
  rw [callHost_route m w wf live rel vals, lends, callRoute_byteArrayEmpty name]
  rfl

theorem callHost_byteArrayPush (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) (gives : allLent q.params q.args = false)
    (name : q.name = ``ByteArray.push) :
    callHost m q.name args s w = byteArrayPushHostIn m q.name args s w := by
  rw [callHost_route m w wf live rel vals, gives, callRoute_byteArrayPush name]
  rfl

/-- For `ByteArray.copySlice` consuming its heap destination, `callHost` uses `byteArrayCopySliceHostIn`. -/
theorem callHost_byteArrayCopySlice (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) (gives : allLent q.params q.args = false)
    (name : q.name = ``ByteArray.copySlice) :
    callHost m q.name args s w = byteArrayCopySliceHostIn m q.name args s w := by
  rw [callHost_route m w wf live rel vals, gives, callRoute_byteArrayCopySlice name]
  rfl

private theorem ownedHost_answer (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) {cs : List Content}
    {c : Content} (read : contents h q.args = some cs) (row : scalarTable q.name cs = some c) :
    ownedHost m scalarTable q.name args s w = settle (takenAt q.params.toList args.toList) (answerIn s w c) := by
  obtain ⟨_, d, found, _, params, _, _, _, _, typed⟩ := wf
  obtain ⟨same, _⟩ := arguments_eq rel (fun _ mem => LiveArgs.value live mem) typed vals
  simp only [ownedHost, found, ← params, same, read, row, Option.bind_some]

/-- For a consuming scalar call, release the arguments after building the result. -/
theorem callHost_owned (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) (gives : allLent q.params q.args = false) {cs : List Content}
    {c : Content} (read : contents h q.args = some cs) (row : scalarTable q.name cs = some c) :
    callHost m q.name args s w = settle (takenAt q.params.toList args.toList) (answerIn s w c) := by
  rw [callHost_route m w wf live rel vals, gives, callRoute_scalar row]
  exact ownedHost_answer m w wf live rel vals read row

theorem callHost_lent (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) (lends : allLent q.params q.args = true)
    (path : callRoute q.name true = .table) :
    callHost m q.name args s w = tableHostIn m q.name args s w := by
  rw [callHost_route m w wf live rel vals, lends, path]
  rfl

/-- **The refinement for every call of the table**, whether it lends its arguments or consumes them. -/
theorem callHost_related (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} {w : Nat}
    {v : Spec.Value .bits32} {h' : Heap .bits32} (wf : q.wellFormed m) (live : LiveArgs h q.args)
    (rel : MemRel true tables h s am) (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : callPrimitives.meaning q h w = .ok v h' w none) :
    (∃ e, callHost m q.name args s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q) ∨
    ∃ x t am', callHost m q.name args s w = .ok x t w none ∧ h.size ≤ h'.size ∧ am.Extends am' ∧
      MemRel true tables h' t am' ∧ SpecValueRel am' x v ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' + requestBytes h q := by
  rw [callHost_route m w wf live rel.heap vals]
  simp only [callPrimitives] at ok
  cases route : callRoute q.name (allLent q.params q.args) with
  | table =>
    rw [route] at ok
    exact tableHostIn_related m wf live rel vals ok
  | array supported =>
    rw [route] at ok
    change arrayWriteMeaning q h w = .ok v h' w none at ok
    simp only [CallRoute.host, arrayWriteHostIn_descriptors #[] tables.descriptors m supported]
    rcases arrayWriteHostIn_related m w wf live rel vals (.inr (.inl ⟨_, _, _, _, ok⟩)) with
      ⟨_, refused, _⟩ | ⟨_, _, e, ran, exhausted, short⟩ |
      ⟨_, _, x, t, am', ran, out, sz, ext, mem, val, grow, cost⟩
    · rw [refused] at ok
      cases ok
    · cases ran.symm.trans ok
      exact .inl ⟨e, exhausted, short⟩
    · cases ran.symm.trans ok
      exact .inr ⟨x, t, am', out, sz, ext, mem, val, grow, cost⟩
  | byteArrayEmpty name =>
    rw [route] at ok
    exact byteArrayEmptyHostIn_related m name wf live rel vals ok
  | byteArrayPush name =>
    rw [route] at ok
    have gives : allLent q.params q.args = false := by
      cases hL : allLent q.params q.args with
      | false => rfl
      | true => rw [hL] at route; simp [callRoute, name, isArrayAlloc, writeOp] at route
    exact byteArrayPushHostIn_related m name gives wf live rel vals ok
  | byteArrayCopySlice name =>
    rw [route] at ok
    rcases byteArrayCopySliceHostIn_related m name wf live rel vals ok with
      ⟨e, hEx, hShort⟩ | ⟨x, t, am', hOk, hSz, hExt, hMem, hVal, hGrow, hCost⟩
    · exact .inl ⟨e, hEx, Nat.lt_of_lt_of_le hShort (Nat.le_add_right ..)⟩
    · exact .inr ⟨x, t, am', hOk, hSz, hExt, hMem, hVal, hGrow,
        Nat.le_trans hCost (Nat.le_add_right ..)⟩
  | scalar =>
    rw [route] at ok
    change ownedMeaning (scalarTable q.name) q h w = .ok v h' w none at ok
    obtain ⟨_, cs, c, read, row, fine, _, rfl, ran, _, _⟩ := ownedMeaning_ok ok
    simp only [CallRoute.host, ownedHost_answer m w wf live rel.heap vals read row]
    have dropped := releaseAll_dropped ((taken_leaves read).built c) ran
    have bytes : heapBytes h' = heapBytes (build h c).1 := heapBytes_objects dropped.size fun i x at_ =>
      let ⟨d, there, object, _⟩ := dropped.cell i x at_
      ⟨d, there, object⟩
    rw [bytes, dropped.size]
    rcases answerIn_related rel w fine with ⟨e, out, short⟩ | ⟨x, t, am', out, size, ext, next, val, grow, cost⟩
    · exact .inl ⟨e, by rw [out]; rfl, Nat.lt_of_lt_of_le short (Nat.le_add_right ..)⟩
    · obtain ⟨_, _, _, _, _, _, _, _, env, typed⟩ := wf
      have words := (taken_words rel.heap live typed vals)
      have words' : Words am' (takenAt q.params.toList args.toList) (taken q.params.toList q.args.toList) := by
        clear ran dropped bytes
        generalize takenAt q.params.toList args.toList = ws at words
        generalize taken q.params.toList q.args.toList = ls at words
        induction words with
        | nil => exact .nil
        | cons one _ ih => exact .cons (one.mono ext) ih
      obtain ⟨u, freed, last, cursor⟩ := releaseWords_related words' (fun l mem =>
        let ⟨d, cell, leaf⟩ := taken_isLeaf read l mem
        ⟨d, build_old c cell, leaf⟩) next ran
      refine .inr ⟨x, u, am', by rw [out]; simp only [settle, freed], size, ext, last, val, cursor ▸ grow, ?_⟩
      rw [cursor]
      exact Nat.le_trans cost (Nat.le_add_right ..)

/-- A represented heap can release one object: its count is positive. -/
theorem releaseAll_one (rel : HeapRel tables h s am) {l : Location} {c : HeapCell .bits32} (cell : h[l]? = some c)
    (alive : c.live = true) (leaf : c.object.fields = #[]) (x : Content) :
    ∃ k, releaseAll (build h x).1 [l] = .ok k := by
  obtain ⟨a, map, _, hdr, read, _, ⟨_, _, rc⟩, _⟩ := rel.live l c cell alive
  rw [releaseAll_cons (build_old x cell) leaf]
  suffices ∃ d, drop c = some d by obtain ⟨d, e⟩ := this; rw [e]; exact ⟨_, rfl⟩
  unfold drop
  simp only [alive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨_, rfl⟩
  · next plain =>
    have : c.rc ≠ 0 := by
      rcases rc with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, pos, _⟩
      · simp [p] at plain
      · simp [f] at plain
      · omega
    rw [ite_eq_right this]
    split <;> exact ⟨_, rfl⟩

/-- **A call that gives up at most one argument has an answer.** -/
theorem callPrimitives_answers {q : Request .bits32} (w : Nat) (rel : HeapRel tables h s am) {v : Value .bits32}
    (alive : LiveValue h v) (one : taken q.params.toList q.args.toList = v.loc?.toList) (scalar : isArrayRead q.name = false)
    (mode : q.resultMode = .owned) {cs : List Content} {c : Content} (read : contents h q.args = some cs)
    (row : scalarTable q.name cs = some c) (fine : answerable c = true) (fits : (build h c).2.matchesType q.result = true) :
    ∃ u k, callPrimitives.meaning q h w = .ok u k w none := by
  have owned : (q.resultMode == ResultMode.owned) = true := by rw [mode]; rfl
  cases lends : allLent q.params q.args with
  | true =>
    refine ⟨(build h c).2, (build h c).1, ?_⟩
    simp only [callPrimitives, callRoute_scalar row, tablePrimitives, Contract.Primitives.select, scalar, lends,
      Bool.false_eq_true, ↓reduceIte]
    change leafMeaning (scalarTable q.name) q h w = _
    simp only [leafMeaning, lends, owned, read, row, fine, fits, Option.bind_some, Bool.and_self, ↓reduceIte]
  | false =>
    have ran : ∃ k, releaseAll (build h c).1 (taken q.params.toList q.args.toList) = .ok k := by
      rw [one]
      cases at_ : v.loc? with
      | none => exact ⟨_, rfl⟩
      | some l =>
        have points : pointsTo v l := by
          cases v with
          | object r => cases r <;> cases at_; rfl
          | _ => cases at_
        obtain ⟨cell, there, up⟩ := alive l points
        obtain ⟨d, there', leaf⟩ := taken_isLeaf read l (by rw [one, at_]; simp)
        cases there.symm.trans there'
        exact releaseAll_one rel there up (isLeaf_fields leaf) c
    obtain ⟨k, ran⟩ := ran
    refine ⟨(build h c).2, k, ?_⟩
    simp only [callPrimitives, lends, callRoute_scalar row, Bool.false_eq_true, ↓reduceIte,
      ownedMeaning, owned, read, row, fine, fits, Option.bind_some, Bool.and_self, ran]

end Fir.Compiler.Primitives
