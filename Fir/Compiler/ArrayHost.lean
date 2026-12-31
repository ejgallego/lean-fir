module

public import Fir.Compiler.ArrayReads
public import Fir.Compiler.PrimitiveHost
public import Fir.Wasm.Concrete.Released
public import Fir.Wasm.Concrete.SpecHeapRC

@[expose] public section

set_option autoImplicit false

/-!
# The Wasm32 host for array reads, and for the whole table

The host runs the same `find` as the source, on words in memory. It never
allocates. `table_hosts` puts it next to the host for leaf primitives.
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap

variable {tables : ClosureTables} {s : MemoryState} {am : AddrMap} {h : Heap .bits32}

/-! ## Reading an array in memory -/

/-- Only arrays have this kind, see `ObjectRel`. -/
def arrayBlock (s : MemoryState) (a : Word32) : Option (Nat × (Nat → Option ConcreteValue)) :=
  match s.readLiveHeader a with
  | .error _ => none
  | .ok hdr =>
    match hdr.kind with
    | .opaque => some (hdr.aux1.toNat, fun i =>
        if i < hdr.aux1.toNat then
          (s.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i)).toOption.map
            .word32
        else none)
    | _ => none

def hostReader (s : MemoryState) : Reader ConcreteValue where
  array p c := match paramType p, c with
    | .scalar _, _ => none
    | _, .word32 a => arrayBlock s a
    | _, _ => none
  index p c := (decode s (paramType p) c).bind position
  isWord p _ := match paramType p with
    | .scalar _ => false
    | _ => true

/-- The same live value in both worlds. -/
def LiveRel (h : Heap .bits32) (am : AddrMap) (c : ConcreteValue) (v : Value .bits32) : Prop :=
  SpecValueRel am c v ∧ LiveValue h v

/-- An argument in both worlds, at its declared type. All that it reaches is live. -/
def Typed (h : Heap .bits32) (am : AddrMap) (p : Spec.Param) (c : ConcreteValue) (v : Value .bits32) : Prop :=
  SpecValueRel am c v ∧ LiveArgs h #[v] ∧ ∃ w, checkedValue v (paramType p) = .ok w

theorem arrayBlock_eq (rel : HeapRel tables h s am) {l : Location} {a : Word32}
    {c : HeapCell .bits32} (map : am l = some a) (cell : h[l]? = some c) (live : c.live = true) :
    (arrayBlock s a = none ∧ arrayAt h (.object (.heap l)) = none) ∨
    ∃ xs f, arrayBlock s a = some (xs.size, f) ∧ arrayAt h (.object (.heap l)) = some xs ∧
      ∀ i, (f i = none ∧ elementOf xs i = none) ∨
        ∃ x y, f i = some x ∧ elementOf xs i = some y ∧ SpecValueRel am x y := by
  obtain ⟨hdr, read, _, _, obj⟩ := rel.at_live cell live map
  rw [arrayAt_cell cell]
  unfold arrayBlock
  rw [read]
  cases o : c.object with
  | array xs =>
    simp only [ObjectRel, o] at obj
    obtain ⟨kind, _, size, _, _, _, words⟩ := obj
    refine .inr ⟨xs, _, by simp only [kind, size]; rfl, by simp [live], fun i => ?_⟩
    by_cases lt : i < xs.size
    · have at_ : xs[i]? = some xs[i] := Array.getElem?_eq_getElem lt
      obtain ⟨w, word, val⟩ := words i _ at_
      refine .inr ⟨.word32 w, xs[i], by simp [lt, word, Except.toOption], ?_, val.toValueRel⟩
      have fits : xs[i].matchesType .tobject = true := by
        generalize xs[i] = v at val
        cases val <;> rfl
      simp [elementOf, at_, fits]
    · refine .inl ⟨by simp [lt], ?_⟩
      simp [elementOf, Array.getElem?_eq_none (Nat.le_of_not_lt lt)]
  | ctor x =>
    simp only [ObjectRel, o] at obj
    obtain ⟨hdr', read', kind, _⟩ := obj.header
    cases read.symm.trans read'
    exact .inl ⟨by simp [kind], rfl⟩
  | «opaque» =>
    simp only [ObjectRel, o] at obj
  | _ =>
    simp only [ObjectRel, o] at obj
    exact .inl ⟨by simp [obj.1], rfl⟩

theorem host_agree (rel : HeapRel tables h s am) :
    Agree (Typed h am) (LiveRel h am) (hostReader s) (sourceReader h) where
  array {p c v} typed := by
    obtain ⟨val, alive, w, ok⟩ := typed
    simp only [hostReader, sourceReader]
    generalize paramType p = t at ok
    cases t with
    | scalar t =>
      obtain ⟨x, rfl, _⟩ := checked_scalar ok
      exact .inl ⟨rfl, rfl⟩
    | _ =>
      have word := checked_word (by intro u e; cases e) ok
      cases val with
      | heap l a map heap =>
        have root : Reachable h #[.object (.heap l)] l := .root (Array.mem_singleton.mpr rfl) rfl
        obtain ⟨d, cell, live⟩ := alive l root
        rcases arrayBlock_eq rel map cell live with ⟨x, y⟩ | ⟨xs, f, x, y, each⟩
        · exact .inl ⟨x, by rw [y]; rfl⟩
        · refine .inr ⟨xs.size, f, _, x, by rw [y]; rfl, fun i => ?_⟩
          rcases each i with none | ⟨c, v, first, second, val⟩
          · exact .inl none
          · refine .inr ⟨c, v, first, second, val, fun k points => alive k (.field root cell live ?_ points)⟩
            obtain ⟨_, _, same, cell', _, obj⟩ := arrayAt_some y
            cases same
            cases cell.symm.trans cell'
            rw [obj]
            exact Array.mem_of_getElem? (elementOf_some second).1
      | tagged n p =>
        refine .inl ⟨?_, rfl⟩
        simp [arrayBlock, MemoryState.readLiveHeader, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      | erased =>
        refine .inl ⟨?_, rfl⟩
        simp [arrayBlock, MemoryState.readLiveHeader, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      | _ => exact absurd rfl (word _)
  index {p c v} typed := by
    obtain ⟨val, alive, w, ok⟩ := typed
    simp only [hostReader, sourceReader, (decode_eq rel (LiveArgs.value alive (Array.mem_singleton.mpr rfl)) val ok).1]
  isWord {p c v} typed := by
    obtain ⟨val, alive, w, ok⟩ := typed
    simp only [hostReader, sourceReader]
    generalize paramType p = t at ok
    cases t with
    | scalar t => obtain ⟨x, rfl, _⟩ := checked_scalar ok; rfl
    | _ =>
      have word := checked_word (by intro u e; cases e) ok
      cases v with
      | scalar x => exact absurd rfl (word x)
      | erased => rfl
      | object r => cases r <;> rfl
  same typed := ⟨typed.1, LiveArgs.value typed.2.1 (Array.mem_singleton.mpr rfl)⟩

/-! ## The host -/

/-- The charge depends on the objects only, not on their counts. -/
theorem heapBytes_objects {h k : Heap .bits32} (size : k.size = h.size)
    (objects : ∀ (i : Nat) c, h[i]? = some c → ∃ d, k[i]? = some d ∧ d.object = c.object) :
    heapBytes k = heapBytes h := by
  have same : k.map (fun c => c.object) = h.map (fun c => c.object) := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_map, Array.getElem?_map]
    cases cell : h[i]? with
    | none =>
      rw [Array.getElem?_eq_none (by rw [size]; exact Array.getElem?_eq_none_iff.mp cell)]
    | some c =>
      obtain ⟨d, cell', obj⟩ := objects i c cell
      rw [cell', Option.map_some, Option.map_some, obj]
  have fold (h : Heap .bits32) : heapBytes h = (h.map fun c => c.object).foldl (fun n o => n + objectBytes o) 0 := by
    rw [Array.foldl_map]; rfl
  rw [fold, fold, same]

def arrayAnswer (s : MemoryState) (w : Nat) : Found ConcreteValue → TargetReply
  | .count n true => .ok (lane (.usize (BitVec.ofNat 32 n))) s w none
  | .count n false =>
    if p : n ≤ WordSize.bits32.maxTaggedPayload then .ok (.word32 (.encodeImmediate n p)) s w none
    else .refuse "unsupported array read"
  | .item true c r => .ok c s w (r.map .report)
  | .item false (.word32 a) r =>
    match incrementReference s a 1 true with
    | .ok t => .ok (.word32 a) t w (r.map .report)
    | .error _ => .refuse "unsupported array read"
  | .item false _ _ => .refuse "unsupported array read"

def arrayHost (m : Spec.Module) : TargetOracle := fun f args s w =>
  match m.program.findDecl? f with
  | none => .refuse "undeclared primitive"
  | some d =>
    if allLentAt d.params args then
      match (readOp f).bind fun op => find (hostReader s) op (d.params.toList.zip args.toList) with
      | none => .refuse "unsupported array read"
      | some r =>
        if (ImpureType.ofExpr? d.type).any fun t => admits (m.metaOf f).resultMode t r then arrayAnswer s w r
        else .refuse "unsupported array read"
    else .refuse "unsupported array read"

theorem typed_pairs {ps : Array Spec.Param} {vs : Array (Value .bits32)} {cs : Array ConcreteValue}
    {env out : Env .bits32} (live : LiveArgs h vs) (typed : bindParams env ps vs = .ok out)
    (vals : TraceRel (SpecValueRel am) cs vs) :
    Pairs (Typed h am) (ps.toList.zip cs.toList) (ps.toList.zip vs.toList) := by
  obtain ⟨_, types⟩ := RC.bindParams_typed typed
  have pairs := pairs_of ps.toList vals
  have each : ∀ q ∈ ps.toList.zip vs.toList, LiveArgs h #[q.2] :=
    fun q mem => LiveArgs.one live (Array.mem_toList_iff.mp (List.of_mem_zip mem).2)
  clear vals typed live
  generalize ps.toList.zip cs.toList = xs at pairs
  generalize ps.toList.zip vs.toList = ys at pairs types each
  induction pairs with
  | nil => exact .nil
  | @cons p c v _ _ rel _ ih =>
    obtain ⟨t, w, ty, ok⟩ := types (p, v) (by simp)
    refine .cons ⟨rel, each (p, v) (by simp), w, ?_⟩ (ih (fun q mem => types q (List.mem_cons_of_mem _ mem))
      fun q mem => each q (List.mem_cons_of_mem _ mem))
    have type : paramType p = t := by simp only at ty; simp [paramType, ty]
    rw [type]
    exact ok

/-- Both sides refuse with the same reason, or both answer, without allocation. The released blocks
and every fact that a change of a count keeps are kept too. -/
theorem arrayHost_agrees_with (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    {I : Heap .bits32 → MemoryState → Prop} (stable : CountStable tables am I) (inv : I h s)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) :
    (∃ r, arrayMeaning q h w = .refuse r ∧ arrayHost m q.name args s w = .refuse r) ∨
    ∃ v h' r x t, arrayMeaning q h w = .ok v h' w r ∧
      arrayHost m q.name args s w = .ok x t w (r.map .report) ∧ h'.size = h.size ∧
      HeapRel tables h' t am ∧ SpecValueRel am x v ∧ t.heapCursor = s.heapCursor ∧
      heapBytes h' = heapBytes h ∧ I h' t ∧ t.released = s.released := by
  obtain ⟨_, d, found, _, params, type, _, mode, env, typed⟩ := wf
  have lent := (arguments_eq rel (fun _ mem => LiveArgs.value live mem) typed vals).2
  unfold arrayMeaning arrayHost
  simp only [found, ← params, type, mode, lent, Option.any_some]
  cases allLent q.params q.args with
  | false => exact .inl ⟨_, rfl, rfl⟩
  | true =>
    simp only [ite_true]
    cases readOp q.name with
    | none => exact .inl ⟨_, rfl, rfl⟩
    | some op =>
      simp only [Option.bind_some]
      have both := find_agree (host_agree rel) op (typed_pairs live typed vals)
      have item := @find_item h op q.params.toList q.args.toList
      generalize find (hostReader s) op _ = x at both
      generalize find (sourceReader h) op _ = y at both item
      cases both with
      | none => exact .inl ⟨_, rfl, rfl⟩
      | count n b =>
        simp only
        rw [show admits q.resultMode q.result (.count n b : Found ConcreteValue) =
          admits q.resultMode q.result (.count n b : Found (Value .bits32)) by cases b <;> rfl]
        cases fine : admits q.resultMode q.result (.count n b : Found (Value .bits32)) with
        | false => exact .inl ⟨_, rfl, rfl⟩
        | true =>
          simp only [ite_true]
          cases b with
          | true => exact .inr ⟨_, _, _, _, _, rfl, rfl, rfl, rel, lane_rel _, rfl, rfl, inv, rfl⟩
          | false =>
            simp only [admits, Bool.and_eq_true, decide_eq_true_eq] at fine
            refine .inr ⟨_, _, _, _, _, rfl, dite_eq_left fine.2, rfl, rel, ?_, rfl, rfl, inv, rfl⟩
            have eq : counted n false = .object (.tagged n fine.2) := by
              unfold counted
              rw [ite_eq_right (by decide), dite_eq_left fine.2]
            rw [eq]
            exact .tagged n fine.2
      | @item c v l r both =>
        obtain ⟨val, alive⟩ := both
        simp only
        rw [show admits q.resultMode q.result (.item l c r) = admits q.resultMode q.result (.item l v r) from rfl]
        cases admits q.resultMode q.result (.item l v r) with
        | false => exact .inl ⟨_, rfl, rfl⟩
        | true =>
          simp only [ite_true]
          cases l with
          | true => exact .inr ⟨_, _, _, _, _, rfl, rfl, rfl, rel, val, rfl, rfl, inv, rfl⟩
          | false =>
            have word := (item rfl).1
            have run : ∃ k, retains h v = .ok k := by
              cases val with
              | heap l a map _ =>
                obtain ⟨d, cell, live⟩ := alive l rfl
                rw [retains_cell, cell]
                simp only [live, ite_true]
                exact ⟨_, rfl⟩
              | tagged | erased => exact ⟨h, rfl⟩
              | _ => cases word
            obtain ⟨k, run⟩ := run
            have obj : ∃ a, c = .word32 a ∧ SpecObjectRel am a v := by
              cases val with
              | heap l a map heap => exact ⟨a, rfl, .heap l a map heap⟩
              | tagged n p => exact ⟨_, rfl, .tagged n p⟩
              | erased => exact ⟨_, rfl, .erased⟩
              | _ => cases word
            obtain ⟨a, rfl, obj⟩ := obj
            obtain ⟨t, inc, cursor, next, kept⟩ := rel.inc_value_with stable inv obj run
            refine .inr ⟨v, k, r, .word32 a, t, by simp only [finish, run], by simp only [arrayAnswer, inc],
              retains_size run, next, val, cursor, ?_, kept,
              Keeps.incrementReference _ inc⟩
            exact heapBytes_objects (retains_size run) fun i c cell => by
              obtain ⟨d', cell', _, obj, _⟩ := retainsPreserveCell run cell
              exact ⟨d', cell', obj⟩

/-- The same without a further fact. -/
theorem arrayHost_agrees (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) :
    (∃ r, arrayMeaning q h w = .refuse r ∧ arrayHost m q.name args s w = .refuse r) ∨
    ∃ v h' r x t, arrayMeaning q h w = .ok v h' w r ∧
      arrayHost m q.name args s w = .ok x t w (r.map .report) ∧ h'.size = h.size ∧
      HeapRel tables h' t am ∧ SpecValueRel am x v ∧ t.heapCursor = s.heapCursor ∧
      heapBytes h' = heapBytes h := by
  rcases arrayHost_agrees_with m w CountStable.trivial True.intro wf live rel vals with
    no | ⟨v, h', r, x, t, src, tgt, size, next, val, cursor, bytes, _⟩
  · exact .inl no
  · exact .inr ⟨v, h', r, x, t, src, tgt, size, next, val, cursor, bytes⟩

/-! ## Hosts side by side -/

def denySource : ExternalOracle .bits32 := fun _ _ _ => .refuse "no public host"
def denyTarget : TargetOracle := fun _ _ _ _ => .refuse "no public host"

/-- Private requests go to one host, public ones to another. -/
def besidePublic (m : Spec.Module) (own pub : TargetOracle) : TargetOracle := fun f args s w =>
  if (m.metaOf f).publicIO then pub f args s w else own f args s w

/-- In every module, `tgt m` answers the private requests as `prims` does. It
runs out of memory only if the result and the requested capacity do not fit, and
a result costs at most that. -/
structure Serves (prims : Primitives) (tgt : Spec.Module → TargetOracle) : Prop where
  related : ∀ (m : Spec.Module) (tables : ClosureTables), OracleRel m (HeapRel tables)
    (withPublic prims denySource) (besidePublic m (tgt m) denyTarget)
  room : ∀ {m : Spec.Module} {tables : ClosureTables} {q : Request .bits32} {h s am args} {w : Nat},
    q.wellFormed m → LiveArgs h q.args → HeapRel tables h s am → TraceRel (SpecValueRel am) args q.args →
    (∀ e, tgt m q.name args s w = .exhausted e → ∃ v h' w' r, prims.meaning q h w = .ok v h' w' r ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q) ∧
    ∀ v h' w' r x t z e, prims.meaning q h w = .ok v h' w' r → tgt m q.name args s w = .ok x t z e →
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' + requestBytes h q

/-- Any related public host may stand beside the private one. -/
theorem Serves.hosts {prims : Primitives} {own : Spec.Module → TargetOracle} (ok : Serves prims own)
    (m : Spec.Module) {src : ExternalOracle .bits32} {pub : TargetOracle}
    (admissible : ExternalOracle.Admissible m src)
    (related : OracleRel m (HeapRel tables) src pub) :
    Hosts m prims (HeapRel tables) (withPublic prims src) (besidePublic m (own m) pub) := by
  have mine := prims.admissible m
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro rt caller q o wf pre v h w r reply
    unfold withPublic at reply
    split at reply
    · exact admissible.preserves rt caller q o wf pre v h w r reply
    · exact mine.preserves rt caller q o wf pre v h w r reply
  · intro ρ q args h k w heaps vals
    unfold withPublic
    cases pub : q.publicIO <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · simpa only [pub] using mine.equivariant ρ q args h k w heaps vals
    · simpa only [pub] using admissible.equivariant ρ q args h k w heaps vals
  · intro q h w _ priv
    simp [withPublic, priv]
  · intro q h s am args w wf typed live rel vals
    have io : (m.metaOf q.name).publicIO = q.publicIO := by
      obtain ⟨_, _, _, _, _, _, io, _⟩ := wf
      exact io
    have a := related q h s am args w wf typed live rel vals
    have b := ok.related m tables q h s am args w wf typed live rel vals
    cases pub : q.publicIO <;>
      simp only [withPublic, besidePublic, io, pub, Bool.false_eq_true, ite_true, ite_false] at a b ⊢
    · exact b
    · exact a

/-- Two private hosts, one for the names that `mine` selects. -/
theorem Serves.select {first second : Primitives} {one two : Spec.Module → TargetOracle}
    (a : Serves first one) (b : Serves second two) (mine : Name → Bool) :
    Serves (Contract.Primitives.select mine first second)
      fun m f args s w => if mine f then one m f args s w else two m f args s w where
  related m tables q h s am args w wf typed live rel vals := by
    have a := a.related m tables q h s am args w wf typed live rel vals
    have b := b.related m tables q h s am args w wf typed live rel vals
    cases e : mine q.name <;> cases pub : (m.metaOf q.name).publicIO <;>
      simp only [withPublic, besidePublic, Contract.Primitives.select, e, pub, Bool.false_eq_true,
        ite_true, ite_false] at a b ⊢ <;> assumption
  room {m tables q h s am args w} wf live rel vals := by
    have a := a.room (w := w) wf live rel vals
    have b := b.room (w := w) wf live rel vals
    cases e : mine q.name <;>
      simp only [Contract.Primitives.select, e, Bool.false_eq_true, ite_true, ite_false] <;> assumption

theorem leaf_serves (table : Name → List Content → Option Content) :
    Serves (leafPrimitives table) (leafHost · table) where
  related m tables := (leaf_hosts m table (tables := tables) (src := denySource) (tgt := denyTarget)
    ⟨fun _ _ _ _ _ _ _ _ _ _ no => (nomatch no), fun _ _ _ _ _ _ _ _ => rfl⟩
    fun _ _ _ _ _ _ _ _ _ _ _ => rfl).related
  room wf live rel vals := by
    obtain ⟨lack, cost⟩ := leafHost_room _ table wf live rel vals
    refine ⟨fun e ex => ?_, fun _ _ _ _ _ _ _ _ src tgt =>
      Nat.le_trans (cost _ _ _ _ _ _ _ _ src tgt) (Nat.le_add_right ..)⟩
    obtain ⟨v, h', w', r, ok, short⟩ := lack e ex
    exact ⟨v, h', w', r, ok, Nat.lt_of_lt_of_le short (Nat.le_add_right ..)⟩

theorem array_serves : Serves arrayPrimitives arrayHost where
  related m tables q h s am args w wf typed live rel vals := by
    have core := wf.1
    have both := arrayHost_agrees m w wf live rel vals
    obtain ⟨_, d, found, ext, _, _, io, _⟩ := wf
    simp only [withPublic, besidePublic, io]
    cases pub : q.publicIO with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rcases both with ⟨r, src, tgt⟩ | ⟨v, h', r, x, t, src, tgt, size, next, val, _⟩
      · rw [show arrayPrimitives.meaning q h w = _ from src, tgt]
      · rw [show arrayPrimitives.meaning q h w = _ from src]
        refine .inr ⟨x, t, am, r.map .report, tgt, Nat.le_of_eq size.symm, .refl _, next, val, ?_⟩
        cases r with
        | none => simp
        | some message =>
          simp only [Option.isSome_some, Bool.or_true, ite_true, Option.map_some]
          intro _ _ _ _
          simp [observed, found, ext, core, io, pub]
  room {m tables q h s am args w} wf live rel vals := by
    rcases arrayHost_agrees m w wf live rel vals with
      ⟨r, src, tgt⟩ | ⟨v, h', r, x, t, src, tgt, _, _, _, cursor, bytes⟩
    · refine ⟨fun _ no => ?_, fun _ _ _ _ _ _ _ _ no => ?_⟩
      · rw [tgt] at no; cases no
      · rw [show arrayPrimitives.meaning q h w = _ from src] at no; cases no
    · refine ⟨fun _ no => ?_, fun _ _ _ _ _ _ _ _ a b => ?_⟩
      · rw [tgt] at no; cases no
      · rw [show arrayPrimitives.meaning q h w = _ from src] at a
        rw [tgt] at b
        cases a
        cases b
        rw [cursor, bytes]
        exact Nat.le_add_right ..

/-! ## The whole table -/

def isArrayRead (f : Name) : Bool := (readOp f).isSome

def tablePrimitives : Primitives := .select isArrayRead arrayPrimitives scalarPrimitives

def tableHost (m : Spec.Module) : TargetOracle := fun f args s w =>
  if isArrayRead f then arrayHost m f args s w else leafHost m scalarTable f args s w

theorem table_serves : Serves tablePrimitives tableHost :=
  array_serves.select (leaf_serves scalarTable) isArrayRead

/-- For every module and every related public host. -/
theorem table_hosts (m : Spec.Module) {src : ExternalOracle .bits32} {pub : TargetOracle}
    (admissible : ExternalOracle.Admissible m src)
    (related : OracleRel m (HeapRel tables) src pub) :
    Hosts m tablePrimitives (HeapRel tables) (withPublic tablePrimitives src)
      (besidePublic m (tableHost m) pub) :=
  table_serves.hosts m admissible related

end Fir.Compiler.Primitives
