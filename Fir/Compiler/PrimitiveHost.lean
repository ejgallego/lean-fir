module

public import Fir.Compiler.PrimitiveHeap
public import Fir.Compiler.PrimitiveTable
public import Fir.LeanIR.Spec.Ownership.Params

@[expose] public section

set_option autoImplicit false

/-!
# A Wasm32 host for a table of leaf primitives

A host serves one module, so it reads each argument at the type that the module
declares for it. It then applies the same Lean function as the source, and
allocates the result. `leaf_hosts` holds for every module, table and public
host: it needs no assumption about signatures.

The host answers `.exhausted` only if the result does not fit, see `leafHost_room`.
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap

variable {tables : ClosureTables} {s : MemoryState} {am : AddrMap} {h : Heap .bits32}

/-! ## Arguments -/

/-- A value points to live objects only. -/
def LiveValue (h : Heap .bits32) (v : Value .bits32) : Prop := ∀ l, pointsTo v l → LiveAt h l

theorem LiveArgs.value {vs : Array (Value .bits32)} (live : LiveArgs h vs) {v : Value .bits32} (mem : v ∈ vs) :
    LiveValue h v := fun _ points => live _ (.root mem points)

/-- Each argument alone is live too. -/
theorem LiveArgs.one {vs : Array (Value .bits32)} (live : LiveArgs h vs) {v : Value .bits32} (mem : v ∈ vs) :
    LiveArgs h #[v] := by
  intro l reach
  refine live l ?_
  induction reach with
  | root at_ points => exact .root (by simp only [List.mem_toArray, List.mem_singleton] at at_; exact at_ ▸ mem) points
  | field _ cell alive at_ points ih => exact .field ih cell alive at_ points

/-- A relation on live addresses only sees live values. -/
theorem LiveMappedHeapRel.value (rel : LiveMappedHeapRel tables h s am) {c : ConcreteValue} {v : Value .bits32}
    (val : SpecValueRel am c v) : LiveValue h v := by
  intro l points
  cases val with
  | heap k a map _ => cases points; exact rel.2 _ a map
  | _ => cases points

/-- A relation on live addresses only sees live arguments. -/
theorem LiveMappedHeapRel.args (rel : LiveMappedHeapRel tables h s am) {args : Array ConcreteValue}
    {vs : Array (Value .bits32)} (vals : TraceRel (SpecValueRel am) args vs) : LiveArgs h vs := by
  intro l reach
  cases reach with
  | root at_ points =>
    obtain ⟨i, lt, rfl⟩ := Array.getElem_of_mem at_
    exact rel.value (vals.2 i (vals.1 ▸ lt) lt) l points
  | @field k c v _ _ cell alive at_ points =>
    obtain ⟨a, _, _, hdr, _, _, _, obj⟩ := rel.1.live k c cell alive
    obtain ⟨i, lt, rfl⟩ := Array.getElem_of_mem at_
    have there := Array.getElem?_eq_getElem lt
    revert obj there points
    generalize c.object.fields[i] = v
    unfold ObjectRel HeapObject.fields
    cases c.object with
    | ctor x =>
      intro obj points there
      obtain ⟨w, _, val⟩ := obj.objectFields i v there
      exact rel.value val.toValueRel _ points
    | closure f n xs =>
      rintro ⟨_, _, _, _, _, kinds, _, _, size, each⟩ points there
      obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp there
      obtain ⟨_, w, _, val⟩ := each i _ v (Array.getElem?_eq_getElem (size ▸ lt)) there
      rcases val with val | ⟨_, _, plain⟩
      · exact rel.value val.toValueRel _ points
      · cases plain.symm.trans points
    | array xs =>
      rintro ⟨_, _, _, _, _, _, words⟩ points there
      obtain ⟨w, _, val⟩ := words i v there
      exact rel.value val.toValueRel _ points
    | _ => intro _ _ there; simp at there

/-- What a word of an object type stands for. -/
def decodeWord (s : MemoryState) (w : Word32) : Option Content :=
  match w.classify with
  | .immediate => w.decodeImmediate?.bind fun n =>
      if p : n ≤ WordSize.bits32.maxTaggedPayload then some (.tagged n p) else none
  | .heap => (readObject s w).map .leaf
  | .sentinel => some .erased
  | .invalid => none

def decode (s : MemoryState) : ImpureType → ConcreteValue → Option Content
  | .scalar .uint8, .word32 w => some (.scalar (.uint8 (.ofNat w.value)))
  | .scalar .uint16, .word32 w => some (.scalar (.uint16 (.ofNat w.value)))
  | .scalar .uint32, .word32 w => some (.scalar (.uint32 (.ofNat w.value)))
  | .scalar .usize, .word32 w => some (.scalar (.usize (BitVec.ofNat 32 w.value)))
  | .scalar .uint64, .word64 v => some (.scalar (.uint64 v))
  | .scalar .float32, .float32 v => some (.scalar (.float32 v))
  | .scalar .float, .float64 v => some (.scalar (.float v))
  | .scalar _, _ => none
  | _, .word32 w => decodeWord s w
  | _, _ => none

/-- Is this argument the address of an object? -/
def isRef : ImpureType → ConcreteValue → Bool
  | .scalar _, _ => false
  | _, .word32 w => w.classify == .heap
  | _, _ => false

theorem checked_scalar {v : Value .bits32} {w : Value .bits32} {t : ScalarType}
    (ok : checkedValue v (.scalar t) = .ok w) : ∃ x, v = .scalar x ∧ x.type = t := by
  cases v with
  | object r => cases r <;> cases ok
  | erased => cases ok
  | scalar x =>
    refine ⟨x, rfl, ?_⟩
    cases x <;> cases t <;> first | rfl | cases ok

theorem checked_word {v w : Value .bits32} {t : ImpureType} (other : ∀ u, t ≠ .scalar u)
    (ok : checkedValue v t = .ok w) : ∀ x, v ≠ .scalar x := by
  rintro x rfl
  cases t with
  | scalar u => exact other u rfl
  | _ => cases x <;> cases ok

theorem decodeWord_eq (rel : HeapRel tables h s am) {w : Word32} {v : Value .bits32}
    (alive : LiveValue h v) (val : SpecValueRel am (.word32 w) v) (word : ∀ x, v ≠ .scalar x) :
    decodeWord s w = content h v ∧ (w.classify == .heap) = !v.loc?.isNone := by
  cases val with
  | tagged p bound =>
    simp only [decodeWord, classify_encodeImmediate_bits32, decode_encodeImmediate_bits32,
      Option.bind_some, dite_eq_left bound]
    exact ⟨rfl, rfl⟩
  | heap l _ map heap =>
    obtain ⟨c, cell, live⟩ := alive l rfl
    refine ⟨?_, by rw [heap]; rfl⟩
    simp only [decodeWord, heap, readObject_eq rel map heap cell live, content, cell,
      Option.bind_eq_bind, Option.bind_some, live, Bool.true_and]
    split <;> rfl
  | erased =>
    simp only [decodeWord, Word32.classify_zero]
    exact ⟨rfl, rfl⟩
  | _ => exact absurd rfl (word _)

theorem decode_eq (rel : HeapRel tables h s am) {c : ConcreteValue} {v w : Value .bits32}
    {t : ImpureType} (alive : LiveValue h v) (val : SpecValueRel am c v) (ok : checkedValue v t = .ok w) :
    decode s t c = content h v ∧ isRef t c = !v.loc?.isNone := by
  cases t with
  | scalar t =>
    obtain ⟨x, rfl, rfl⟩ := checked_scalar ok
    refine ⟨?_, rfl⟩
    cases val <;> simp [decode, content, ScalarValue.type, Word32.ofUInt8, Word32.ofUInt16,
      Word32.ofUInt32]
  | _ =>
    have word := checked_word (by intro u e; cases e) ok
    cases c with
    | word32 a => exact decodeWord_eq rel alive val word
    | _ => cases val <;> exact absurd rfl (word _)

def paramType (p : Spec.Param) : ImpureType := (ImpureType.ofExpr? p.type).getD .tobject

def contentsAt (s : MemoryState) (ps : Array Spec.Param) (args : Array ConcreteValue) :
    Option (List Content) :=
  (ps.toList.zip args.toList).mapM fun (p, c) => decode s (paramType p) c

def allLentAt (ps : Array Spec.Param) (args : Array ConcreteValue) : Bool :=
  (ps.toList.zip args.toList).all fun (p, c) => p.borrow || !isRef (paramType p) c

theorem arguments_eq (rel : HeapRel tables h s am) {ps : Array Spec.Param}
    {vs : Array (Value .bits32)} {cs : Array ConcreteValue} {env out : Env .bits32}
    (alive : ∀ v ∈ vs, LiveValue h v) (typed : bindParams env ps vs = .ok out) (vals : TraceRel (SpecValueRel am) cs vs) :
    contentsAt s ps cs = contents h vs ∧ allLentAt ps cs = allLent ps vs := by
  obtain ⟨size, types⟩ := RC.bindParams_typed typed
  obtain ⟨len, each⟩ := vals
  obtain ⟨ps⟩ := ps
  obtain ⟨vs⟩ := vs
  obtain ⟨cs⟩ := cs
  simp only [List.size_toArray, List.getElem_toArray] at size len each types
  unfold contentsAt contents allLentAt allLent
  simp only
  clear typed
  induction ps generalizing vs cs with
  | nil =>
    cases vs with
    | nil => cases cs <;> simp_all
    | cons => simp at size
  | cons p ps ih =>
    cases vs with
    | nil => simp at size
    | cons v vs =>
      cases cs with
      | nil => simp at len
      | cons c cs =>
        obtain ⟨t, w, ty, ok⟩ := types (p, v) (by simp)
        have first := decode_eq rel (alive v (by simp)) (each 0 (by simp) (by simp)) ok
        have rest := ih vs (fun u mem => alive u (by simp only [List.mem_toArray, List.mem_cons] at mem ⊢; exact .inr mem))
          (fun q mem => types q (by simp only [List.zip_cons_cons]; exact List.mem_cons_of_mem _ mem))
          cs (by simpa using size) (by simpa using len)
          (fun i a b => by simpa using each (i + 1) (by simpa using a) (by simpa using b))
        have type : paramType p = t := by simp only at ty; simp [paramType, ty]
        simp only [List.getElem_cons_zero] at first
        simp only [List.zip_cons_cons, List.mapM_cons, List.all_cons, type, first.1, first.2,
          rest.1, rest.2, Bool.not_not]
        exact ⟨trivial, trivial⟩

/-! ## The host -/

def lane : ScalarValue .bits32 → ConcreteValue
  | .uint8 v => .word32 (.ofUInt8 v)
  | .uint16 v => .word32 (.ofUInt16 v)
  | .uint32 v => .word32 (.ofUInt32 v)
  | .usize v => .word32 (.ofUInt32 (.ofBitVec v))
  | .uint64 v => .word64 v
  | .float32 v => .float32 v
  | .float v => .float64 v

theorem lane_rel (x : ScalarValue .bits32) : SpecValueRel am (lane x) (.scalar x) := by
  cases x <;> constructor

/-- Return a content. The last case does not occur, see `allocateLeaf_enough`. -/
def answer (s : MemoryState) (w : Nat) : Content → TargetReply
  | .erased => .ok (.word32 .zero) s w none
  | .scalar x => .ok (lane x) s w none
  | .tagged n p => .ok (.word32 (.encodeImmediate n p)) s w none
  | .leaf o =>
    if lack : wordModulus - s.heapCursor < cellBytes o then
      .exhausted ⟨.heapMemory, "allocate a primitive result", 0, _, _, lack⟩
    else match allocateLeaf s o with
      | .ok (t, a) => .ok (.word32 a) t w none
      | .error _ => .refuse "allocation failed"

/-- The content has this type as a result. No heap is needed to tell. -/
def hasType (c : Content) (t : ImpureType) : Bool := (build #[] c).2.matchesType t

/-- The host for a table in the module `m`. -/
def leafHost (m : Spec.Module) (table : Name → List Content → Option Content) : TargetOracle :=
  fun f args s w =>
    match m.program.findDecl? f with
    | none => .refuse "undeclared primitive"
    | some d =>
      if allLentAt d.params args && (m.metaOf f).resultMode == .owned then
        match (contentsAt s d.params args).bind (table f) with
        | none => .refuse "unsupported arguments"
        | some c =>
          if answerable c && ((ImpureType.ofExpr? d.type).any (hasType c)) then answer s w c
          else .refuse "unsupported result"
      else .refuse "unsupported ownership"

/-- Both sides refuse with the same reason, or answer with the same content. -/
theorem leafHost_agrees (m : Spec.Module) (table : Name → List Content → Option Content)
    {q : Request .bits32} {args : Array ConcreteValue} (w : Nat) (wf : q.wellFormed m)
    (live : LiveArgs h q.args) (rel : HeapRel tables h s am) (vals : TraceRel (SpecValueRel am) args q.args) :
    (∃ r, (leafPrimitives table).meaning q h w = .refuse r ∧
      leafHost m table q.name args s w = .refuse r) ∨
    ∃ c, answerable c = true ∧
      (leafPrimitives table).meaning q h w = .ok (build h c).2 (build h c).1 w ∧
      leafHost m table q.name args s w = answer s w c := by
  obtain ⟨_, d, found, _, params, type, _, mode, env, typed⟩ := wf
  obtain ⟨same, lent⟩ := arguments_eq rel (fun _ mem => LiveArgs.value live mem) typed vals
  have fits (c : Content) : (build h c).2.matchesType q.result = hasType c q.result := by
    cases c <;> rfl
  change (∃ r, leafMeaning (table q.name) q h w = _ ∧ _) ∨ ∃ c, _ ∧ leafMeaning (table q.name) q h w = _ ∧ _
  unfold leafMeaning leafHost
  simp only [found, ← params, type, mode, same, lent, fits, Option.any_some]
  split
  · cases (contents h q.args).bind (table q.name) with
    | none => exact .inl ⟨_, rfl, rfl⟩
    | some c =>
      simp only
      split
      · next fine =>
        rw [Bool.and_eq_true] at fine
        exact .inr ⟨c, fine.1, rfl, rfl⟩
      · exact .inl ⟨_, rfl, rfl⟩
  · exact .inl ⟨_, rfl, rfl⟩

/-- The answer of the target, for a content that the source returns. -/
theorem answer_related (rel : HeapRel tables h s am) (w : Nat) {c : Content}
    (fine : answerable c = true) :
    (∃ e, answer s w c = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes (build h c).1) ∨
    ∃ x t am', answer s w c = .ok x t w none ∧ h.size ≤ (build h c).1.size ∧ am.Extends am' ∧
      HeapRel tables (build h c).1 t am' ∧ SpecValueRel am' x (build h c).2 ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes (build h c).1 := by
  cases c with
  | erased => exact .inr ⟨_, s, am, rfl, Nat.le_refl _, .refl _, rel, .erased, Nat.le_refl _⟩
  | scalar x => exact .inr ⟨_, s, am, rfl, Nat.le_refl _, .refl _, rel, lane_rel x, Nat.le_refl _⟩
  | tagged n p => exact .inr ⟨_, s, am, rfl, Nat.le_refl _, .refl _, rel, .tagged n p, Nat.le_refl _⟩
  | leaf o =>
    have charge : heapBytes (build h (.leaf o)).1 = heapBytes h + objectBytes o := heapBytes_alloc o
    have cost := cellBytes_le o
    by_cases lack : wordModulus - s.heapCursor < cellBytes o
    · refine .inl ⟨_, by simp only [answer]; exact dite_eq_left lack, ?_⟩
      omega
    · obtain ⟨t, a, ok⟩ := allocateLeaf_enough rel fine (Nat.le_of_not_lt lack)
      have new := allocateLeaf_placed rel fine ok
      obtain ⟨wider, next, val⟩ := new.related rel
      refine .inr ⟨.word32 a, t, _, ?_, by simp [build, alloc], wider, next, val, ?_⟩
      · simp only [answer, dite_eq_right lack, ok]
      · have := new.spent
        omega

/-- The host runs out of memory only if the result does not fit, and a result
costs at most its charge in the source. -/
theorem leafHost_room (m : Spec.Module) (table : Name → List Content → Option Content)
    {q : Request .bits32} {args : Array ConcreteValue} {w : Nat} (wf : q.wellFormed m)
    (live : LiveArgs h q.args) (rel : HeapRel tables h s am) (vals : TraceRel (SpecValueRel am) args q.args) :
    (∀ e, leafHost m table q.name args s w = .exhausted e →
      ∃ v h' w' r, (leafPrimitives table).meaning q h w = .ok v h' w' r ∧
        wordModulus + heapBytes h < s.heapCursor + heapBytes h') ∧
    ∀ v h' w' r x t z e, (leafPrimitives table).meaning q h w = .ok v h' w' r →
      leafHost m table q.name args s w = .ok x t z e →
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' := by
  rcases leafHost_agrees m table w wf live rel vals with ⟨r, src, tgt⟩ | ⟨c, fine, src, tgt⟩
  · rw [src, tgt]
    exact ⟨fun _ no => (nomatch no), fun _ _ _ _ _ _ _ _ no => nomatch no⟩
  · rw [src, tgt]
    rcases answer_related rel w fine with ⟨e, eq, full⟩ | ⟨x, t, am', eq, _, _, _, _, cost⟩
    · rw [eq]
      exact ⟨fun _ _ => ⟨_, _, _, _, rfl, full⟩, fun _ _ _ _ _ _ _ _ _ no => nomatch no⟩
    · rw [eq]
      refine ⟨fun _ no => (nomatch no), ?_⟩
      intro _ _ _ _ _ _ _ _ a b
      cases a
      cases b
      exact cost

/-! ## Together with a public host -/

/-- Private requests go to the table, public ones to the given host. -/
def withPublic (prims : Primitives) (src : ExternalOracle .bits32) : ExternalOracle .bits32 :=
  fun q h w => if q.publicIO then src q h w else prims.meaning q h w

def withPublicHost (m : Spec.Module) (table : Name → List Content → Option Content)
    (tgt : TargetOracle) : TargetOracle :=
  fun f args s w => if (m.metaOf f).publicIO then tgt f args s w else leafHost m table f args s w

/-- For every module and table, a related pair of public hosts gives related
hosts whose private primitives are those of the table. -/
theorem leaf_hosts (m : Spec.Module) (table : Name → List Content → Option Content)
    {src : ExternalOracle .bits32} {tgt : TargetOracle}
    (admissible : ExternalOracle.Admissible m src)
    (related : OracleRel m (HeapRel tables) src tgt) :
    Hosts m (leafPrimitives table) (HeapRel tables)
      (withPublic (leafPrimitives table) src) (withPublicHost m table tgt) := by
  have own := (leafPrimitives table).admissible m
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro rt caller q o wf pre v h w r reply
    unfold withPublic at reply
    split at reply
    · exact admissible.preserves rt caller q o wf pre v h w r reply
    · exact own.preserves rt caller q o wf pre v h w r reply
  · intro ρ q args h k w heaps vals
    unfold withPublic
    cases pub : q.publicIO <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · simpa only [pub] using own.equivariant ρ q args h k w heaps vals
    · simpa only [pub] using admissible.equivariant ρ q args h k w heaps vals
  · intro q h w _ priv
    simp [withPublic, priv]
  · intro q h s am args w wf typed live rel vals
    have io : (m.metaOf q.name).publicIO = q.publicIO := by
      obtain ⟨_, _, _, _, _, _, io, _⟩ := wf
      exact io
    cases pub : q.publicIO with
    | true =>
      have := related q h s am args w wf typed live rel vals
      simpa only [withPublic, withPublicHost, io, pub, ite_true] using this
    | false =>
      simp only [withPublic, withPublicHost, io, pub, Bool.false_eq_true, ite_false]
      rcases leafHost_agrees m table w wf live rel vals with ⟨r, src, tgt⟩ | ⟨c, fine, src, tgt⟩
      · rw [src, tgt]
      · rw [src, tgt]
        rcases answer_related rel w fine with ⟨e, eq, _⟩ | ⟨x, t, am', eq, size, wider, next, val, _⟩
        · exact .inl ⟨e, eq⟩
        · exact .inr ⟨x, t, am', none, eq, size, wider, next, val, by simp⟩

/-- The table of private primitives, with nothing for other names. -/
def scalarTable (f : Name) (args : List Content) : Option Content := do (← leafTable f) args

/-- `leafHost` satisfies `Contract.Frugal`: it exhausts only when the source
growth does not fit above the heap cursor, and spends at most the source charge. -/
theorem leafHost_frugal (m : Spec.Module) (table : Name → List Content → Option Content) :
    Frugal m (HeapRel tables) (leafPrimitives table).meaning (leafHost m table) := by
  intro q h s am args w wf _ live rel vals
  obtain ⟨noEx, bound⟩ := leafHost_room m table wf live rel vals
  refine ⟨fun v h' w' r ok room e ex => ?_, fun _ _ _ _ _ _ _ _ src tgt =>
    Nat.le_trans (bound _ _ _ _ _ _ _ _ src tgt) (Nat.le_add_right ..)⟩
  obtain ⟨_, _, _, _, ok', lack⟩ := noEx e ex
  rw [ok] at ok'
  cases ok'
  omega

/-- Combining a frugal public host with `leafHost` stays frugal. -/
theorem withPublicHost_frugal (m : Spec.Module) (table : Name → List Content → Option Content)
    {src : ExternalOracle .bits32} {tgt : TargetOracle}
    (pub : Frugal m (HeapRel tables) src tgt) :
    Frugal m (HeapRel tables)
      (withPublic (leafPrimitives table) src) (withPublicHost m table tgt) := by
  intro q h s am args w wf typed live rel vals
  have io : (m.metaOf q.name).publicIO = q.publicIO := by
    obtain ⟨_, _, _, _, _, _, io, _⟩ := wf
    exact io
  cases hPub : q.publicIO with
  | true =>
    have hF := pub q h s am args w wf typed live rel vals
    simpa only [withPublic, withPublicHost, io, hPub, ite_true] using hF
  | false =>
    have hF := leafHost_frugal (tables := tables) m table q h s am args w wf typed live rel vals
    simpa only [withPublic, withPublicHost, io, hPub, Bool.false_eq_true, ite_false] using hF

/-- A program without public requests needs no other host. -/
theorem scalar_hosts (m : Spec.Module) :
    Hosts m scalarPrimitives (HeapRel tables)
      (withPublic scalarPrimitives fun _ _ _ => .refuse "no public host")
      (withPublicHost m scalarTable fun _ _ _ _ => .refuse "no public host") :=
  leaf_hosts m scalarTable
    ⟨fun _ _ _ _ _ _ _ _ _ _ no => (nomatch no), fun _ _ _ _ _ _ _ _ => rfl⟩
    fun _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- The scalar primitive host is also `Frugal`, including for allocating
primitives such as `Nat.pow`. -/
theorem scalar_frugal (m : Spec.Module) :
    Frugal m (HeapRel tables)
      (withPublic scalarPrimitives fun _ _ _ => .refuse "no public host")
      (withPublicHost m scalarTable fun _ _ _ _ => .refuse "no public host") :=
  withPublicHost_frugal m scalarTable fun _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨fun _ _ _ _ no => (nomatch no), fun _ _ _ _ _ _ _ _ no => (nomatch no)⟩

end Fir.Compiler.Primitives
