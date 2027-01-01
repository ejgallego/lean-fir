module

public import Fir.Compiler.LinkCoverage.PartialRefusal
import all Fir.Wasm.Emit.ResidentClosureAllocation
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Compiler.LinkCoverage.ClosureRefusal
import all Fir.Compiler.LinkCoverage.FirstFailure
import all Fir.Compiler.LinkCoverage.LiteralRefusal
import all Fir.Wasm.Emit.ResidentRuntime
import all Fir.Wasm.Emit.ResidentLiteral

/-! # Checks implied by advancing through a planning step

A projection reaches its actual offset check whenever it is selected. If
any selected field is too wide, the batch fails on the first such offset.
-/

namespace Fir.Compiler.LinkCoverageGeneral.FirstFailure

open Lean Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete

@[expose] public def NoRefusal (step : ResidentLinker.Step) (m : Fir.Wasm.Module) : Prop :=
  ∀ k n, ¬ NativeRejection step m k n

private theorem atMap {α β ε : Type} {xs : Array α} {ys : Array β}
    {f : α → Except ε β} (ok : xs.mapM f = .ok ys) {x : α} (mem : x ∈ xs) :
    ∃ b, f x = .ok b := by
  have aux {l : List α} {bs : List β} (hl : l.mapM f = .ok bs) (hit : x ∈ l) :
      ∃ b, f x = .ok b := by
    induction l generalizing bs with
    | nil => cases hit
    | cons hd tl ih =>
      rw [List.mapM_cons] at hl
      cases h : f hd with
      | error => rw [h] at hl; cases hl
      | ok b =>
        rcases List.mem_cons.mp hit with rfl | rest
        · exact ⟨b,h⟩
        cases ht : tl.mapM f with
        | error => simp [h,ht,Bind.bind,Except.bind] at hl
        | ok => exact ih ht rest
  rw [Array.mapM_eq_mapM_toList] at ok
  cases h : xs.toList.mapM f with
  | error => rw [h] at ok; cases ok
  | ok => exact aux h (Array.mem_toList_iff.mpr mem)

private theorem checkedMap {α β γ ε : Type} {xs : Array α}
    {f : α → Except ε β} {next : Array β → Except ε γ}
    {P : ε → Prop}
    (no : ∀ e, (xs.mapM f >>= next) = .error e → ¬P e)
    (errs : ∀ a ∈ xs, ∀ e, f a = .error e → P e)
    {x : α} (mem : x ∈ xs) : ∃ b, f x = .ok b := by
  cases h : xs.mapM f with
  | ok => exact atMap h mem
  | error e =>
    obtain ⟨a,ma,fail⟩ := mapErrorAt h
    exact (no e (by rw [h]; rfl) (errs a ma e fail)).elim

section Projection
open ResidentRuntime

private theorem coordinates {op : RuntimeOp} (supported : supportsClosureProjection op = true) :
    ∃ name i kind, closureProjectionName? op = some name ∧
      closureProjectionCoordinate? op = some (i,kind) ∧
      (closureProjectionName? (.closureProj `resident (i+2) (i+1) i kind)).isSome = true := by
  cases op with
  | closureProj f a fixed i kind =>
    cases hs : closureProjectionSuffix? kind <;>
      simp [supportsClosureProjection,closureProjectionName?,closureProjectionCoordinate?,hs] at supported ⊢
    exact ⟨i,kind,⟨rfl,rfl⟩,by simp [hs]⟩
  | _ => contradiction

private theorem offsetOK {op : RuntimeOp} (supported : supportsClosureProjection op = true)
    (g : ClosureApplicationGlobals) (recycle : Bool) {e : LinkError}
    (bad : (do
      let some name := closureProjectionName? op |
        throw (LinkError.unsupportedClosureProjection 0 .erased)
      let some (index, kind) := closureProjectionCoordinate? op |
        throw (LinkError.unsupportedClosureProjection 0 .erased)
      let function ← closureProjectionFunction g true index kind recycle
      return {operation := op, name, function : RuntimeBinding}) = .error e) :
    ∃ n, e = .projectionOffsetOverflow n := by
  obtain ⟨name,i,kind,hn,hc,hit⟩ := coordinates supported
  simp only [hn,hc] at bad
  rcases bindError bad with bad | ⟨_,_,bad⟩
  · obtain ⟨nm,hm⟩ := Option.isSome_iff_exists.mp hit
    unfold closureProjectionFunction at bad
    simp only [hm] at bad
    rcases bindError bad with bad | ⟨_,_,bad⟩
    · unfold checkedProjectionOffset at bad
      split at bad <;> cases bad
      exact ⟨_,rfl⟩
    cases bad
  cases bad

public theorem projectionBound {m : Fir.Wasm.Module} {f : Name} {a fixed i : Nat} {kind : AbiKind}
    (no : NoRefusal .closureProjections m)
    (mem : RuntimeOp.closureProj f a fixed i kind ∈ m.runtimeOperations)
    (supported : supportsClosureProjection (.closureProj f a fixed i kind) = true) :
    headerBytes + captureSlotBytes * i < UInt32.size := by
  have avoid : ∀ e, internalizeClosureProjections m false = .error e →
      ¬∃ n, e = .projectionOffsetOverflow n := by
    rintro e fail ⟨n,rfl⟩
    exact no .projectionOffset n ⟨_,fail,.inl ⟨rfl,rfl⟩⟩
  unfold internalizeClosureProjections at avoid
  simp only [validateInput, Bool.false_eq_true, ↓reduceIte] at avoid
  have start {α β : Type} {f : Unit → Except α β} : (pure () >>= f) = f () := rfl
  simp only [start] at avoid
  have incl : ∀ g : Fir.Wasm.Module, g.runtimeOperations = m.runtimeOperations →
      RuntimeOp.closureProj f a fixed i kind ∈ g.runtimeOperations.filter supportsClosureProjection :=
    fun g eq => Array.mem_filter.mpr ⟨by rw [eq]; exact mem,supported⟩
  obtain ⟨_,run⟩ := checkedMap avoid
    (fun op hop e err => offsetOK (Array.mem_filter.mp hop).2 _ _ err)
    (incl _ (by split <;> rfl))
  obtain ⟨name,j,res,hn,hc,hit⟩ := coordinates supported
  simp only [hn,hc] at run
  simp only [closureProjectionCoordinate?] at hc
  split at hc <;> cases hc
  unfold closureProjectionFunction checkedProjectionOffset at run
  by_cases lt : headerBytes + captureSlotBytes * i < UInt32.size
  · exact lt
  obtain ⟨nm,hm⟩ := Option.isSome_iff_exists.mp hit
  simp only [hm,lt,↓reduceIte] at run
  cases run

end Projection

section Literal
open ResidentLiteral

private theorem literalTyped {op : RuntimeOp} {i : Nat} {e : LinkError}
    (supported : isNaturalLiteral op = true ∨ isStringLiteral op = true)
    (bad : literalFunction i op = .error e) : ∃ k n, literalCheck e k n := by
  cases op with
  | literal v kind =>
    cases v with
    | nat x =>
      have good := supported.resolve_right (by intro h; cases h)
      have abi : (RuntimeOp.literal (.nat x) kind).abiWellFormed = true := by
        simp [isNaturalLiteral,isImmediateNatural,isBigNatural] at good
        rcases good with ⟨_,rfl | rfl⟩ | ⟨_,rfl | rfl⟩ <;> rfl
      unfold literalFunction naturalFunction at bad
      simp only [abi, good, ↓reduceIte] at bad
      split at bad
      · rename_i le
        have small : x * 2 + 1 < UInt32.size := by
          change x ≤ 2147483647 at le
          change x * 2 + 1 < 4294967296
          omega
        simp only [checkedWord, small, ↓reduceIte] at bad
        cases bad
      rcases bindError bad with bad | ⟨_,_,bad⟩
      · unfold checkedWord at bad
        split at bad <;> cases bad
        exact ⟨.naturalLimbs,_,.inr (.inl ⟨rfl,rfl⟩)⟩
      rcases bindError bad with bad | ⟨_,_,bad⟩
      · unfold checkedWord at bad
        split at bad <;> cases bad
        exact ⟨.naturalBytes,_,.inr (.inr ⟨rfl,rfl⟩)⟩
      cases bad
    | str s =>
      have good : (kind == .object || kind == .tobject) = true :=
        supported.resolve_left (by intro h; cases h)
      have abi : (RuntimeOp.literal (.str s) kind).abiWellFormed = true := good
      unfold literalFunction stringFunction at bad
      simp only [abi,good,↓reduceIte] at bad
      rcases bindError bad with bad | ⟨_,pass,bad⟩
      · unfold checkedByteCount at bad
        split at bad <;> cases bad
        exact ⟨.stringBytes,_,.inl ⟨rfl,rfl⟩⟩
      unfold checkedByteCount at pass
      split at pass
      case isFalse => cases pass
      rename_i le
      have small : align8 (headerBytes + s.toUTF8.data.toList.length) < UInt32.size := by
        change s.toUTF8.data.toList.length ≤ 2147483647 at le
        change ((32 + s.toUTF8.data.toList.length + 7) / 8) * 8 < 4294967296
        omega
      simp only [checkedWord,small,↓reduceIte] at bad
      cases bad
    | _ => rcases supported with h | h <;> cases h
  | _ => rcases supported with h | h <;> cases h

@[expose] public def LiteralReady (m : Fir.Wasm.Module) (name : Nat → Name) : Prop :=
  m.functions.any (·.name == ResidentAllocator.allocateName) = true ∧
  m.memory = some ResidentRuntime.residentMemory ∧
  ∀ i, m.imports.any (·.declaration? == some (name i)) = false ∧
    m.functions.any (·.name == name i) = false ∧ m.exports.contains (name i) = false

private theorem literalReady {m : Fir.Wasm.Module} {pred : RuntimeOp → Bool} {name : Nat → Name}
    (front : LiteralReady m name)
    (choose : ∀ op, pred op = true → (isNaturalLiteral op = true ∨ isStringLiteral op = true) ∧
      ∀ i, operationName i op = name i)
    (no : ∀ e, internalizeMatching pred m false = .error e → ¬ ∃ k n, literalCheck e k n)
    {op : RuntimeOp} (mem : op ∈ m.runtimeOperations) (sel : pred op = true) :
    ∃ i fn, literalFunction i op = .ok fn := by
  obtain ⟨alloc,memEq,fresh⟩ := front
  unfold internalizeMatching at no
  simp only [Bool.false_eq_true, alloc, memEq, ↓reduceIte] at no
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr (Array.mem_filter.mpr ⟨mem,sel⟩))
  let xs := (m.runtimeOperations.filter pred).toList
  have indexed : (op,j) ∈ xs.zipIdx.toArray := by
    apply List.mem_toArray.mpr
    exact List.mem_iff_getElem.mpr ⟨j,by simpa [xs] using hj,by simp only [List.getElem_zipIdx,xs,eq,Nat.zero_add]⟩
  have row {a : RuntimeOp} {i : Nat} (hi : (a,i) ∈ xs.zipIdx.toArray) :
      pred a = true := by
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (List.mem_toArray.mp hi)
    rw [List.getElem_zipIdx] at he
    have hm := List.getElem_mem (l := xs) (n := j) (by simpa using hj)
    rw [(Prod.mk.inj he).1] at hm
    exact (Array.mem_filter.mp (Array.mem_toList_iff.mp hm)).2
  obtain ⟨b,ok⟩ := checkedMap no (by
    rintro ⟨a,i⟩ hi e err
    obtain ⟨good,nm⟩ := choose a (row hi)
    obtain ⟨im,fn,ex⟩ := fresh i
    simp only [nm,im,fn,ex,Bool.or_self,Bool.false_eq_true,↓reduceIte] at err
    rcases bindError err with err | ⟨_,_,err⟩
    · exact literalTyped good err
    cases err) indexed
  obtain ⟨im,fn,ex⟩ := fresh j
  simp only [(choose op sel).2,im,fn,ex,Bool.or_self,Bool.false_eq_true,↓reduceIte] at ok
  cases h : literalFunction j op with
  | error => rw [h] at ok; cases ok
  | ok f => exact ⟨j,f,h⟩

end Literal


section
open ResidentLiteral

private theorem zeroOk {op : RuntimeOp} {i : Nat} {f : Function}
    (h : literalFunction i op = .ok f) : (literalFunction 0 op).isOk = true := by
  unfold literalFunction at h ⊢
  cases wf : op.abiWellFormed <;> simp only [wf, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · cases h
  cases op with
  | literal v kind =>
    cases v with
    | nat n =>
      dsimp only at h ⊢
      unfold naturalFunction at h ⊢
      cases sel : isNaturalLiteral (.literal (.nat n) kind) <;> simp only [sel,Bool.false_eq_true,↓reduceIte] at h ⊢
      · cases h
      split at h <;> rename_i cond <;> simp only [cond,↓reduceIte]
      · cases hw : checkedWord .immediate (n * 2 + 1) <;> rw [hw] at h <;> first | rfl | cases h
      · cases hw : checkedWord .naturalLimbs (naturalLimbs n).length <;> rw [hw] at h
        · cases h
        simp only [Bind.bind, Except.bind] at h ⊢
        split at h <;> first | rfl | cases h
    | str s =>
      dsimp only at h ⊢
      unfold stringFunction at h ⊢
      split at h <;> try cases h
      rename_i sel
      simp only [sel,↓reduceIte,Bind.bind,Except.bind] at h ⊢
      split at h <;> try cases h
      split at h <;> first | rfl | cases h
    | _ => cases h
  | _ => cases h

public theorem naturalBound {m : Fir.Wasm.Module} {op : RuntimeOp}
    (front : LiteralReady m naturalName) (no : NoRefusal .immediateNaturals m)
    (mem : op ∈ m.runtimeOperations) (sel : isNaturalLiteral op = true) :
    (literalFunction 0 op).isOk = true := by
  obtain ⟨_,_,ok⟩ := literalReady (pred := isNaturalLiteral) front (by
    intro a ha
    refine ⟨.inl ha,?_⟩
    cases a with
    | literal v => cases v <;> first | contradiction | exact fun _ => rfl
    | _ => contradiction) (by
      rintro e bad ⟨k,n,hk⟩
      exact no k n ⟨_,bad,hk⟩) mem sel
  exact zeroOk ok

public theorem stringBound {m : Fir.Wasm.Module} {op : RuntimeOp}
    (front : LiteralReady m stringName) (no : NoRefusal .stringLiterals m)
    (mem : op ∈ m.runtimeOperations) (sel : isStringLiteral op = true) :
    (literalFunction 0 op).isOk = true := by
  obtain ⟨_,_,ok⟩ := literalReady (pred := isStringLiteral) front (by
    intro a ha
    refine ⟨.inr ha,?_⟩
    cases a with
    | literal v => cases v <;> first | contradiction | exact fun _ => rfl
    | _ => contradiction) (by
      rintro e bad ⟨k,n,hk⟩
      exact no k n ⟨_,bad,hk⟩) mem sel
  exact zeroOk ok

end


public theorem checkedBind {α β ε : Type} {x : Except ε α} {next : α → Except ε β}
    {P : ε → Prop} (no : ∀ e, (x >>= next) = .error e → ¬ P e) :
    ∀ e, x = .error e → ¬ P e := by
  rintro e h
  exact no e (by rw [h]; rfl)

public theorem checkedNext {α β ε : Type} {x : Except ε α} {next : α → Except ε β}
    {P : ε → Prop} (no : ∀ e, (x >>= next) = .error e → ¬ P e) {a : α} (ok : x = .ok a) :
    ∀ e, next a = .error e → ¬ P e := by
  intro e h
  exact no e (by rw [ok]; exact h)

section Matches
open ResidentRuntime

private abbrev Safe {α : Type} (x : Except LinkError α) :=
  ∀ e, x = .error e → ¬ ∃ k n, runtimeCheck e k n

private theorem indexBounds (ds : Array (Array AbiKind)) (g : ClosureApplicationGlobals)
    (r : Bool) (i : Nat) (le : i ≤ UInt32.size)
    (no : Safe (closureDescriptorApplicationBody ds g i r)) :
    ds.size ≤ UInt32.size ∧ ∀ j (hj : j < ds.size), i ≤ j → ds[j].size < UInt32.size := by
  unfold closureDescriptorApplicationBody at no
  split at no
  case isFalse => exact ⟨by omega,fun j hj _ => by omega⟩
  rename_i lt
  have fit : i < UInt32.size := by
    apply Classical.byContradiction
    intro large
    exact checkedBind no _ (by simp only [checkedClosureWord,large,↓reduceIte]; rfl)
      ⟨.descriptorIndex,i,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
  have rest := checkedNext no (a := UInt32.ofNat i) (by simp only [checkedClosureWord,fit,↓reduceIte]; rfl)
  have size : ds[i].size < UInt32.size := by
    apply Classical.byContradiction
    intro large
    exact checkedBind rest _ (by simp only [checkedClosureWord,large,↓reduceIte]; rfl)
      ⟨.captureCount,_,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩
  have step := checkedNext rest (a := UInt32.ofNat ds[i].size)
    (by simp only [checkedClosureWord,size,↓reduceIte]; rfl)
  have proj := Nat.lt_of_le_of_lt (projectedBound ds[i]) size
  have app : ∃ body, beginClosureApplication g ds[i] r = .ok body := by
    simp only [beginClosureApplication,checkedClosureWord,proj,↓reduceIte]
    exact ⟨_,rfl⟩
  obtain ⟨body,ok⟩ := app
  obtain ⟨bound,rows⟩ := indexBounds ds g r (i+1) fit (checkedBind (checkedNext step ok))
  refine ⟨bound,?_⟩
  intro j hj ge
  rcases Nat.eq_or_lt_of_le ge with rfl | more
  · exact size
  exact rows j hj more
termination_by ds.size - i


private theorem checkedOk {α ε : Type} {x : Except ε α} {P : ε → Prop}
    (no : ∀ e, x = .error e → ¬P e) (typed : ∀ e, x = .error e → P e) :
    ∃ a, x = .ok a := by
  cases h : x with
  | error e => exact (no e h (typed e h)).elim
  | ok a => exact ⟨_,rfl⟩

private theorem indexError (ds : Array (Array AbiKind)) (g : ClosureApplicationGlobals)
    (r : Bool) (i : Nat) (e : LinkError)
    (fail : closureDescriptorApplicationBody ds g i r = .error e) :
    ∃ k n, runtimeCheck e k n := by
  unfold closureDescriptorApplicationBody at fail
  split at fail
  case isFalse => cases fail
  rcases bindError fail with fail | ⟨_,_,fail⟩
  · obtain ⟨_,rfl⟩ := wordError fail
    exact ⟨.descriptorIndex,_,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
  rcases bindError fail with fail | ⟨_,_,fail⟩
  · obtain ⟨_,rfl⟩ := wordError fail
    exact ⟨.captureCount,_,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩
  rcases bindError fail with fail | ⟨_,_,fail⟩
  · unfold beginClosureApplication at fail
    rcases bindError fail with fail | ⟨_,_,fail⟩
    · obtain ⟨_,rfl⟩ := wordError fail
      exact ⟨.captureCount,_,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩
    cases fail
  rcases bindError fail with fail | ⟨_,_,fail⟩
  · exact indexError ds g r _ e fail
  cases fail
termination_by ds.size - i

private theorem matchBounds {m : Fir.Wasm.Module} {g : ClosureApplicationGlobals}
    (no : NoRefusal .closureMatches m)
    (nonempty : (m.runtimeOperations.filter isClosureMatch).isEmpty = false)
    (globs : existingClosureApplicationGlobals m = .ok g)
    (fresh : m.imports.any (·.declaration? == some takeClosureApplicationName) = false ∧
      m.functions.any (·.name == takeClosureApplicationName) = false ∧
      m.exports.contains takeClosureApplicationName = false)
    (targets : ∀ op ∈ m.runtimeOperations, isClosureMatch op = true →
      ∃ i a b, closureMatchCoordinate? m.closureDispatch op = some (i,a,b)) :
    m.closureDescriptors.size ≤ UInt32.size ∧
    (∀ d ∈ m.closureDescriptors, d.size < UInt32.size) ∧
    ∀ op ∈ m.runtimeOperations, ∀ i a b,
      closureMatchCoordinate? m.closureDispatch op = some (i,a,b) →
      i < UInt32.size ∧ a < UInt32.size ∧ b < UInt32.size := by
  have avoid : Safe (internalizeClosureMatches m false) := by
    rintro e fail ⟨k,n,hk⟩
    exact no k n ⟨_,fail,hk⟩
  unfold internalizeClosureMatches at avoid
  have start {α β γ : Type} {f : α → Except β γ} {v : α} : (Except.ok v >>= f) = f v := rfl
  simp only [validateInput, Bool.false_eq_true, ↓reduceIte,pure,Except.pure,start,
    nonempty,globs,fresh.1,fresh.2.1,fresh.2.2,Bool.or_self] at avoid
  have take := checkedBind avoid
  unfold takeClosureApplicationFunction at take
  have safe := checkedBind take
  obtain ⟨sz,rows⟩ := indexBounds _ _ _ _ (Nat.zero_le _) safe
  obtain ⟨body,ok⟩ := checkedOk safe (indexError _ _ _ _)
  have next := checkedNext avoid (a := _) (by unfold takeClosureApplicationFunction; rw [ok]; rfl)
  refine ⟨sz,?_,?_⟩
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hd
    exact rows i hi (Nat.zero_le i)
  intro op mem i a b hit
  have sel : isClosureMatch op = true := by cases op <;> first | rfl | cases hit
  obtain ⟨binding,pass⟩ := checkedMap next (by
    intro o ho e fail
    obtain ⟨mem,sel⟩ := Array.mem_filter.mp ho
    obtain ⟨j,x,y,coord⟩ := targets o mem sel
    simp only [closureMatchName?,coord,Option.map_some] at fail
    rcases bindError fail with fail | ⟨_,_,fail⟩
    · unfold closureMatchFunction at fail
      simp only [closureMatchName?,coord,Option.map_some] at fail
      rcases bindError fail with fail | ⟨_,_,fail⟩
      · obtain ⟨_,rfl⟩ := wordError fail
        exact ⟨.targetIndex,_,.inr (.inl ⟨rfl,rfl⟩)⟩
      rcases bindError fail with fail | ⟨_,_,fail⟩
      · obtain ⟨_,rfl⟩ := wordError fail
        exact ⟨.closureArity,_,.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))⟩
      rcases bindError fail with fail | ⟨_,_,fail⟩
      · obtain ⟨_,rfl⟩ := wordError fail
        exact ⟨.captureCount,_,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩
      cases fail
    cases fail) (Array.mem_filter.mpr ⟨mem,sel⟩)
  simp only [closureMatchName?,closureMatchFunction,hit,Option.map_some,checkedClosureWord] at pass
  split at pass <;> try cases pass
  split at pass <;> try cases pass
  split at pass <;> try cases pass
  exact ⟨by assumption,by assumption,by assumption⟩

end Matches


section Release
open ResidentRelease

private theorem releaseFields {ds : List (Array AbiKind)} {r : Bool} {i : Nat}
    (size : i + ds.length < UInt32.size)
    (no : ∀ e, descriptorReleaseBody r ds i = .error e → ¬ ∃ k n, releaseCheck e k n) :
    ∀ d ∈ ds, d.size < UInt32.size := by
  induction ds generalizing i with
  | nil => simp
  | cons d tl ih =>
    rw [descriptorReleaseBody] at no
    simp only [List.length_cons] at size
    have step := checkedNext no (a := UInt32.ofNat i) (by
      simp only [checkedWord, show i < UInt32.size from by omega, ↓reduceIte]; rfl)
    have fit : d.size < UInt32.size := by
      apply Classical.byContradiction
      intro large
      exact checkedBind step _ (by simp only [checkedWord,large,↓reduceIte]; rfl)
        ⟨.captureCount,_,.inr (.inr ⟨rfl,rfl⟩)⟩
    have rest := checkedNext step (a := UInt32.ofNat d.size)
      (by simp only [checkedWord,fit,↓reduceIte]; rfl)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · exact fit
    exact ih (by omega) (checkedBind rest) x later

public theorem releaseBounds {ds : Array (Array AbiKind)} {r : Bool}
    (no : ∀ e, decrementOnceFunction ds r = .error e → ¬ ∃ k n, releaseCheck e k n) :
    ds.size < UInt32.size ∧ ∀ d ∈ ds, d.size < UInt32.size := by
  unfold decrementOnceFunction at no
  split at no
  · exact (no _ rfl ⟨.descriptorCount,_,.inl ⟨rfl,rfl⟩⟩).elim
  rename_i fit
  unfold decrementOnceBody alignedReleaseBody liveReleaseBody ordinaryReleaseBody
    lastReferenceReleaseBody ownedReleaseBody at no
  refine ⟨by omega,?_⟩
  intro d mem
  apply releaseFields (ds := ds.toList) (r := r) (i := 0) _ _ d (Array.mem_toList_iff.mpr mem)
  · simp; omega
  · repeat' first | exact no | replace no := checkedBind no

end Release


section Allocation
open ResidentClosureAllocation

@[expose] public def AllocationSafe {α : Type} (x : Except ResidentClosureAllocation.LinkError α) :=
  ∀ e, x = .error e → ¬ ∃ k n, closureCheck e k n

public theorem allocationBounds {indices : Std.HashMap (Array AbiKind) Nat} {ord i : Nat}
    {fields : Array AbiKind} {kind : AbiKind}
    (no : AllocationSafe (partialApplicationFunction indices ord fields kind))
    (res : kind.isObjectLike = true) (atIndex : indices.get? fields = some i) :
    i < UInt32.size ∧ fields.size < UInt32.size ∧
    (ClosureLayout.ofCaptures fields).allocationBytes < UInt32.size := by
  unfold partialApplicationFunction partialApplicationFunctionForKey at no
  simp only [res,↓reduceIte,atIndex] at no
  have fit : i < UInt32.size := by
    apply Classical.byContradiction
    intro large
    exact checkedBind no _ (by simp only [checkedWord,large,↓reduceIte]; rfl)
      ⟨.descriptorIndex,i,.inr (.inl ⟨rfl,rfl⟩)⟩
  have rest := checkedNext no (a := UInt32.ofNat i) (by simp only [checkedWord,fit,↓reduceIte]; rfl)
  have size : fields.size < UInt32.size := by
    apply Classical.byContradiction
    intro large
    exact checkedBind rest _ (by simp only [checkedWord,large,↓reduceIte]; rfl)
      ⟨.captureCount,_,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
  have step := checkedNext rest (a := UInt32.ofNat fields.size)
    (by simp only [checkedWord,size,↓reduceIte]; rfl)
  refine ⟨fit,size,?_⟩
  apply Classical.byContradiction
  intro large
  exact checkedBind step _ (by simp only [checkedWord,large,↓reduceIte]; rfl)
    ⟨.closureBytes,_,.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))⟩

private theorem targetBounds {α : Type} {i a : Nat} {next : UInt32 → UInt32 → Except LinkError α}
    (no : AllocationSafe (do
      let x ← checkedWord .targetIndex i
      let y ← checkedWord .closureArity a
      next x y)) : i < UInt32.size ∧ a < UInt32.size := by
  have fit : i < UInt32.size := by
    apply Classical.byContradiction
    intro large
    exact checkedBind no _ (by simp only [checkedWord,large,↓reduceIte]; rfl)
      ⟨.targetIndex,i,.inl ⟨rfl,rfl⟩⟩
  have rest := checkedNext no (a := UInt32.ofNat i) (by simp only [checkedWord,fit,↓reduceIte]; rfl)
  refine ⟨fit,?_⟩
  apply Classical.byContradiction
  intro large
  exact checkedBind rest _ (by simp only [checkedWord,large,↓reduceIte]; rfl)
    ⟨.closureArity,_,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩

end Allocation

end Fir.Compiler.LinkCoverageGeneral.FirstFailure
