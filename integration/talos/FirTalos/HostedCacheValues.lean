module

public import FirTalos.HostedCachePublication
public import FirTalos.HostedDirectCall
public import FirTalos.HostedCacheSource
import all FirTalos.HostedCacheSource

/-!
# Source values and the physical types of initial cache slots

The runtime tag for a reuse token does not prescribe a source value. Source
declaration results exclude that kind before applying compatibility.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open private lookup_cache_rel lookup_none_cache_rel from FirTalos.HostedCacheSource
open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete

/-- Every initialized declared cache value has the runtime shape required by
its descriptor. -/
def CacheValues (ds : List (Name × AbiKind))
    (gs : List (Name × Spec.Value .bits32)) : Prop :=
  ∀ name kind value, (name, kind) ∈ ds → gs.lookup name = some value →
    ValueMatchesKind kind value

theorem CachePayload.matchesKind {am : AddrMap} {kind : AbiKind}
    {c : ConcreteValue} {v : Spec.Value .bits32}
    (payload : CachePayload am kind c v) : ValueMatchesKind kind v := by
  cases payload with
  | scalar value =>
      cases value with
      | uint8 u => exact ⟨u, rfl⟩
      | uint16 u => exact ⟨u, rfl⟩
      | uint32 u => exact ⟨u, rfl⟩
      | uint64 u => exact ⟨u, rfl⟩
      | usize u => exact ⟨u, rfl⟩
      | float32 u => exact ⟨u, rfl⟩
      | float u => exact ⟨u, rfl⟩
  | @object _ address _ objectKind objectRelated =>
      cases objectRelated with
      | tagged tag bound =>
          cases kind <;> simp_all [ValueMatchesKind, AbiKind.isObjectLike]
      | heap location addr mapped isHeap =>
          cases kind <;> simp_all [ValueMatchesKind, AbiKind.isObjectLike]
      | erased =>
          cases kind <;> simp_all [ValueMatchesKind, AbiKind.isObjectLike]

private theorem cacheKey_eq_of_nodup
    {ds : List (Name × AbiKind)}
    (unique : (ds.map Prod.fst).Nodup)
    {left right : Name × AbiKind}
    (leftMem : left ∈ ds) (rightMem : right ∈ ds)
    (sameName : left.1 = right.1) : left = right := by
  induction ds with
  | nil => simp at leftMem
  | cons head tail ih =>
      have namesUnique := List.nodup_cons.mp unique
      rcases List.mem_cons.mp leftMem with leftHead | leftTail
      · subst left
        rcases List.mem_cons.mp rightMem with rightHead | rightTail
        · subst right
          rfl
        · have tailName : head.1 ∈ tail.map Prod.fst := by
            apply List.mem_map.mpr
            exact ⟨right, rightTail, sameName.symm⟩
          exact False.elim (namesUnique.1 tailName)
      · rcases List.mem_cons.mp rightMem with rightHead | rightTail
        · subst right
          have tailName : head.1 ∈ tail.map Prod.fst := by
            apply List.mem_map.mpr
            exact ⟨left, leftTail, sameName⟩
          exact False.elim (namesUnique.1 tailName)
        · exact ih namesUnique.2 leftTail rightTail

private theorem lookup_cons_other
    {name other : Name} {value : Spec.Value .bits32}
    {gs : List (Name × Spec.Value .bits32)} (different : other ≠ name) :
    List.lookup other ((name, value) :: gs) = gs.lookup other := by
  have keyNe : (other == name) = false := (beq_eq_false_iff_ne).2 different
  rw [List.lookup_cons]
  simp only [keyNe]

theorem CacheValues.publish
    {ds : List (Name × AbiKind)} {gs : List (Name × Spec.Value .bits32)}
    {am : AddrMap} {name : Name} {kind : AbiKind}
    {concrete : ConcreteValue} {value : Spec.Value .bits32}
    (before : CacheValues ds gs)
    (declared : (name, kind) ∈ ds)
    (unique : (ds.map Prod.fst).Nodup)
    (payload : CachePayload am kind concrete value) :
    CacheValues ds ((name, value) :: gs) := by
  intro other otherKind otherValue otherDeclared found
  by_cases same : other = name
  · subst other
    have sameDescriptor : (name, otherKind) = (name, kind) :=
      cacheKey_eq_of_nodup unique otherDeclared declared rfl
    cases sameDescriptor
    have foundValue : otherValue = value := by
      have foundEq : some value = some otherValue := by
        simpa [List.lookup_cons_self] using found
      exact (Option.some.inj foundEq).symm
    subst otherValue
    exact payload.matchesKind
  · have oldFound : gs.lookup other = some otherValue := by
      rw [lookup_cons_other same] at found
      exact found
    exact before other otherKind otherValue otherDeclared oldFound

theorem CachePayload.ofRelatedMatchesKind
    {am : AddrMap} {kind : AbiKind} {concrete : ConcreteValue}
    {value : Spec.Value .bits32}
    (related : SpecValueRel am concrete value)
    (matchedKind : ValueMatchesKind kind value)
    (notReuseToken : kind ≠ .reuseToken)
    (notErasedKind : kind ≠ .erased) :
    CachePayload am kind concrete value := by
  cases related with
  | tagged payload bound =>
      have objectKind : kind.isObjectLike = true := by
        cases kind <;> simp_all [ValueMatchesKind, AbiKind.isObjectLike]
      exact .object objectKind (.tagged payload bound)
  | heap location address mapped isHeap =>
      have objectKind : kind.isObjectLike = true := by
        cases kind <;> simp_all [ValueMatchesKind, AbiKind.isObjectLike]
      exact .object objectKind (.heap location address mapped isHeap)
  | erased =>
      have objectKind : kind.isObjectLike = true := by
        cases kind <;> simp_all [ValueMatchesKind, AbiKind.isObjectLike]
      exact .object objectKind .erased
  | uint8 scalar =>
      have kindEq : kind = .uint8 := by
        cases kind <;> simp_all [ValueMatchesKind]
      subst kind
      exact .scalar (.uint8 scalar)
  | uint16 scalar =>
      have kindEq : kind = .uint16 := by
        cases kind <;> simp_all [ValueMatchesKind]
      subst kind
      exact .scalar (.uint16 scalar)
  | uint32 scalar =>
      have kindEq : kind = .uint32 := by
        cases kind <;> simp_all [ValueMatchesKind]
      subst kind
      exact .scalar (.uint32 scalar)
  | usize scalar =>
      have kindEq : kind = .usize := by
        cases kind <;> simp_all [ValueMatchesKind]
      subst kind
      exact .scalar (.usize scalar)
  | uint64 scalar =>
      have kindEq : kind = .uint64 := by
        cases kind <;> simp_all [ValueMatchesKind]
      subst kind
      exact .scalar (.uint64 scalar)
  | float32 scalar =>
      have kindEq : kind = .float32 := by
        cases kind <;> simp_all [ValueMatchesKind]
      subst kind
      exact .scalar (.float32 scalar)
  | float scalar =>
      have kindEq : kind = .float := by
        cases kind <;> simp_all [ValueMatchesKind]
      subst kind
      exact .scalar (.float scalar)

private theorem valueType_eq_of_matches
    {am : AddrMap} {kind : AbiKind} {concrete : ConcreteValue}
    {value : Spec.Value .bits32}
    (related : SpecValueRel am concrete value)
    (matched : ValueMatchesKind kind value)
    (notReuseToken : kind ≠ .reuseToken) :
    kind.valueType = concrete.toLaneValue.valueType := by
  cases kind <;> cases related <;>
    simp_all [ValueMatchesKind, AbiKind.valueType, ConcreteValue.toLaneValue,
      LaneValue.valueType]

theorem CacheValues.compatible_of_not_reuseToken
    {ds : List (Name × AbiKind)} {gs : List (Name × Spec.Value .bits32)}
    {cs : List (Name × ConcreteValue)} {am : AddrMap}
    (typed : CacheValues ds gs) (related : CachesRel am gs cs) :
    ∀ name kind concrete, (name, kind) ∈ ds → cs.lookup name = some concrete →
      kind ≠ .reuseToken → kind.valueType = concrete.toLaneValue.valueType := by
  intro name kind concrete declared cacheHit notReuseToken
  cases sourceHit : gs.lookup name with
  | none =>
      rw [lookup_none_cache_rel related sourceHit] at cacheHit
      cases cacheHit
  | some value =>
      obtain ⟨c, hit, valueRelated⟩ := lookup_cache_rel related sourceHit
      rw [cacheHit] at hit
      cases hit
      exact valueType_eq_of_matches valueRelated
        (typed name kind value declared sourceHit) notReuseToken

end FirTalos.HostedSteps
