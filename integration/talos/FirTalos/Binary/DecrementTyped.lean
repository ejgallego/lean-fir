module

public import FirTalos.Binary.DecrementRounds
import all Fir.Wasm.Validate

/-!
# Types of the calls that the analysis reads

`call_typed`: at a call that the validator reaches, the arguments and the result
have the types that the rule declares. For dead code this can be false.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentCallSite
open Lean (FVarId)

def usizeVar (f : Function) (x : FVarId) : Bool := findLocalKind? (slots f) x == some .usize

def usizeParam (w : Rewrite) (j : Nat) : Bool := w.signature.params[j]? == some .usize

def usizeResult (w : Rewrite) : Bool := w.signature.results[0]? == some .usize

/-- The local is an `i32` of Wasm. -/
def IsWord (f : Function) (x : FVarId) : Prop := ∀ k, findLocalKind? (slots f) x = some k → abiKind k = .i32

/-- What `validateRewrites` and the registry say about the signature of a rule. -/
structure Words (m : Module) (w : Rewrite) (r : ConditionalResultRefinement) : Prop where
  signed : m.callSignature? w.target = some w.signature
  size : w.signature.params.size = r.argumentKinds.size
  params : ∀ k ∈ w.signature.params, k.valueType = .i32
  result : ∃ k, w.signature.results = #[k] ∧ k.valueType = .i32

theorem kind_mem {l : LocalKinds} {x : FVarId} {k : AbiKind} (h : findLocalKind? l x = some k) : (x, k) ∈ l := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    simp only [findLocalKind?] at h
    split at h
    · next e =>
      have e : y.1 = x := fvar_eq e
      have k' : y.2 = k := Option.some.inj h
      rw [← e, ← k']; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem usize_iff {f : Function} {x : FVarId} {k : AbiKind} (kind : findLocalKind? (slots f) x = some k)
    {o : Option AbiKind} {q : AbiKind} (at_ : o = some q) (same : k = .usize ↔ q = .usize) :
    usizeVar f x = (o == some .usize) := by
  unfold usizeVar
  rw [kind, at_]
  revert same
  cases k <;> cases q <;> intro same <;> first | rfl | simp at same

/-- The validator checked the types around a call that it reached with a stack. -/
theorem call_typed {m : Module} {f : Function} {ctx : CheckContext} {out : List FVarId} {done : Bool} {p : List Instruction}
    {s : Nat} {w : Rewrite} {r : ConditionalResultRefinement} {as : List FVarId} {x : FVarId} (sees : Sees m f ctx)
    (live : At ctx out done p s) (words : Words m w r) (call : p[s + r.argumentKinds.size]? = some (.call w.target))
    (set : p[s + r.argumentKinds.size + 1]? = some (.localSet x)) (len : as.length = r.argumentKinds.size)
    (gets : ∀ (j : Nat) a, as[j]? = some a → p[s + j]? = some (.localGet a)) :
    (∀ k, findLocalKind? (slots f) x = some k → IsWord f x ∧ usizeVar f x = usizeResult w) ∧
      ∀ (j : Nat) a k, as[j]? = some a → findLocalKind? (slots f) a = some k → IsWord f a ∧ usizeVar f a = usizeParam w j := by
  obtain ⟨stack, flow, ok, _⟩ := live
  rw [drop_gets as gets, len, drop_get call, drop_get set] at ok
  obtain ⟨ks, flow', size, kinds, ok⟩ := pushes as ok
  obtain ⟨y, _, one, ok, _⟩ := check_cons ok
  obtain ⟨z, _, two, _⟩ := check_cons ok
  obtain ⟨res, results, resWord⟩ := words.result
  simp only [checkInstruction, sees.call, words.signed, bind, Except.bind, pure, Except.pure, Option.mapM_some, Functor.map,
    Except.map] at one
  cases popped : popKinds ctx.function.name (stack ++ ks) w.signature.params.toList with
  | error e => simp only [popped] at one; cases one
  | ok rest =>
    simp only [popped] at one
    cases one
    obtain ⟨rfl, args⟩ := pop_ok (by rw [size, len, Array.length_toList, words.size]) popped
    constructor
    · intro k kind
      simp only [checkInstruction, sees.local_ kind, bind, Except.bind, pure, Except.pure, Option.mapM_some, Functor.map,
        Except.map, results] at two
      cases popped' : popKinds ctx.function.name (rest ++ [res]) [k] with
      | error e => simp only [popped'] at two; cases two
      | ok rest' =>
        obtain ⟨_, fits⟩ := pop_ok (by rfl) popped'
        obtain ⟨_, e, fits⟩ := fits 0 res rfl
        cases e
        obtain ⟨type, same⟩ := compatible fits
        refine ⟨fun k' e => ?_, usize_iff kind (q := res) (by rw [results]; rfl) same.symm⟩
        rw [kind] at e
        cases e
        unfold abiKind
        rw [← type, resWord]
        rfl
    · intro j a k at_ kind
      obtain ⟨k', at', kind'⟩ := kinds j a at_
      rw [sees.local_ kind] at kind'
      cases kind'
      obtain ⟨q, param, fits⟩ := args j k at'
      obtain ⟨type, same⟩ := compatible fits
      rw [Array.getElem?_toList] at param
      refine ⟨fun k' e => ?_, usize_iff kind param same⟩
      rw [kind] at e
      cases e
      unfold abiKind
      rw [type, words.params q (Array.mem_of_getElem? param)]
      rfl

/-- The validator resolves names as the module does. -/
theorem sees_valid {m : Module} {f : Function} (valid : validateFunction m f = .ok ()) :
    Sees m f (validationContext m.checkIndex m f) where
  local_ := by
    intro x k kind
    have mem := kind_mem kind
    exact validationContext_localKind_of_nodup m.checkIndex m f [] (localNamesNodup_of_validateFunction m f valid) (x, k)
      (by rw [Array.toList_append]; exact mem)
  call := fun t => TailCallRefinement.checkIndex_callSignature?_eq m t

end FirTalos.DecrementPass
