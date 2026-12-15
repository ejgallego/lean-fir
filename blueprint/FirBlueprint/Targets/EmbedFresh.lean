import FirBlueprint.Targets.EmbedBase
import FirBlueprint.Targets.InputCanonical

/-! On `FreshEncodable` arguments, the concrete heap-aware row embedder leaves
the heap untouched and agrees exactly with the fresh witness-free input encoder
`encodeInput? {}`, `encodeStack? (encodeInput? {})`, and `freshInputs?`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

open private encodeStackGo? from FirBlueprint.Targets.InputStack

/-- Embedding a `FreshEncodable` value never modifies the heap and agrees
exactly with `encodeInput? {}`. -/
theorem embedLane?_fresh
    (heap : MemoryState) (k : AbiKind) (v : Value)
    (fresh : FreshEncodable v) :
    embedLane? heap k v = (encodeInput? {} k v).map fun x => (heap, x) := by
  cases v with
  | object ref =>
      cases ref with
      | heap _ => exact fresh.elim
      | tagged n =>
          cases k with
          | tagged | tobject =>
              simp only [embedLane?, encodeInput?,
                encodeTagged_immediate heap n fresh,
                encodeRef?_tagged_immediate {} n fresh]
              rfl
          | _ =>
              simp only [embedLane?, encodeInput?, basicLane?, Option.map_none]
  | reuseToken loc? =>
      cases loc? with
      | some _ => exact fresh.elim
      | none =>
          cases k <;> simp only [embedLane?, encodeInput?, Option.map_map, Function.comp_def]
  | erased =>
      cases k <;> simp only [embedLane?, encodeInput?, Option.map_map, Function.comp_def]
  | usize _ =>
      cases k <;> simp only [embedLane?, encodeInput?, Option.map_map, Function.comp_def]
  | scalar _ =>
      cases k <;> simp only [embedLane?, encodeInput?, Option.map_map, Function.comp_def]

private theorem embedRow?_nil_fresh
    (heap : MemoryState) (ks : List AbiKind) (vs : List Value)
    (fresh : ∀ v ∈ vs, FreshEncodable v) :
    embedRow? heap ks vs [] =
      (encodeStack? (encodeInput? {}) ks vs).map fun xs => (heap, xs) := by
  have go (kinds : List AbiKind) (values : List Value) (tail : List Wasm.Value)
      (valid : ∀ v ∈ values, FreshEncodable v) :
      embedRow? heap kinds values tail =
        (encodeStackGo? (encodeInput? {}) kinds values tail).map fun xs => (heap, xs) := by
    induction kinds generalizing values tail with
    | nil => cases values <;> rfl
    | cons k ks ih =>
      cases values with
      | nil => rfl
      | cons v vs =>
        simp only [embedRow?, embedLane?_fresh heap k v (valid v List.mem_cons_self)]
        change _ = (match encodeInput? {} k v with
          | some x => encodeStackGo? (encodeInput? {}) ks vs (x :: tail)
          | none => none).map _
        cases encodeInput? {} k v with
        | none => rfl
        | some x => exact ih vs (x :: tail) (fun u hu => valid u (List.mem_cons_of_mem _ hu))
  exact go ks vs [] fresh

/-- Embedding any row (matching or mismatching lengths) of `FreshEncodable`
arguments leaves the heap unchanged and appends the caller suffix `tail` to
the fresh operand stack computed by `encodeStack? (encodeInput? {})`. -/
theorem embedRow?_fresh
    (heap : MemoryState) (ks : List AbiKind) (vs : List Value)
    (tail : List Wasm.Value)
    (fresh : ∀ v ∈ vs, FreshEncodable v) :
    embedRow? heap ks vs tail =
      (encodeStack? (encodeInput? {}) ks vs).map fun xs => (heap, xs ++ tail) := by
  rw [embedRow?_suffix, embedRow?_nil_fresh heap ks vs fresh]
  cases encodeStack? (encodeInput? {}) ks vs <;> rfl

/-- When every argument is `FreshEncodable`, `embedInputs?` leaves the initial
heap unchanged and agrees directly with `freshInputs?`. -/
theorem embedInputs?_fresh
    (program : Fir.LeanIR.ImpureProgram) (decl : LCNF.Decl .impure)
    (args : Array Value) (initial : MemoryState)
    (fresh : ∀ v ∈ args.toList, FreshEncodable v) :
    embedInputs? program decl args initial =
      (freshInputs? program decl args).map fun xs => (initial, xs) := by
  unfold embedInputs? freshInputs?
  cases declarationParameterKinds? program decl with
  | none => rfl
  | some ks =>
      exact embedRow?_nil_fresh initial ks.toList args.toList fresh

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
