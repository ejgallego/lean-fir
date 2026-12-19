import FirBlueprint.Targets.PapNamedTransfer
import FirBlueprint.Targets.PapVoidOperands
import FirBlueprint.Targets.PapFuelArguments

/-!
# Forwarding the new closure through a named call

Use the evaluated arguments after the bind. A void position cannot carry
the new heap location. Every other read has either an old local or the
binder's slot, so the pre-write row can be replayed after the write.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace PapTargets
open NamedEntry

/-- Both UInt64 and USize use a Wasm i64. This test concerns the bit pattern.
It does not permit boxing a USize as a UInt64 in the source semantics. -/
def I64Argument (v : Option Value) (n : UInt64) : Prop :=
  v = some (.scalar (.uint64 n)) ∨ v = some (.usize n)

private theorem i64_of_related {w : RefinementWitness} {k : AbiKind}
    {v : Value} {word : Wasm.Value} {n : UInt64}
    (related : PhysicalValueRel w k word v) :
    v = .scalar (.uint64 n) ∨ v = .usize n ↔ word = .i64 n := by
  cases related with
  | word64 rel => cases rel <;> simp
  | word32 rel => cases rel <;> simp
  | float32Bits rel => cases rel; simp
  | float64Bits rel => cases rel; simp

private theorem rowReady {env : Env} {f : FVarId} {v : Value}
    {ls : Wasm.Locals} {slot : Nat} {w : RefinementWitness} {sf : Fir.Wasm.Function}
    {xs : List (LCNF.Arg .impure)} {vs : List Value} {code : Wasm.Program}
    (state : FirTalos.Concrete.EnvLocalsRelated w (functionBindings sf) env ls)
    (binder : findFVar? (functionBindings sf) f = some slot)
    (room : slot < ls.params.length + ls.locals.length)
    (row : List.Forall₂ (TargetArgInstruction sf) xs code)
    (read : List.Forall₂ (fun a v' => evalArg (bind env f v) a = .ok v') xs vs) :
    (∃ values, ConstructorArgsReady ls code values) ∧
    ∀ l, v = .object (.heap l) → ∀ (i : Nat) (n : UInt64), I64Argument vs[i]? n ↔
      ∃ j, code[i]? = some (.localGet j) ∧ j ≠ slot ∧ ls.get j = some (.i64 n) := by
  induction row generalizing vs with
  | nil =>
    cases read
    exact ⟨⟨_, .nil⟩, by simp [I64Argument]⟩
  | cons head _ ih =>
    obtain ⟨y, _, eq, tail, rfl⟩ := List.forall₂_cons_left_iff.mp read
    obtain ⟨⟨_, ready⟩, later⟩ := ih tail
    cases head with
    | erased =>
      cases eq
      refine ⟨⟨_, .erased ready⟩, ?_⟩
      intro l ptr i n
      cases i with
      | zero => simp [I64Argument]
      | succ i => exact later l ptr i n
    | @fvar id i found =>
      have hit : lookup (bind env f v) id = some y := by
        cases h : lookup (bind env f v) id <;> simp [evalArg, h] at eq
        exact congrArg some eq
      by_cases same : f.name = id.name
      · have sameId : f = id := congrArg FVarId.mk same
        subst id
        cases Option.some.inj (binder.symm.trans found)
        have avail : ∃ x, ls.get slot = some x := by
          unfold Wasm.Locals.get
          split
          · exact ⟨_, List.getElem?_eq_getElem (by assumption)⟩
          · exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨_, prior⟩ := avail
        refine ⟨⟨_, .localGet prior ready⟩, ?_⟩
        intro l ptr k n
        cases k with
        | zero =>
          rw [lookup_bind_self, Option.some.injEq] at hit
          simp [I64Argument, ← hit, ptr]
        | succ k => exact later l ptr k n
      · have old : lookup env id = some y := by
          simpa [Fir.LeanIR.Impure.bind, Fir.LeanIR.Impure.lookup, same] using hit
        obtain ⟨_, _, word, index, _, prior, related⟩ := state old
        cases Option.some.inj (index.symm.trans found)
        refine ⟨⟨_, .localGet prior ready⟩, ?_⟩
        intro l ptr k n
        cases k with
        | zero =>
          have ne := findFVar?_ne_of_name_ne _ (Ne.symm same) index binder
          simpa [-Wasm.Locals.get, I64Argument, ne, prior] using i64_of_related (n := n) related
        | succ k => exact later l ptr k n

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
  {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}

/-- Identify the instruction at the tracked argument and justify the
whole row against the caller's locals before setting the new slot.
An i64 argument reads its bits from a different slot, and conversely. -/
theorem NamedHop.forwarded (h : NamedHop a)
    {ctx : Fir.Wasm.Context} {kinds : Array AbiKind} {code : List Fir.Wasm.Instruction}
    {sf : Fir.Wasm.Function} {sm : Fir.Wasm.Module} {labels : LabelContext}
    {named : Wasm.Program} {ls : Wasm.Locals} {slot : Nat} {w : RefinementWitness}
    (state : FirTalos.Concrete.EnvLocalsRelated w (functionBindings sf) s.env ls)
    (binder : findFVar? (functionBindings sf) a.decl.fvarId = some slot)
    (room : slot < ls.params.length + ls.locals.length)
    (compiled : compileDeclarationArguments ctx h.receiver h.args = .ok (code, kinds))
    (adapt : instructions sm sf labels code = .ok named) :
    named[h.index]? = some (.localGet slot) ∧
    (∃ old, ConstructorArgsReady ls named old) ∧
    ∀ (i : Nat) (n : UInt64), I64Argument h.values[i]? n ↔
      ∃ j, named[i]? = some (.localGet j) ∧ j ≠ slot ∧ ls.get j = some (.i64 n) := by
  let normalized := normalizePapArgs h.receiver.params.toList h.args.toList
  have len : h.receiver.params.toList.length = h.args.toList.length := by
    rw [Array.length_toList, Array.length_toList, ← bindParams_size_eq h.bound,
      evalArgs_size_of_ok h.read]
  have values : ∀ pair ∈ h.receiver.params.toList.zip h.args.toList,
      checkedAbiKind? pair.1.type = .ok none → evalArg h.before.env pair.2 = .ok .erased := by
    have count := bindParams_size_eq h.bound
    have size := declarationParameterKinds?_size_of_some h.params
    have typed : SemanticValuesAtAbi (h.kinds.extract 0 h.values.size).toList h.values.toList := by
      rw [count, ← size, Array.extract_size]
      exact h.valuesTyped
    have eq := voidOperands_typed h.params typed h.read
    rw [← evalArgs_size_of_ok h.read, count, Array.extract_size] at eq
    exact eq
  have pos : normalized[h.index]? = some (.fvar a.decl.fvarId) := by
    let pair : LCNF.Param .impure × LCNF.Arg .impure := (h.receiver.params[h.index]'h.valid,
        LCNF.Arg.fvar a.decl.fvarId)
    have entry : (h.receiver.params.toList.zip h.args.toList)[h.index]? = some pair := by
      rw [List.zip_eq_zipWith, List.getElem?_zipWith, Array.getElem?_toList,
        Array.getElem?_toList, Array.getElem?_eq_getElem h.valid, h.position]
    have keep : checkedAbiKind? pair.1.type ≠ .ok none := by
      intro void
      have eq := values pair (List.mem_of_getElem? entry) void
      rw [h.pass.envEq] at eq
      change evalArg a.bound.env (.fvar a.decl.fvarId) = .ok .erased at eq
      have hit : lookup a.bound.env a.decl.fvarId = some (.object (.heap s.runtime.nextLocation)) :=
        lookup_bind_self _ _ _
      simp [evalArg, hit] at eq
    unfold normalized normalizePapArgs
    rw [List.getElem?_map, entry]
    change some (match checkedAbiKind? pair.1.type with
      | .ok none => LCNF.Arg.erased | _ => pair.2) = _
    split <;> first | contradiction | rfl
  have raw := ConstructorArgsCompiled.ofCompileArgs (declarationArguments_normalized compiled)
  have row := constructorArgs_target_forall₂ raw adapt
  have atIndex := (constructorArgs_target_per_position raw adapt).2.2.2 h.index
  obtain ⟨_, idx, read⟩ := atIndex.2 _ (by simpa only [List.toList_toArray] using pos)
  cases Option.some.inj (binder.symm.trans idx)
  have eval : evalArgs h.before.env normalized.toArray = .ok h.values := by
    rw [papVoid_eval_normalize _ _ _ len values, Array.toArray_toList, h.read]
  rw [h.pass.envEq] at eval
  obtain ⟨prior, lane⟩ := rowReady state binder room row (evaluatedArguments eval)
  refine ⟨read, prior, ?_⟩
  intro i n
  rw [← Array.getElem?_toList]
  exact lane s.runtime.nextLocation rfl i n
end PapTargets
end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
