module

public import FirTalos.HostedValidate.Stack
public import Fir.Wasm.LoweredCalls

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedValidate

open Fir.LeanIR Fir.Wasm
open Fir.Wasm.Instruction (declarationCallsCode)
open FirTalos.HostedSteps

variable {prog : ImpureProgram} {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {n k : Nat} {a b : List Fir.Wasm.Instruction}

/-- Every positive apply arity called by this code has its generated row. -/
def ApplyRows (prog : ImpureProgram) (raw : Fir.Wasm.Module)
    (code : List Fir.Wasm.Instruction) : Prop :=
  ∀ n, 0 < n → applyName n ∈ declarationCallsCode code →
    applyFunction prog prog.decls n ∈ raw.functions.toList

theorem ApplyRows.left (h : ApplyRows prog raw (a ++ b)) : ApplyRows prog raw a := by
  intro n pos mem
  apply h n pos
  rw [declarationCallsCode_append]
  exact List.mem_append_left _ mem

theorem ApplyRows.right (h : ApplyRows prog raw (a ++ b)) : ApplyRows prog raw b := by
  intro n pos mem
  apply h n pos
  rw [declarationCallsCode_append]
  exact List.mem_append_right _ mem

theorem ApplyRows.tail {i : Fir.Wasm.Instruction}
    (h : ApplyRows prog raw (i :: a)) : ApplyRows prog raw a :=
  fun n pos mem => h n pos (by rw [declarationCallsCode]; exact List.mem_append_right _ mem)

theorem ApplyRows.block {lbl}
    (h : ApplyRows prog raw (.block lbl a :: b)) : ApplyRows prog raw a :=
  fun n pos mem => h n pos (by
    rw [declarationCallsCode, Fir.Wasm.Instruction.declarationCalls]
    exact List.mem_append_left _ mem)

theorem ApplyRows.loop {lbl}
    (h : ApplyRows prog raw (.loop lbl a :: b)) : ApplyRows prog raw a :=
  fun n pos mem => h n pos (by
    rw [declarationCallsCode, Fir.Wasm.Instruction.declarationCalls]
    exact List.mem_append_left _ mem)

theorem ApplyRows.thenBody {rest}
    (h : ApplyRows prog raw (.ifElse a b :: rest)) : ApplyRows prog raw a :=
  fun n pos mem => h n pos (by
    rw [declarationCallsCode, Fir.Wasm.Instruction.declarationCalls]
    exact List.mem_append_left _ (List.mem_append_left _ mem))

theorem ApplyRows.elseBody {rest}
    (h : ApplyRows prog raw (.ifElse a b :: rest)) : ApplyRows prog raw b :=
  fun n pos mem => h n pos (by
    rw [declarationCallsCode, Fir.Wasm.Instruction.declarationCalls]
    exact List.mem_append_left _ (List.mem_append_right _ mem))

theorem ApplyRows.final {cands}
    (h : ApplyRows prog raw (compileClosureCandidateChainFrom a cands)) :
    ApplyRows prog raw a := by
  induction cands with
  | nil => exact h
  | cons c cs ih =>
    simp only [compileClosureCandidateChainFrom, List.foldr_cons] at h
    exact ih h.right.elseBody

theorem generated_of_called (low : Fir.Wasm.lower prog = .ok raw)
    (mem : fn ∈ raw.functions.toList) (source : ∃ d ∈ prog.decls, d.name = fn.name) :
    ApplyRows prog raw fn.body := by
  obtain ⟨declared, _, _, _, fresh, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
  replace fresh := applyFunctions_fresh (targets := prog.decls) (functions := declared) fresh
  have orig : fn ∈ declared := by
    change fn ∈ (declared ++ applyFunctions prog prog.decls declared).toList at mem
    rcases Array.mem_append.mp (Array.mem_toList_iff.mp mem) with orig | gen
    · exact orig
    obtain ⟨d, hd, eq⟩ := source
    exact absurd (beq_iff_eq.mpr eq) (Array.find?_eq_none.mp (fresh _ gen) d hd)
  intro n pos called
  exact Array.mem_toList_iff.mpr (Array.mem_append_right _ (applyFunction_of_called orig pos called))

theorem generated_of_le (low : Fir.Wasm.lower prog = .ok raw)
    (mem : applyFunction prog prog.decls n ∈ raw.functions.toList)
    (fresh : ∀ d ∈ prog.decls, d.name ≠ (applyFunction prog prog.decls n).name)
    (pos : 0 < k) (le : k ≤ n) : applyFunction prog prog.decls k ∈ raw.functions.toList := by
  obtain ⟨declared, rows, eq⟩ := Fir.Compiler.Coverage.lower_success_function_rows low
  rw [eq] at mem ⊢
  rcases Array.mem_append.mp (Array.mem_toList_iff.mp mem) with orig | gen
  · obtain ⟨d, hd, row⟩ := Fir.Compiler.Coverage.filterMapM_source_of_mem rows orig
    exact absurd (Fir.Compiler.Coverage.lowerDecl_success_name row).1.symm (fresh d hd)
  obtain ⟨i, hi, same⟩ := Array.mem_map.mp gen
  have name := congrArg (fun f : Fir.Wasm.Function => applyArity? f.name) same
  change some (i + 1) = some n at name
  have := Option.some.inj name
  apply Array.mem_toList_iff.mpr
  apply Array.mem_append_right
  refine Array.mem_map.mpr ⟨k - 1, Array.mem_range.mpr ?_, ?_⟩
  · have bound := Array.mem_range.mp hi
    omega
  · rw [Nat.sub_add_cancel pos]

theorem apply_call_phys (_low : Fir.Wasm.lower prog = .ok raw)
    (valid : Fir.Wasm.validateModule raw = .ok ())
    (mem : applyFunction prog prog.decls n ∈ raw.functions.toList) :
    physSig? raw fn (.call (.declaration (applyName n))) =
      some (List.replicate (n + 1) Wasm.ValueType.i32, [.i32]) := by
  have sig := Fir.Wasm.checkIndex_self_of_validateModule raw _ valid mem
  rw [FirTalos.ValidateLaws.checkIndex_callSignature_eq] at sig
  change raw.callSignature? (.declaration (applyName n)) = _ at sig
  simp [physSig?, sig, applyFunction, Fir.Wasm.Function.signature, List.replicate_succ,
    List.map_const', Function.comp_def, abiKind, AbiKind.valueType, valueType]

end FirTalos.HostedValidate
