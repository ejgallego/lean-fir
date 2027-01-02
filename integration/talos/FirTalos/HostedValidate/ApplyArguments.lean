module

public import FirTalos.HostedValidate.Stack
public import Fir.Wasm.LoweredCalls
public import FirTalos.Binary.HelperStays

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Emit

private theorem findLocalKind_append {a b : LocalKinds} {x : FVarId} :
    findLocalKind? (a ++ b) x =
      match findLocalKind? a x with
      | some k => some k
      | none => findLocalKind? b x := by
  induction a with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨id, kind⟩
    simp only [List.cons_append, findLocalKind?]
    split
    · rfl
    · exact ih

private theorem findApplyArgOutOfRange (n i : Nat) (h : n ≤ i) :
    findLocalKind? ((List.range n).map fun j => (applyArgId j, AbiKind.tobject))
      (applyArgId i) = none := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, findLocalKind_append]
    have hlt : n ≤ i := by omega
    have ne : i ≠ n := by omega
    have tail := ih i hlt
    have nameNe : (applyArgId n).name ≠ (applyArgId i).name := by
      intro equal
      have : n = i := by simpa [applyArgId] using equal
      omega
    have ids : ((applyArgId n).name == (applyArgId i).name) = false :=
      beq_eq_false_iff_ne.mpr nameNe
    rw [tail]
    simp [findLocalKind?, ids]

private theorem findApplyArgInRange (n i : Nat) (h : i < n) :
    findLocalKind? ((List.range n).map fun j => (applyArgId j, AbiKind.tobject))
      (applyArgId i) = some .tobject := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, findLocalKind_append]
    by_cases hi : i = n
    · subst i
      have absent := findApplyArgOutOfRange n n (Nat.le_refl n)
      rw [absent]
      simp [findLocalKind?, applyArgId]
    · have hlt : i < n := by omega
      rw [ih i hlt]

private theorem applyArgParamKind
    {program : Fir.LeanIR.ImpureProgram} {targets : Array (LCNF.Decl .impure)}
    {n i : Nat} (bound : i < n) :
    findLocalKind? (applyFunction program targets n).params.toList
      (applyArgId i) = some .tobject := by
  simp only [applyFunction, Array.toList_append, Array.toList_map]
  change findLocalKind?
    ([(applyClosureId, AbiKind.tobject)] ++
      List.map (fun j => (applyArgId j, AbiKind.tobject)) (Array.range n).toList)
    (applyArgId i) = some .tobject
  rw [findLocalKind_append]
  simp only [findLocalKind?]
  have closureNe : (applyClosureId.name == (applyArgId i).name) = false := by
    simp [applyClosureId, applyArgId]
  rw [closureNe]
  have rangeEq := findApplyArgInRange n i bound
  simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_range, rangeEq]

theorem applyArgLocalKind
    {program : Fir.LeanIR.ImpureProgram} {targets : Array (LCNF.Decl .impure)}
    {n i : Nat} (bound : i < n) :
    findLocalKind? ((applyFunction program targets n).params.toList ++
      (applyFunction program targets n).locals.toList) (applyArgId i) = some .tobject := by
  rw [findLocalKind_append, applyArgParamKind (program := program) (targets := targets) bound]

private theorem findApplyArgNotResult (n : Nat) :
    findLocalKind? ((List.range n).map fun j => (applyArgId j, AbiKind.tobject))
      applyResultId = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, findLocalKind_append, ih]
    simp [findLocalKind?, applyArgId, applyResultId]

private theorem applyResultNotParam
    {program : Fir.LeanIR.ImpureProgram} {targets : Array (LCNF.Decl .impure)}
    {n : Nat} :
    findLocalKind? (applyFunction program targets n).params.toList applyResultId = none := by
  simp only [applyFunction, Array.toList_append, Array.toList_map, Array.toList_range]
  change findLocalKind?
    ([(applyClosureId, AbiKind.tobject)] ++
      List.map (fun j => (applyArgId j, AbiKind.tobject)) (List.range n))
    applyResultId = none
  rw [findLocalKind_append]
  simp only [findLocalKind?]
  have closureNe : (applyClosureId.name == applyResultId.name) = false := by decide_names
  rw [closureNe]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact findApplyArgNotResult n

theorem applyResultLocalKind
    {program : Fir.LeanIR.ImpureProgram} {targets : Array (LCNF.Decl .impure)}
    {n : Nat} :
    findLocalKind? ((applyFunction program targets n).params.toList ++
      (applyFunction program targets n).locals.toList) applyResultId = some .tobject := by
  rw [findLocalKind_append, applyResultNotParam (program := program) (targets := targets)]
  simp [applyFunction, findLocalKind?, applyResultId, applyErasedId]

private theorem strictFlow_applyArgument
    {program : Fir.LeanIR.ImpureProgram} {targets : Array (LCNF.Decl .impure)}
    {n : Nat} {raw : Fir.Wasm.Module} {ls : LabelContext} {pre : List Wasm.ValueType}
    {expected kind : AbiKind} {i : Nat} {inst : Instruction}
    (hArg : applyArgument expected i = some (inst, kind)) (hBound : i < n) :
    StrictFlow raw (applyFunction program targets n) ls pre [inst]
      (pre ++ [abiKind kind]) := by
  by_cases erased : expected == .erased
  · have expectedEq : expected = .erased := beq_iff_eq.mp erased
    subst expected
    simp [applyArgument] at hArg
    rcases hArg with ⟨rfl, rfl⟩
    have hSig : physSig? raw (applyFunction program targets n) (.i32Const .erased 0) =
        some ([], [abiKind .erased]) := by rfl
    simpa only [List.append_nil] using
      (StrictFlow.singleton_flat (ls := ls) (pre := pre) (ins := [])
        (outs := [abiKind .erased]) (inst := .i32Const .erased 0) hSig)
  · by_cases object : expected.isObjectLike
    · simp [applyArgument, erased, object] at hArg
      rcases hArg with ⟨rfl, rfl⟩
      have localKind := applyArgLocalKind (program := program) (targets := targets) hBound
      have hSig : physSig? raw (applyFunction program targets n)
          (.localGet (applyArgId i)) = some ([], [abiKind .tobject]) := by
        simp [physSig?, localKind]
      simpa only [List.append_nil] using
        (StrictFlow.singleton_flat (ls := ls) (pre := pre) (ins := [])
          (outs := [abiKind .tobject]) (inst := .localGet (applyArgId i)) hSig)
    · simp [applyArgument, erased, object] at hArg

private theorem strictFlow_applyArgumentList
    {program : Fir.LeanIR.ImpureProgram} {targets : Array (LCNF.Decl .impure)}
    {n : Nat} {raw : Fir.Wasm.Module} {ls : LabelContext}
    {pre : List Wasm.ValueType}
    {args : List (AbiKind × Nat)} {generated : List (Instruction × AbiKind)}
    (mapped : args.mapM (fun p => applyArgument p.1 p.2) = some generated)
    (bound : ∀ p ∈ args, p.2 < n) :
    StrictFlow raw (applyFunction program targets n) ls pre (generated.map Prod.fst)
      (pre ++ (generated.map Prod.snd).map abiKind) := by
  induction args generalizing generated pre with
  | nil =>
      cases generated with
      | nil => simpa using (StrictFlow.nil (m := raw)
          (fn := applyFunction program targets n) (ls := ls) (stk := pre))
      | cons x xs => simp at mapped
  | cons pair rest ih =>
      cases hHead : applyArgument pair.1 pair.2 with
      | none => simp [List.mapM_cons, hHead] at mapped
      | some head =>
        cases hTail : rest.mapM (fun p => applyArgument p.1 p.2) with
        | none => simp [List.mapM_cons, hHead, hTail] at mapped
        | some tail =>
          simp [List.mapM_cons, hHead, hTail] at mapped
          cases mapped
          have headFlow := strictFlow_applyArgument (program := program) (targets := targets)
            (n := n) (raw := raw) (ls := ls) (pre := pre) (expected := pair.1)
            (i := pair.2) (inst := head.1) (kind := head.2)
            hHead (bound pair (by simp))
          have tailBound : ∀ p ∈ rest, p.2 < n := by
            intro p member
            exact bound p (by simp [member])
          have tailFlow := ih hTail tailBound (pre := pre ++ [abiKind head.2])
          simpa [List.map_cons, List.append_assoc] using headFlow.append tailFlow

theorem strictFlow_applyArguments
    {program : Fir.LeanIR.ImpureProgram} {targets : Array (LCNF.Decl .impure)}
    {n : Nat} {expected : Array AbiKind} {code : List Instruction}
    {kinds : Array AbiKind} {raw : Fir.Wasm.Module}
    (hArgs : applyArguments expected = some (code, kinds))
    (hBound : expected.size ≤ n) :
    ∀ (ls : LabelContext) (pre : List Wasm.ValueType),
      StrictFlow raw (applyFunction program targets n) ls pre code
        (pre ++ kinds.toList.map abiKind) := by
  intro ls pre
  cases mapRun : expected.toList.zipIdx.mapM (fun p => applyArgument p.1 p.2) with
  | none => simp [applyArguments, mapRun] at hArgs
  | some generated =>
    simp [applyArguments, mapRun] at hArgs
    rcases hArgs with ⟨rfl, rfl⟩
    have bounded : ∀ p ∈ expected.toList.zipIdx, p.2 < n := by
      intro p member
      have lt := (List.mem_zipIdx member).2.1
      have ltSize : p.2 < expected.size := by simpa using lt
      exact Nat.lt_of_lt_of_le ltSize hBound
    have flow := strictFlow_applyArgumentList (program := program) (targets := targets)
      (n := n) (raw := raw) (ls := ls) (pre := pre) mapRun bounded
    simpa [List.map_map] using flow

end FirTalos.HostedValidate
