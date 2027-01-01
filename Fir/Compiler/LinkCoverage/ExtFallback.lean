import Lean.Elab.Command
import Init.Data.String.Lemmas.Search
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Fir.Compiler.LinkCoverage.ExtProviders

/-!
# Reporting panic import

The report installer resolves every panic import (whether named `panicCore`
or carrying `lean_panic_fn_borrowed`) before either batch. Each reporting body
retains the borrowed default and releases the owned message, while any
ill-typed non-`panicCore` alias becomes a trapping stub. Thus `.inc 1 true`
and `.dec 1 false none` are the only two extra runtime operations the later
planner can see.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal Provider

namespace PanicCoverage
open ResidentPanicReport

section LocalPriv
open Lean Elab Command in
local elab "open_priv_panic " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let hidden := mkPrivateNameCore mod.getId decl.getId
  let full := if env.contains hidden then hidden else decl.getId
  unless env.contains full do
    throwError "declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

open_priv_panic Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.buildPanicFunction as rprBuildPanicFunction
open_priv_panic Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.panicStubFor as rprPanicStubFor
end LocalPriv

abbrev writers := #[appendFunction floorReportDescriptor, resetFunction floorReportDescriptor]

def panicImports (m : Fir.Wasm.Module) : Array Fir.Wasm.Import :=
  m.imports.filter isPanicImport

def panicFunctionOf (imp : Fir.Wasm.Import) : Function :=
  let name := imp.declaration?.getD panicFunction.name
  if name == panicFunction.name then panicFunction
  else match panicSignature? imp.signature with
    | some (dk, mk) => panicFunctionFor name dk mk
    | none => rprPanicStubFor name imp.signature

def panicAdded (m : Fir.Wasm.Module) : Array Function :=
  (panicImports m).map panicFunctionOf

def additions (m : Fir.Wasm.Module) : Array Function :=
  panicAdded m ++ writers

def operations (m : Fir.Wasm.Module) : Array RuntimeOp :=
  collectRuntimeOpsFrom m.runtimeOperations (panicAdded m)

def remainingExternals (m : Fir.Wasm.Module) : Array Fir.Wasm.Import :=
  (externals m).filter (!isPanicImport ·)

def output (m : Fir.Wasm.Module) : Fir.Wasm.Module := {
  m with
  functions := m.functions ++ additions m
  imports := if (panicImports m).isEmpty then m.imports
    else (operations m).mapIdx runtimeImport ++ remainingExternals m
  runtimeOperations := if (panicImports m).isEmpty then m.runtimeOperations else operations m
  exports := m.exports.push resetName
  memory := some ResidentRuntime.residentMemory }

theorem isPanicImport_external {imp : Fir.Wasm.Import} (h : isPanicImport imp = true) :
    imp.operation?.isNone = true ∧ ∃ name, imp.declaration? = some name := by
  unfold isPanicImport at h
  rcases Bool.or_eq_true _ _ |>.mp h with hEq | hExt
  · have hD : imp.declaration? = some `panicCore := beq_iff_eq.mp hEq
    cases hK : imp.key with
    | runtime _ => simp [Import.declaration?, hK] at hD
    | external d => exact ⟨by simp [Import.operation?, hK], `panicCore, hD⟩
  · have hSome := (Bool.and_eq_true _ _ |>.mp hExt).1
    cases hD : imp.declaration? with
    | none => simp [hD] at hSome
    | some d =>
      cases hK : imp.key with
      | runtime _ => simp [Import.declaration?, hK] at hD
      | external _ => exact ⟨by simp [Import.operation?, hK], d, rfl⟩

theorem panicImports_mem_externals {m : Fir.Wasm.Module} {imp : Fir.Wasm.Import}
    (h : imp ∈ (panicImports m).toList) :
    imp ∈ (externals m).toList ∧ isPanicImport imp = true := by
  rw [panicImports, Array.toList_filter, List.mem_filter] at h
  obtain ⟨hMem, hPan⟩ := h
  refine ⟨?_, hPan⟩
  rw [externals, Array.toList_filter, List.mem_filter]
  exact ⟨hMem, (isPanicImport_external hPan).1⟩

theorem panicFunctionOf_body (imp : Fir.Wasm.Import) :
    (panicFunctionOf imp).body = panicFunction.body ∨
      (panicFunctionOf imp).body = [.unreachable] := by
  unfold panicFunctionOf
  dsimp only
  split
  · exact .inl rfl
  · cases panicSignature? imp.signature with
    | some p => exact .inl rfl
    | none => exact .inr rfl

theorem panicFunctionOf_locals (imp : Fir.Wasm.Import) :
    (panicFunctionOf imp).locals = #[] := by
  unfold panicFunctionOf
  dsimp only
  split
  · rfl
  · cases panicSignature? imp.signature with
    | some p => rfl
    | none => rfl

private theorem panicArg_noPrefix (i : Nat) :
    (Name.mkSimple s!"panicArg{i}").toString.startsWith "_fir_" = false ∧
    (Name.mkSimple s!"panicArg{i}").toString.startsWith "inline" = false := by
  have hS : s!"panicArg{i}" = "panicArg" ++ Nat.repr i := by
    simp [toString]
  have hNe : ("panicArg" ++ Nat.repr i) ≠ "" := by
    intro h
    have hL := congrArg String.toList h
    simp [String.toList_append] at hL
  have hFront : Lean.isIdFirst ("panicArg" ++ Nat.repr i).front = true := by
    have hEq : ("panicArg" ++ Nat.repr i).front = 'p' := by
      rw [String.front_eq, String.front?_eq, String.toList_append]
      rfl
    rw [hEq]; decide +kernel
  have hRest : ("panicArg" ++ Nat.repr i).toList.all Lean.isIdRest = true := by
    rw [String.toList_append, List.all_append, Bool.and_eq_true]
    refine ⟨by decide +kernel, List.all_eq_true.mpr fun c hc => ?_⟩
    have hDig : '0' ≤ c ∧ c ≤ '9' := by
      have hEq : (Nat.repr i).toList = Nat.toDigits 10 i := by
        unfold Nat.repr; exact String.toList_ofList
      rw [hEq] at hc
      exact nat_toDigitsCore_digits (i + 1) i [] (fun _ h => by cases h) c hc
    have hN : 48 ≤ c.val ∧ c.val ≤ 57 := hDig
    unfold Lean.isIdRest Char.isAlphanum Char.isDigit
    have hDigBool : (c.val ≥ 48 && c.val ≤ 57) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact hN
    simp [hDigBool]
  have hToStr : (Name.mkSimple s!"panicArg{i}").toString = "panicArg" ++ Nat.repr i := by
    rw [hS]
    exact ExtNames.name_toString_simple hNe hFront hRest
  rw [hToStr]
  have notStarts : ∀ (p : String), p.toList.head? ≠ some 'p' → p ≠ "" →
      ("panicArg" ++ Nat.repr i).startsWith p = false := by
    intro p hp hne
    rw [String.startsWith_string_eq_false_iff]
    rintro ⟨rest, hRest⟩
    cases hP : p.toList with
    | nil => exact hne (by rw [← String.ofList_toList (s := p), hP])
    | cons ch tl =>
      rw [hP, String.toList_append] at hRest
      have hHead := congrArg List.head? hRest
      have hR : ("panicArg".toList ++ (Nat.repr i).toList).head? = some 'p' := rfl
      rw [List.cons_append, List.head?_cons, hR] at hHead
      exact hp (by rw [hP]; exact hHead)
  exact ⟨notStarts "_fir_" (by decide +kernel) (by decide +kernel),
         notStarts "inline" (by decide +kernel) (by decide +kernel)⟩

private theorem simple_panic_param_noPrefix (s : String)
    (hne : s ≠ "") (h1 : Lean.isIdFirst s.front = true) (h2 : s.toList.all Lean.isIdRest = true)
    (hF : s.startsWith "_fir_" = false) (hI : s.startsWith "inline" = false) :
    (Name.str .anonymous s).toString.startsWith "_fir_" = false ∧
    (Name.str .anonymous s).toString.startsWith "inline" = false := by
  rw [ExtNames.name_toString_simple hne h1 h2]
  exact ⟨hF, hI⟩

theorem panicFunctionOf_params_noPrefix (imp : Fir.Wasm.Import) :
    ∀ p ∈ (panicFunctionOf imp).params,
      p.1.name.toString.startsWith "_fir_" = false ∧
      p.1.name.toString.startsWith "inline" = false := by
  have hE := simple_panic_param_noPrefix "panicErased" (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hD := simple_panic_param_noPrefix "panicDefault" (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hM := simple_panic_param_noPrefix "panicMessage" (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold panicFunctionOf
  dsimp only
  split
  · rintro ⟨v, k⟩ hp
    simp only [panicFunction, panicFunctionFor, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hE
    · exact hD
    · exact hM
  · cases panicSignature? imp.signature with
    | some p =>
      rintro ⟨v, k⟩ hq
      simp only [panicFunctionFor, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hE
      · exact hD
      · exact hM
    | none =>
      intro q hq
      simp only [rprPanicStubFor] at hq
      obtain ⟨i, _, rfl⟩ := Array.mem_mapIdx.mp hq
      exact panicArg_noPrefix i

theorem panicFunctionOf_name {imp : Fir.Wasm.Import} {nm : Name}
    (hDecl : imp.declaration? = some nm) :
    (panicFunctionOf imp).name = nm := by
  unfold panicFunctionOf
  rw [hDecl]
  dsimp only [Option.getD]
  split
  · rename_i hEq
    exact (beq_iff_eq.mp hEq).symm
  · cases panicSignature? imp.signature with
    | some p => rfl
    | none => rfl

theorem panicFunctionOf_sig {imp : Fir.Wasm.Import} {nm : Name}
    (hDecl : imp.declaration? = some nm)
    (hPanSig : nm = panicFunction.name → imp.signature = panicFunction.signature) :
    (panicFunctionOf imp).signature = imp.signature := by
  unfold panicFunctionOf
  rw [hDecl]
  dsimp only [Option.getD]
  split
  · rename_i hEq
    exact (hPanSig (beq_iff_eq.mp hEq)).symm
  · cases hPS : panicSignature? imp.signature with
    | some p =>
      rcases p with ⟨dk, mk⟩
      unfold panicSignature? at hPS
      cases hS : imp.signature with
      | mk ps rs =>
        rw [hS] at hPS
        cases hPs : ps.toList with
        | nil => simp [hPs] at hPS
        | cons a l1 =>
          cases a <;> try (simp [hPs] at hPS)
          cases l1 with
          | nil => simp at hPS
          | cons b l2 =>
            cases l2 with
            | nil => simp at hPS
            | cons c l3 =>
              cases l3 with
              | cons _ _ => simp at hPS
              | nil =>
                cases hRs : rs.toList with
                | nil => simp [hRs] at hPS
                | cons r l4 =>
                  cases l4 with
                  | cons _ _ => simp [hRs] at hPS
                  | nil =>
                    simp only [hRs] at hPS
                    split at hPS
                    · rename_i hCond
                      cases hPS
                      have hR : r = dk := hCond.2
                      have hPsEq : ps = #[.erased, dk, mk] := Array.toList_inj.mp (by simpa using hPs)
                      have hRsEq : rs = #[dk] := Array.toList_inj.mp (by simpa [hR] using hRs)
                      simp [Function.signature, panicFunctionFor, hPsEq, hRsEq]
                    · cases hPS
    | none =>
      simp only [Function.signature, rprPanicStubFor]
      cases hS : imp.signature with
      | mk ps rs =>
        congr 1
        apply Array.ext'
        rw [Array.toList_map, Array.toList_mapIdx]
        have go : ∀ (k : Nat) (xs : List AbiKind),
            ((xs.mapIdx (fun i v => (({ name := Name.mkSimple s!"panicArg{i + k}" } : FVarId), v))).map Prod.snd) = xs := by
          intro k xs
          induction xs generalizing k with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.mapIdx_cons, List.map_cons, Nat.zero_add]
            congr 1
            have hStep : (fun (i : Nat) (v : AbiKind) => (({ name := Name.mkSimple s!"panicArg{i + 1 + k}" } : FVarId), v)) =
                (fun (i : Nat) (v : AbiKind) => (({ name := Name.mkSimple s!"panicArg{i + (k + 1)}" } : FVarId), v)) := by
              funext i v
              have hIdx : i + 1 + k = i + (k + 1) := by omega
              rw [hIdx]
            rw [hStep]
            exact ih (k + 1)
        simpa [List.mapIdx] using go 0 ps.toList

theorem additions_mem {m : Fir.Wasm.Module} {f : Function} (h : f ∈ additions m) :
    (∃ imp ∈ panicImports m, f = panicFunctionOf imp) ∨
      f = appendFunction floorReportDescriptor ∨
      f = resetFunction floorReportDescriptor := by
  unfold additions at h
  rcases Array.mem_append.mp h with hPan | hW
  · obtain ⟨imp, hImp, rfl⟩ := Array.mem_map.mp hPan
    exact .inl ⟨imp, hImp, rfl⟩
  · exact .inr (by simpa [writers] using hW)

def Extra (op : RuntimeOp) : Prop := op = .inc 1 true ∨ op = .dec 1 false none

theorem collected (fs gs : Array Function) (op : RuntimeOp) :
    op ∈ (collectRuntimeOps (fs ++ gs)).toList ↔
      op ∈ (collectRuntimeOps fs).toList ∨ op ∈ (collectRuntimeOps gs).toList := by
  simp only [(collectRuntimeOps_nodup_and_mem _).2, Array.toList_append, List.mem_append]
  exact ⟨fun ⟨f, h, body⟩ => h.elim (fun a => .inl ⟨f,a,body⟩) (fun b => .inr ⟨f,b,body⟩),
    fun h => h.elim (fun ⟨f,a,body⟩ => ⟨f,.inl a,body⟩) (fun ⟨f,b,body⟩ => ⟨f,.inr b,body⟩)⟩

private theorem collectRuntimeOpsFrom_nodup_and_mem (init : Array RuntimeOp)
    (hInitNd : init.toList.Nodup) (fns : Array Function) :
    (collectRuntimeOpsFrom init fns).toList.Nodup ∧
    ∀ op, op ∈ (collectRuntimeOpsFrom init fns).toList ↔
      op ∈ init.toList ∨ ∃ fn ∈ fns.toList, ∃ i ∈ fn.body, HasRuntimeOpInstr op i := by
  unfold collectRuntimeOpsFrom
  have hSeen : ∀ (xs : List RuntimeOp) (s : Std.HashSet RuntimeOp),
      (∀ x, (xs.foldl (fun acc op => acc.insert op) s).contains x = true ↔
        x ∈ xs ∨ s.contains x = true) := by
    intro xs
    induction xs with
    | nil => intro s x; simp
    | cons a tl ih =>
      intro s x
      rw [List.foldl_cons, ih]
      simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      grind
  have hGo : ∀ (ls : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      st.1.toList.Nodup → (∀ x, st.2.contains x = true ↔ x ∈ st.1.toList) →
      let res := ls.foldl (fun state fn =>
        fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) st
      res.1.toList.Nodup ∧
      (∀ x, res.2.contains x = true ↔ x ∈ res.1.toList) ∧
      (∀ x, x ∈ res.1.toList ↔ x ∈ st.1.toList ∨ ∃ fn ∈ ls, ∃ i ∈ fn.body, HasRuntimeOpInstr x i) := by
    intro ls
    induction ls with
    | nil => intro st hNd hInv; exact ⟨hNd, hInv, by intro x; simp⟩
    | cons fn rest ih =>
      intro st hNd hInv
      rw [List.foldl_cons]
      have h1 := collectInstruction_foldl_spec fn.body st hNd hInv
      have h2 := ih _ h1.1 h1.2.1
      refine ⟨h2.1, h2.2.1, fun x => ?_⟩
      rw [h2.2.2 x, h1.2.2 x]
      constructor
      · rintro ((hS | hFn) | ⟨g, hg, hG⟩)
        · exact .inl hS
        · exact .inr ⟨fn, List.mem_cons_self, hFn⟩
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hG⟩
      · rintro (hS | ⟨g, hg, hG⟩)
        · exact .inl (.inl hS)
        · rcases List.mem_cons.mp hg with rfl | hRest
          · exact .inl (.inr hG)
          · exact .inr ⟨g, hRest, hG⟩
  dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hInitInv : ∀ x,
      (init.toList.foldl (fun seen op => seen.insert op)
        (Std.HashSet.emptyWithCapacity (init.size + fns.size))).contains x = true ↔
        x ∈ init.toList := by
    intro x
    rw [hSeen]
    simp [Std.HashSet.contains_emptyWithCapacity]
  have hRes := hGo fns.toList (init, _) hInitNd hInitInv
  exact ⟨hRes.1, hRes.2.2⟩

theorem operations_nodup (v : validateModule m = .ok ()) :
    (operations m).toList.Nodup := by
  have fact := (moduleShapeFacts_iff _).mp (ecValidateModuleParts v).1
  exact (collectRuntimeOpsFrom_nodup_and_mem m.runtimeOperations
    (ImportFacts.operations_nodup m fact) (panicAdded m)).1

theorem operations_mem (v : validateModule m = .ok ()) (op : RuntimeOp) :
    op ∈ (operations m).toList ↔
      op ∈ m.runtimeOperations.toList ∨
        ∃ fn ∈ (panicAdded m).toList, ∃ i ∈ fn.body, HasRuntimeOpInstr op i := by
  have fact := (moduleShapeFacts_iff _).mp (ecValidateModuleParts v).1
  exact (collectRuntimeOpsFrom_nodup_and_mem m.runtimeOperations
    (ImportFacts.operations_nodup m fact) (panicAdded m)).2 op

theorem panicFunctionOf_extra {imp : Fir.Wasm.Import} {op : RuntimeOp} {i : Instruction}
    (hi : i ∈ (panicFunctionOf imp).body) (hop : HasRuntimeOpInstr op i) : Extra op := by
  rcases panicFunctionOf_body imp with hB | hB
  · rw [hB] at hi
    simp only [panicFunction, panicFunctionFor, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [HasRuntimeOpInstr] at hop
    · exact .inl hop
    · exact .inr hop
  · rw [hB] at hi
    simp only [List.mem_singleton] at hi
    subst hi; simp [HasRuntimeOpInstr] at hop

theorem operations_sub_extra (v : validateModule m = .ok ()) (op : RuntimeOp)
    (h : op ∈ (operations m).toList) :
    op ∈ m.runtimeOperations.toList ∨ Extra op := by
  rcases (operations_mem v op).mp h with hOld | ⟨fn, hFn, i, hi, hop⟩
  · exact .inl hOld
  · rw [panicAdded, Array.toList_map] at hFn
    obtain ⟨imp, _, rfl⟩ := List.mem_map.mp hFn
    exact .inr (panicFunctionOf_extra hi hop)

def ref : Fir.Wasm.Module := { coreMemRefModule with
  functions := #[appendFunction floorReportDescriptor]
  imports := #[runtimeImport 0 (.inc 1 true), runtimeImport 1 (.dec 1 false none)] }

theorem checked_panicFunctionFor (p : Form n ys) (nm : Name) (dk mk : AbiKind)
    (hDk : dk.isObjectLike = true) (hMk : mk.isObjectLike = true)
    (app : appendFunction floorReportDescriptor ∈ n.functions.toList)
    (rc : ∀ op, Extra op → op ∈ n.runtimeOperations.toList)
    (mem : n.memory = some ResidentRuntime.residentMemory) :
    validateFunctionWithIndex n.checkIndex n (panicFunctionFor nm dk mk) = .ok () := by
  have hSig : ∀ t s, ref.callSignature? t = some s → n.checkIndex.callSignature? t = some s := by
    intro t s h
    cases t with
    | runtime op =>
      rw [p.index.1]
      change (if ref.imports.any (·.key == .runtime op) then some op.signature else none) = some s at h
      by_cases hit : ref.imports.any (·.key == .runtime op) = true
      · have extra : Extra op := by
          rw [← Array.any_toList, List.any_eq_true] at hit
          obtain ⟨i, hi, eq⟩ := hit
          have key := beq_iff_eq.mp eq
          simp only [ref, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact .inl (ImportKey.runtime.inj key).symm
          · exact .inr (ImportKey.runtime.inj key).symm
        rw [ite_eq_left hit] at h
        rw [ite_eq_left (rc op extra), h]
      · rw [ite_eq_right hit] at h; cases h
    | declaration d =>
      simp [Module.callSignature?, ref, runtimeImport, Import.declaration?] at h
      obtain ⟨rfl, rfl⟩ := h
      exact p.local_sig _ app
  have hMem : ref.memory.isSome = true → n.memory.isSome = true := fun _ => by simp [mem]
  have hGlobs : ∀ (idx : Nat) (k : AbiKind), ref.globalKinds[idx]? = some k → n.globalKinds[idx]? = some k :=
    fun i k h => False.elim (coreMemRefModule_no_globs i k h)
  cases dk <;> try (simp [AbiKind.isObjectLike] at hDk)
  all_goals (cases mk <;> try (simp [AbiKind.isObjectLike] at hMk))
  all_goals
    exact validateFunction_of_normRemap_none id ref n (panicFunctionFor `panicCore _ _) (panicFunctionFor nm _ _)
      (by decide +kernel) (by decide +kernel) rfl rfl rfl hMem hGlobs hSig (by decide +kernel)

theorem checked_panicStubFor (n : Fir.Wasm.Module) (nm : Name) (sig : Signature) :
    validateFunctionWithIndex n.checkIndex n (rprPanicStubFor nm sig) = .ok () := by
  change validateFunction n (rprPanicStubFor nm sig) = .ok ()
  apply validateFunction_ok_of_nodup n (rprPanicStubFor nm sig)
  · simp only [rprPanicStubFor, Array.append_empty, Array.toList_map, Array.toList_mapIdx]
    have hInj : ∀ i j : Nat,
        ({ name := Name.mkSimple s!"panicArg{i}" } : FVarId) = { name := Name.mkSimple s!"panicArg{j}" } →
        i = j := by
      intro i j hEq
      have hStr : s!"panicArg{i}" = s!"panicArg{j}" := by
        have hNm : Name.mkSimple s!"panicArg{i}" = Name.mkSimple s!"panicArg{j}" :=
          congrArg FVarId.name hEq
        simpa [Name.mkSimple] using hNm
      have hRep : Nat.repr i = Nat.repr j := by
        have hA : "panicArg" ++ Nat.repr i = "panicArg" ++ Nat.repr j := by simpa using hStr
        have hL := congrArg String.toList hA
        simp only [String.toList_append, List.append_cancel_left_eq] at hL
        rw [← String.ofList_toList (s := Nat.repr i), ← String.ofList_toList (s := Nat.repr j), hL]
      exact nat_repr_inj i j hRep
    have go : ∀ (k : Nat) (xs : List AbiKind),
        ((xs.mapIdx (fun i v => (({ name := Name.mkSimple s!"panicArg{i + k}" } : FVarId), v))).map Prod.fst).Nodup := by
      intro k xs
      induction xs generalizing k with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        simp only [List.mapIdx_cons, List.map_cons, Nat.zero_add, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hMem
          rw [List.mem_map] at hMem
          obtain ⟨⟨id, v⟩, hIn, hEq⟩ := hMem
          rw [List.mem_iff_getElem] at hIn
          obtain ⟨idx, hIdx, hAt⟩ := hIn
          simp only [List.getElem_mapIdx] at hAt
          have hIdEq := congrArg Prod.fst hAt
          dsimp only at hIdEq hEq
          have hK := hInj (idx + 1 + k) k (hIdEq.trans hEq)
          omega
        · have hIH := ih (k + 1)
          have hMap : (fun (i : Nat) (v : AbiKind) => (({ name := Name.mkSimple s!"panicArg{i + 1 + k}" } : FVarId), v)) =
              (fun (i : Nat) (v : AbiKind) => (({ name := Name.mkSimple s!"panicArg{i + (k + 1)}" } : FVarId), v)) := by
            funext i v
            have hIdx : i + 1 + k = i + (k + 1) := by omega
            rw [hIdx]
          rw [hMap]
          exact hIH
    simpa [List.mapIdx] using go 0 sig.params.toList
  · simp [rprPanicStubFor, collectLabels, collectLabelsInstruction]
  · exact rfl
  · rfl
  · intro _ h; cases h

theorem checked_panicFunctionOf (p : Form n ys) (imp : Fir.Wasm.Import)
    (app : appendFunction floorReportDescriptor ∈ n.functions.toList)
    (rc : ∀ op, (∃ i ∈ (panicFunctionOf imp).body, HasRuntimeOpInstr op i) → op ∈ n.runtimeOperations.toList)
    (mem : n.memory = some ResidentRuntime.residentMemory) :
    validateFunctionWithIndex n.checkIndex n (panicFunctionOf imp) = .ok () := by
  unfold panicFunctionOf
  dsimp only
  split
  · rename_i hEq
    have hExtra : ∀ op, Extra op → op ∈ n.runtimeOperations.toList := by
      intro op hE
      apply rc op
      unfold panicFunctionOf; simp only [hEq, ↓reduceIte]
      rcases hE with rfl | rfl
      · exact ⟨.call (.runtime (.inc 1 true)), by simp [panicFunction, panicFunctionFor], by simp [HasRuntimeOpInstr]⟩
      · exact ⟨.call (.runtime (.dec 1 false none)), by simp [panicFunction, panicFunctionFor], by simp [HasRuntimeOpInstr]⟩
    exact checked_panicFunctionFor p `panicCore .tobject .object rfl rfl app hExtra mem
  · rename_i hNe
    cases hPS : panicSignature? imp.signature with
    | some pair =>
      rcases pair with ⟨dk, mk⟩
      have hObj : dk.isObjectLike = true ∧ mk.isObjectLike = true := by
        unfold panicSignature? at hPS
        split at hPS
        · split at hPS
          · rename_i hCond
            cases hPS
            exact Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hCond).1
          · cases hPS
        · cases hPS
      have hExtra : ∀ op, Extra op → op ∈ n.runtimeOperations.toList := by
        intro op hE
        apply rc op
        unfold panicFunctionOf; simp only [hNe, Bool.false_eq_true, ↓reduceIte, hPS]
        rcases hE with rfl | rfl
        · exact ⟨.call (.runtime (.inc 1 true)), by simp [panicFunctionFor], by simp [HasRuntimeOpInstr]⟩
        · exact ⟨.call (.runtime (.dec 1 false none)), by simp [panicFunctionFor], by simp [HasRuntimeOpInstr]⟩
      exact checked_panicFunctionFor p _ dk mk hObj.1 hObj.2 app hExtra mem
    | none =>
      exact checked_panicStubFor n _ imp.signature

variable {m : Fir.Wasm.Module}

structure Inputs (m : Fir.Wasm.Module) : Prop where
  valid : validateModule m = .ok ()
  memory : m.memory = none
  data : m.dataSegments = #[]
  ext : ∀ i ∈ (externals m).toList, i.moduleName ≠ "fir"
  sig : ∀ i ∈ (externals m).toList, i.declaration? = some panicFunction.name →
    i.signature = panicFunction.signature
  notRewind : ∀ i ∈ (externals m).toList, i.declaration? ≠ some ResidentAllocator.rewindName
  paramsNonEmpty : ∀ i ∈ (externals m).toList, i.signature.params.isEmpty = false
  imports : ∀ i ∈ m.imports, i.declaration? ≠ some appendName ∧
    i.declaration? ≠ some appendBoundsName ∧ i.declaration? ≠ some resetName
  functions : ∀ f ∈ m.functions, f.name ≠ appendName ∧
    f.name ≠ appendBoundsName ∧ f.name ≠ resetName
  exports : ∀ e ∈ m.exports, e.toString ≠ "memory"
  init : ∀ name ∈ m.initializers, name ∈ m.functions.map (·.name)

theorem Inputs.fresh (p : Inputs m) (w : Function) (hw : w ∈ writers.toList) :
    w.name ∉ (m.functions.map (·.name)).toList ∧
      w.name ∉ ((externals m).filterMap (·.declaration?)).toList := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp h)
    rcases hw with rfl | rfl
    · exact (p.functions _ hf).1 he
    · exact (p.functions _ hf).2.2 he
  · intro h
    obtain ⟨i, hi, he⟩ := Array.mem_filterMap.mp (Array.mem_toList_iff.mp h)
    have hmi := (Array.mem_filter.mp hi).1
    rcases hw with rfl | rfl
    · exact (p.imports _ hmi).1 he
    · exact (p.imports _ hmi).2.2 he

theorem writer_ops : collectRuntimeOps writers = #[] := by
  apply collectRuntimeOps_empty_of_noRuntimeOp
  intro f hf i hi
  have nr : f.body.all noRuntimeOpBool = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide +kernel
  exact noRuntimeOp_of_bool i (List.all_eq_true.mp nr i hi)

theorem Inputs.extension (p : Inputs m) (nonEmpty : (panicImports m).isEmpty = false) :
    Extension m (output m) (externals m) (remainingExternals m) := by
  have hInit := Form.initial p.valid p.ext
  have hPanNames : ((panicAdded m).map (·.name)).toList =
      ((panicImports m).filterMap (·.declaration?)).toList := by
    rw [panicAdded, Array.toList_map, Array.toList_map, List.map_map, Array.toList_filterMap]
    have go : ∀ (xs : List Fir.Wasm.Import),
        (∀ imp ∈ xs, isPanicImport imp = true) →
        xs.map (Function.name ∘ panicFunctionOf) = xs.filterMap (·.declaration?) := by
      intro xs hAll
      induction xs with
      | nil => rfl
      | cons imp rest ih =>
        obtain ⟨_, nm, hD⟩ := isPanicImport_external (hAll imp List.mem_cons_self)
        simp only [List.map_cons, List.filterMap_cons, Function.comp, hD,
          panicFunctionOf_name hD]
        congr 1
        exact ih (fun j hj => hAll j (List.mem_cons_of_mem _ hj))
    exact go (panicImports m).toList (fun imp h => (panicImports_mem_externals h).2)
  have hSubPan : ((panicImports m).filterMap (·.declaration?)).toList.Sublist
      ((externals m).filterMap (·.declaration?)).toList := by
    rw [Array.toList_filterMap, Array.toList_filterMap, panicImports, externals,
      Array.toList_filter, Array.toList_filter]
    apply List.Sublist.filterMap
    have go : ∀ (xs : List Fir.Wasm.Import),
        (xs.filter isPanicImport).Sublist (xs.filter (·.operation?.isNone)) := by
      intro xs
      induction xs with
      | nil => exact .slnil
      | cons imp rest ih =>
        simp only [List.filter_cons]
        cases hP : isPanicImport imp with
        | true =>
          rw [(isPanicImport_external hP).1]
          exact .cons_cons _ ih
        | false =>
          cases imp.operation?.isNone with
          | true => exact .cons _ ih
          | false => exact ih
    exact go m.imports.toList
  have hPanNd : ((panicAdded m).map (·.name)).toList.Nodup := by
    rw [hPanNames]
    exact hInit.valid.declsNodup.sublist hSubPan
  have hFnNames : ((output m).functions.map (·.name)).toList =
      (m.functions.map (·.name)).toList ++
        ((panicAdded m).map (·.name)).toList ++
        (writers.map (·.name)).toList := by
    simp [output, additions, Array.toList_map, Array.toList_append, List.append_assoc]
  have hNewNd : ((output m).functions.map (·.name)).toList.Nodup := by
    rw [hFnNames, List.nodup_append, List.nodup_append]
    refine ⟨⟨hInit.nodup, hPanNd, ?_⟩, by decide +kernel, ?_⟩
    · intro a ha b hb eq
      subst a
      rw [hPanNames] at hb
      exact hInit.disjoint b (hSubPan.subset hb) ha
    · intro a ha b hb eq
      subst a
      rw [Array.toList_map] at hb
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with hOld | hPan
      · exact (p.fresh w hw).1 hOld
      · rw [hPanNames] at hPan
        exact (p.fresh w hw).2 (hSubPan.subset hPan)
  have hDisj : ∀ d ∈ ((remainingExternals m).filterMap (·.declaration?)).toList,
      d ∉ ((output m).functions.map (·.name)).toList := by
    intro d hd hIn
    rw [Array.toList_filterMap, remainingExternals, Array.toList_filter] at hd
    obtain ⟨j, hj, hD⟩ := List.mem_filterMap.mp hd
    rw [List.mem_filter, Bool.not_eq_true'] at hj
    rw [hFnNames] at hIn
    rcases List.mem_append.mp hIn with hOldOrPan | hW
    · rcases List.mem_append.mp hOldOrPan with hOld | hPan
      · exact hInit.exclude hj.1 hD hOld
      · rw [hPanNames, Array.toList_filterMap] at hPan
        obtain ⟨k, hk, hDK⟩ := List.mem_filterMap.mp hPan
        obtain ⟨hkExt, hkPan⟩ := panicImports_mem_externals hk
        have hSame : k = j := by
          have hKeys := (moduleShapeFacts_iff m).mp (ecValidateModuleParts p.valid).1
          have hImpK : k ∈ m.imports.toList := by
            rw [externals, Array.toList_filter, List.mem_filter] at hkExt; exact hkExt.1
          have hImpJ : j ∈ m.imports.toList := by
            have hj1 := hj.1; rw [externals, Array.toList_filter, List.mem_filter] at hj1; exact hj1.1
          have hKeyEq : k.key = j.key := by
            cases hk' : k.key <;> simp [Import.declaration?, hk'] at hDK
            cases hj' : j.key <;> simp [Import.declaration?, hj'] at hD
            rw [hDK, hD]
          have hNd := firstDuplicateIndexed?_none_nodup _ hKeys.importKeysNodup
          rw [Array.toList_map] at hNd
          have hAll : ∀ (l : List Fir.Wasm.Import), (l.map (·.key)).Nodup →
              ∀ a ∈ l, ∀ b ∈ l, a.key = b.key → a = b := by
            intro l
            induction l with
            | nil => intro _ _ h; cases h
            | cons x xs ih =>
              intro hN a ha b hb hEq
              rw [List.map_cons, List.nodup_cons] at hN
              rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
              · rfl
              · exact absurd (List.mem_map.mpr ⟨b, hb', hEq.symm⟩) hN.1
              · exact absurd (List.mem_map.mpr ⟨a, ha', hEq⟩) hN.1
              · exact ih hN.2 a ha' b hb' hEq
          exact hAll m.imports.toList hNd k hImpK j hImpJ hKeyEq
        subst hSame
        rw [hkPan] at hj; cases hj.2
    · rw [Array.toList_map] at hW
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hW
      apply (p.fresh w hw).2
      rw [Array.toList_filterMap]
      exact List.mem_filterMap.mpr ⟨j, hj.1, hD⟩
  have hImps : (output m).imports = (output m).runtimeOperations.mapIdx runtimeImport ++ remainingExternals m := by
    simp [output, nonEmpty]
  refine ⟨hInit, ⟨hImps, hInit.valid.filter_subset _, hNewNd, hDisj⟩, p.valid, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro g hg
    simp only [output, Array.toList_append]
    exact List.mem_append_left _ hg
  · intro j hj d hD
    by_cases hPan : isPanicImport j = true
    · right
      have hjImp : j ∈ m.imports.toList := by
        rw [externals, Array.toList_filter, List.mem_filter] at hj; exact hj.1
      have hjPan : j ∈ (panicImports m).toList := by
        rw [panicImports, Array.toList_filter, List.mem_filter]
        exact ⟨hjImp, hPan⟩
      refine ⟨panicFunctionOf j, ?_, panicFunctionOf_name hD,
        panicFunctionOf_sig hD (fun hEq => p.sig j hj (hEq ▸ hD))⟩
      simp only [output, additions, panicAdded, Array.toList_append, Array.toList_map]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, hjPan, rfl⟩))
    · left
      rw [remainingExternals, Array.toList_filter, List.mem_filter]
      exact ⟨hj, by simp [Bool.eq_false_iff.mpr hPan]⟩
  · intro op hop
    simp only [output, nonEmpty, Bool.false_eq_true, ↓reduceIte]
    exact (operations_mem p.valid op).mpr (.inl hop)

theorem Inputs.validated (p : Inputs m) (nonEmpty : (panicImports m).isEmpty = false) :
    validateModule (output m) = .ok () := by
  have e := p.extension nonEmpty
  have opEq : (output m).runtimeOperations = operations m := by simp [output, nonEmpty]
  have fnEq : (output m).functions = m.functions ++ panicAdded m ++ writers := by
    simp [output, additions, Array.append_assoc]
  have app : appendFunction floorReportDescriptor ∈ (output m).functions.toList := by
    rw [fnEq]; simp [writers]
  have reset : resetFunction floorReportDescriptor ∈ (output m).functions.toList := by
    rw [fnEq]; simp [writers]
  have old := (moduleShapeFacts_iff _).mp (ecValidateModuleParts p.valid).1
  apply e.valid_module rfl rfl
  · intro op hop
    rw [opEq] at hop
    rcases operations_sub_extra p.valid op hop with h | rfl | rfl
    · exact .inl h
    · right; unfold Ordinary; decide +kernel
    · right; unfold Ordinary; decide +kernel
  · rw [opEq]; exact operations_nodup p.valid
  · rw [fnEq, opEq, runtimeOperationsValid_iff]
    have hOld := (runtimeOperationsValid_iff _ _ _ _).mp old.rtOpsCover
    constructor
    · intro op hop
      rw [← Array.mem_toList_iff, collected, writer_ops] at hop
      simp only [List.not_mem_nil, or_false] at hop
      rw [collected] at hop
      rw [← Array.mem_toList_iff, operations_mem p.valid]
      rcases hop with hM | hPan
      · exact .inl (Array.mem_toList_iff.mpr (hOld.1 op (Array.mem_toList_iff.mp hM)))
      · exact .inr ((collectRuntimeOps_nodup_and_mem (panicAdded m)).2 op |>.mp hPan)
    · intro op hop
      rw [← Array.mem_toList_iff, operations_mem p.valid] at hop
      rcases hop with hM | hPan
      · rcases hOld.2 op (Array.mem_toList_iff.mp hM) with hIn | hDC
        · left
          rw [← Array.mem_toList_iff, collected, collected]
          exact .inl (.inl (Array.mem_toList_iff.mpr hIn))
        · right
          cases op with
          | cacheSet nm k =>
            simp only [isDeclaredInitializerCacheSet, Bool.and_eq_true] at hDC ⊢
            refine ⟨hDC.1, ?_⟩
            cases hS : m.checkIndex.callSignature? (.declaration nm) with
            | none => simp [hS] at hDC
            | some sg =>
              rw [hS] at hDC
              rw [e.calls (.declaration nm) sg hS]
              exact hDC.2
          | _ => simp [isDeclaredInitializerCacheSet] at hDC
      · left
        rw [← Array.mem_toList_iff, collected, collected]
        exact .inl (.inr ((collectRuntimeOps_nodup_and_mem (panicAdded m)).2 op |>.mpr hPan))
  · have fresh : resetName ∉ m.exports.toList :=
      fun h => (p.fresh _ (show resetFunction floorReportDescriptor ∈ writers.toList from by
        simp)).1 (old.exportsInFns _ h)
    simp only [output, Array.toList_push, List.nodup_append]
    exact ⟨firstDuplicateIndexed?_none_nodup _ old.exportsNodup, by simp,
      by intro a ha b hb eq; rw [List.mem_singleton] at hb; exact fresh ((eq.trans hb) ▸ ha)⟩
  · intro name hn
    simp only [output, Array.toList_push, List.mem_append, List.mem_singleton] at hn
    rw [Array.toList_map]
    rcases hn with h | rfl
    · have hfn := old.exportsInFns name h
      rw [Array.toList_map] at hfn
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hfn
      exact List.mem_map.mpr ⟨f,e.retain _ hf,rfl⟩
    · exact List.mem_map.mpr ⟨_,reset,rfl⟩
  · intro name hn
    simp only [output, Array.toList_push, List.mem_append, List.mem_singleton] at hn
    rcases hn with h | rfl
    · exact p.exports _ (Array.mem_toList_iff.mp h)
    · exact resetName_toString_ne_memory
  · simp [output,p.data]
  · intro f hf
    rw [fnEq, Array.toList_append, Array.toList_append] at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (h | hPan) | rfl | rfl
    · exact .inl h
    · right
      rw [panicAdded, Array.toList_map] at hPan
      obtain ⟨imp, hImp, rfl⟩ := List.mem_map.mp hPan
      exact checked_panicFunctionOf e.dst imp app
        (fun op hop => by
          rw [opEq, operations_mem p.valid]
          exact .inr ⟨panicFunctionOf imp,
            by rw [panicAdded, Array.toList_map]; exact List.mem_map.mpr ⟨imp, hImp, rfl⟩, hop⟩)
        rfl
    · exact .inr (validateFunction_appendFunction (m := output m) rfl)
    · exact .inr (validateFunction_resetFunction (m := output m) rfl)

def replaced (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  { m with
    functions := m.functions ++ panicAdded m
    imports := (operations m).mapIdx runtimeImport ++ remainingExternals m
    runtimeOperations := operations m }

private theorem buildPanicFunction_eq_ok (p : Inputs m) {imp : Fir.Wasm.Import}
    (hPan : imp ∈ (panicImports m).toList) :
    rprBuildPanicFunction imp = .ok (panicFunctionOf imp) := by
  obtain ⟨hExt, hIsPan⟩ := panicImports_mem_externals hPan
  obtain ⟨_, nm, hD⟩ := isPanicImport_external hIsPan
  have hNeRew : nm ≠ ResidentAllocator.rewindName := fun hEq =>
    p.notRewind imp hExt (hD.trans (congrArg some hEq))
  have hNonEmp : imp.signature.params.isEmpty = false := p.paramsNonEmpty imp hExt
  unfold rprBuildPanicFunction panicFunctionOf
  rw [hD]
  dsimp only [Option.getD]
  simp only [beq_false_of_ne hNeRew, hNonEmp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hEq
    have hSig : imp.signature = panicFunction.signature := p.sig imp hExt (by rw [hD, beq_iff_eq.mp hEq])
    have hBeq : (imp.signature == {
        params := panicFunction.params.map (·.2), results := panicFunction.results }) = true := by
      rw [hSig]; exact signature_beq_refl _
    simp [hBeq, pure, Except.pure]
  · cases panicSignature? imp.signature with
    | some _ => simp [pure, Except.pure]
    | none => simp [pure, Except.pure]

theorem Inputs.step (p : Inputs m) (nonEmpty : (panicImports m).isEmpty = false) :
    rprInstallPanic m = .ok (replaced m) := by
  have hMap : (panicImports m).mapM rprBuildPanicFunction = .ok (panicAdded m) := by
    have hList : ∀ (xs : List Fir.Wasm.Import),
        (∀ imp ∈ xs, rprBuildPanicFunction imp = .ok (panicFunctionOf imp)) →
        xs.mapM rprBuildPanicFunction = .ok (xs.map panicFunctionOf) := by
      intro xs hAll
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.mapM_cons, hAll x List.mem_cons_self, Bind.bind, Except.bind,
          ih (fun y hy => hAll y (List.mem_cons_of_mem _ hy)), pure, Except.pure, List.map_cons]
    have hL := hList (panicImports m).toList (fun imp h => buildPanicFunction_eq_ok p h)
    have hArr : Array.toList <$> ((panicImports m).mapM rprBuildPanicFunction) =
        .ok (panicAdded m).toList := by
      rw [Array.toList_mapM, hL]; simp [panicAdded]
    cases hM : (panicImports m).mapM rprBuildPanicFunction with
    | error e => simp [hM, Functor.map, Except.map] at hArr
    | ok arr =>
      simp only [hM, Functor.map, Except.map, Except.ok.injEq] at hArr
      rw [Array.toList_inj.mp hArr]
  have ext : m.imports.filter (fun j => j.operation?.isNone && !isPanicImport j)
      = remainingExternals m := by
    apply Array.toList_inj.mp
    simp only [remainingExternals, externals, Array.toList_filter, List.filter_filter]
    simp [Bool.and_comm]
  unfold rprInstallPanic
  dsimp only
  rw [show (m.imports.filter isPanicImport).isEmpty = false from nonEmpty]
  simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  rw [show Array.mapM rprBuildPanicFunction (m.imports.filter isPanicImport) = .ok (panicAdded m) from hMap]
  simp only [pure, Except.pure, ext]
  rfl

theorem Inputs.installed (p : Inputs m) (nonEmpty : (panicImports m).isEmpty = false) :
    installFunctions { capacity := floorReportBytes } m =
      .ok (output m, floorReportDescriptor) := by
  have result : { (replaced m) with
      functions := (replaced m).functions ++ writers
      exports := (replaced m).exports.push resetName
      memory := some ResidentRuntime.residentMemory } = output m := by
    simp [replaced, output, additions, nonEmpty, Array.append_assoc]
  unfold installFunctions rprValidateInput rprValidateOutput
  rw [p.valid, p.data, place_floorReportBytes_empty, p.memory]
  dsimp only [Option.all, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  simp only [↓reduceIte]
  rw [forIn_list_except_ok (h := by
    intro nm hnm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
    have noI : m.imports.any (·.declaration? == some nm) = false := by
      rw [← Array.any_toList, List.any_eq_false]
      intro j hj eq
      have ne := p.imports j (Array.mem_toList_iff.mp hj)
      have decl := beq_iff_eq.mp eq
      rcases hnm with rfl | rfl | rfl
      · exact ne.1 decl
      · exact ne.2.1 decl
      · exact ne.2.2 decl
    have noF : m.functions.any (·.name == nm) = false := by
      rw [← Array.any_toList, List.any_eq_false]
      intro f hf eq
      have ne := p.functions f (Array.mem_toList_iff.mp hf)
      have name := beq_iff_eq.mp eq
      rcases hnm with rfl | rfl | rfl
      · exact ne.1 name
      · exact ne.2.1 name
      · exact ne.2.2 name
    simp [noI,noF])]
  dsimp only
  rw [p.step nonEmpty]
  dsimp only
  rw [result, p.validated nonEmpty]
  rfl

theorem absent (h : (panicImports m).isEmpty = true) (i : Fir.Wasm.Import) (hi : i ∈ m.imports) :
    isPanicImport i = false := by
  cases hP : isPanicImport i with
  | false => rfl
  | true =>
    have hMem : i ∈ panicImports m := Array.mem_filter.mpr ⟨hi, hP⟩
    have hPos : 0 < (panicImports m).size := Array.size_pos_of_mem hMem
    have hZero : (panicImports m).size = 0 := Array.isEmpty_iff_size_eq_zero.mp h
    omega

theorem Inputs.install (p : Inputs m) :
    installFunctions { capacity := floorReportBytes } m = .ok (output m, floorReportDescriptor) ∧
    validateModule (output m) = .ok () := by
  cases h : (panicImports m).isEmpty with
  | true =>
    have hEmpty : panicImports m = #[] := Array.isEmpty_iff.mp h
    have hAdd : additions m = writers := by simp [additions, panicAdded, hEmpty]
    have plain := installFunctions_ok_of_valid_no_panic p.valid p.memory p.data (absent h)
      p.imports p.functions p.exports
    simpa only [output, hAdd, h, ↓reduceIte, writers]
      using And.intro plain.1 plain.2.1
  | false => exact ⟨p.installed h, p.validated h⟩

theorem Inputs.remaining (p : Inputs m) (i : Fir.Wasm.Import)
    (hi : i ∈ (externals (output m)).toList) :
    i ∈ (externals m).toList ∧ i.declaration? ≠ some panicFunction.name := by
  cases h : (panicImports m).isEmpty with
  | true =>
    have eq : (output m).imports = m.imports := by simp [output, h]
    unfold externals at hi
    rw [eq] at hi
    have hMem := (Array.mem_filter.mp (Array.mem_toList_iff.mp hi)).1
    have hNP := absent h i hMem
    refine ⟨hi, fun hEq => ?_⟩
    have hIs : isPanicImport i = true := by simp [isPanicImport, panicFunction, panicFunctionFor, hEq]
    rw [hIs] at hNP; cases hNP
  | false =>
    rw [(p.extension h).dst.external_eq] at hi
    rw [remainingExternals, Array.toList_filter, List.mem_filter] at hi
    refine ⟨hi.1, fun hEq => ?_⟩
    have hIs : isPanicImport i = true := by simp [isPanicImport, panicFunction, panicFunctionFor, hEq]
    simp [hIs] at hi

theorem Inputs.retain (p : Inputs m) (op : RuntimeOp) (ho : op ∈ m.runtimeOperations) :
    op ∈ (output m).runtimeOperations := by
  cases h : (panicImports m).isEmpty with
  | true => simpa [output, h] using ho
  | false => exact Array.mem_toList_iff.mp ((p.extension h).ops op (Array.mem_toList_iff.mpr ho))

theorem Inputs.origins (p : Inputs m) (op : RuntimeOp) (ho : op ∈ (output m).runtimeOperations) :
    op ∈ m.runtimeOperations ∨ Extra op := by
  unfold output at ho
  dsimp only at ho
  split at ho
  · exact .inl ho
  · exact (operations_sub_extra p.valid op (Array.mem_toList_iff.mpr ho)).imp_left Array.mem_toList_iff.mp

theorem Inputs.unchanged (p : Inputs m) (op : RuntimeOp) (ne : ¬Extra op) :
    (output m).runtimeOperations.contains op = m.runtimeOperations.contains op := by
  rw [Bool.eq_iff_iff, Array.contains_iff_mem, Array.contains_iff_mem]
  exact ⟨fun h => (p.origins op h).resolve_right ne, p.retain op⟩

theorem Inputs.core (p : Inputs m) (c : CoreLinkableModule m) : CoreLinkableModule (output m) := by
  refine ⟨?_, c.2⟩
  intro op hop
  rcases p.origins op hop with h | rfl | rfl
  · exact c.1 _ h
  · unfold CoreLinkableRuntimeOp; decide +kernel
  · unfold CoreLinkableRuntimeOp; decide +kernel

theorem Inputs.guards (p : Inputs m) (g : AllInitializersHaveCacheGuard m) :
    AllInitializersHaveCacheGuard (output m) := by
  intro name hn f hf eq
  have old : f ∈ m.functions := by
    change f ∈ m.functions ++ additions m at hf
    rcases Array.mem_append.mp hf with h | h
    · exact h
    exfalso
    have old := Array.mem_toList_iff.mpr (p.init name hn)
    rw [← eq] at old
    rcases additions_mem h with ⟨imp, hImp, rfl⟩ | rfl | rfl
    · obtain ⟨hExt, hIsPan⟩ := panicImports_mem_externals (Array.mem_toList_iff.mpr hImp)
      obtain ⟨_, nm, hD⟩ := isPanicImport_external hIsPan
      rw [panicFunctionOf_name hD] at old
      refine (Form.initial p.valid p.ext).disjoint _ ?_ old
      rw [Array.toList_filterMap]
      exact List.mem_filterMap.mpr ⟨imp, hExt, hD⟩
    · exact (p.fresh _ (show appendFunction floorReportDescriptor ∈ writers.toList from by simp)).1 old
    · exact (p.fresh _ (show resetFunction floorReportDescriptor ∈ writers.toList from by simp)).1 old
  obtain ⟨k, results, access⟩ := g name hn f old eq
  exact ⟨k, results, p.retain _ access⟩

end PanicCoverage
end Fir.Compiler.LinkCoverageGeneral
