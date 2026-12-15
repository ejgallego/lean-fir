import FirBlueprint.Targets.CallSupportedParams
import FirBlueprint.Targets.PapPathGap
import FirBlueprint.Targets.PapPathIngress
import FirBlueprint.Targets.PapScanChain

/-! Exact closure-dispatch hit criterion for a retained closure reached via
`takeClosureApplication` under `ClosureHeap (ClosureOrigin p (targets p))`,
equivalently over all program declarations `p.decls` and over the filtered
`candidates p` table. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem eq_of_pairwise_name_ne {α : Type _} {f : α → Name}
    {xs : List α} (hPair : xs.Pairwise fun l r => f l ≠ f r)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hEq : f a = f b) : a = b := by
  induction hPair with
  | nil => cases ha
  | @cons x xs hHead _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact False.elim (hHead b hb' hEq)
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact False.elim (hHead a ha' hEq.symm)
        · exact ih ha' hb'

private theorem matcher_name_eq_of_eq
    {closureId : FVarId} {fn₁ fn₂ : Name} {arity₁ arity₂ fixed₁ fixed₂ : Nat}
    (hEq :
      ([Instruction.localGet closureId,
          .call (.runtime (.closureMatches fn₁ arity₁ fixed₁))] : List Instruction) =
        [.localGet closureId, .call (.runtime (.closureMatches fn₂ arity₂ fixed₂))]) :
    fn₁ = fn₂ := by
  injection hEq with _ hTail
  injection hTail with hCall _
  injection hCall with hTarget
  injection hTarget with hOp
  injection hOp

/-- For a `WasmSupported` program under `ClosureHeap (ClosureOrigin p (targets p))`,
any successful `takeClosureApplication` recovers the target declaration in `candidates p`
together with its parameter ABI kinds of size equal to the closure's `arity`. -/
theorem takeClosure_decl_and_paramKinds_of_wasmSupported
    {p : ImpureProgram} {rt rt' : RuntimeState} {loc : Location}
    {fn : Name} {arity : Nat} {caps : Array Value}
    (supported : WasmSupported p)
    (valid : ClosureHeap (ClosureOrigin p (targets p)) rt.heap)
    (take : takeClosureApplication rt loc = .ok (rt', fn, arity, caps)) :
    ∃ d ks,
      p.findDecl? fn = some d ∧
      d ∈ candidates p ∧
      declarationParameterKinds? p d = some ks ∧
      ks.size = arity ∧
      caps.size < arity := by
  obtain ⟨_, _, hLt, d, hDecl, hCand, hArity⟩ := takeClosure_of_closureHeap_targets valid take
  obtain ⟨ks, hParams, hSize⟩ := supported_parameterKinds supported hDecl
  exact ⟨d, ks, hDecl, hCand, hParams, hSize.trans hArity, hLt⟩

/-- For any closure extracted by `takeClosureApplication` under
`ClosureHeap (ClosureOrigin p (targets p))`, membership of a row guarded by its
`(fn, arity, caps.size)` matcher in the filtered `candidates p` dispatch rows is
identical to membership in the unfiltered `p.decls` dispatch rows. -/
theorem mem_candidates_rows_iff_allDecls_of_takeClosure
    {p : ImpureProgram} {rt rt' : RuntimeState} {loc : Location}
    {fn : Name} {arity : Nat} {caps : Array Value}
    (valid : ClosureHeap (ClosureOrigin p (targets p)) rt.heap)
    (take : takeClosureApplication rt loc = .ok (rt', fn, arity, caps))
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (branch : List Instruction) :
    ([.localGet closureId, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
        (candidates p).toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds) ↔
      ([.localGet closureId, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
        p.decls.toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds) := by
  obtain ⟨_, hInTargets, _, _⟩ := takeClosure_of_closureHeap_targets valid take
  have hMemTargets : fn ∈ targets p := Array.contains_iff_mem.mp hInTargets
  unfold candidates
  rw [mem_closureCandidateRows_filtered_iff_all_of_matcher p declId closureId resultKind
    argumentCode argumentKinds (targets p) (fn := fn) (arity := arity) (fixed := caps.size) rfl]
  simp [hMemTargets]

/-- Existential branch equivalence between the filtered `candidates p` dispatch rows
and the unfiltered `p.decls` dispatch rows for a closure extracted by
`takeClosureApplication` under `ClosureHeap (ClosureOrigin p (targets p))`. -/
theorem exists_branch_mem_candidates_iff_allDecls_of_takeClosure
    {p : ImpureProgram} {rt rt' : RuntimeState} {loc : Location}
    {fn : Name} {arity : Nat} {caps : Array Value}
    (valid : ClosureHeap (ClosureOrigin p (targets p)) rt.heap)
    (take : takeClosureApplication rt loc = .ok (rt', fn, arity, caps))
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind) :
    (∃ branch,
      ([.localGet closureId, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
        (candidates p).toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds)) ↔
      (∃ branch,
        ([.localGet closureId, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
          p.decls.toList.flatMap
            (compileClosureCandidatesForTarget p declId closureId resultKind
              argumentCode argumentKinds)) := by
  constructor
  · rintro ⟨branch, hMem⟩
    exact ⟨branch,
      (mem_candidates_rows_iff_allDecls_of_takeClosure valid take declId closureId resultKind
        argumentCode argumentKinds branch).mp hMem⟩
  · rintro ⟨branch, hMem⟩
    exact ⟨branch,
      (mem_candidates_rows_iff_allDecls_of_takeClosure valid take declId closureId resultKind
        argumentCode argumentKinds branch).mpr hMem⟩

/-- Exact necessary and sufficient hit criterion over all declarations `p.decls` for
the `(fn, arity, caps.size)` matcher of a closure extracted by `takeClosureApplication`
under `p.NamesUnique` and `ClosureHeap (ClosureOrigin p (targets p))`. -/
theorem exists_branch_mem_allDecls_iff_of_takeClosure
    {p : ImpureProgram} {rt rt' : RuntimeState} {loc : Location}
    {fn : Name} {arity : Nat} {caps : Array Value}
    {d : LCNF.Decl .impure} {ks : Array AbiKind}
    (hUnique : p.NamesUnique)
    (valid : ClosureHeap (ClosureOrigin p (targets p)) rt.heap)
    (take : takeClosureApplication rt loc = .ok (rt', fn, arity, caps))
    (hDecl : p.findDecl? fn = some d)
    (hParams : declarationParameterKinds? p d = some ks)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind) :
    (∃ branch,
      ([.localGet closureId, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
        p.decls.toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds)) ↔
      argumentKinds.isEmpty = false ∧
      caps.size + argumentKinds.size ≤ arity ∧
      kindsLeanCompatible argumentKinds (ks.extract caps.size (caps.size + argumentKinds.size)) = true ∧
      (if caps.size + argumentKinds.size < arity then
        resultKind.isObjectLike = true
      else
        ∃ r, effectiveDeclarationResultKind? d = some r ∧
          r.leanCompatible resultKind = true) := by
  obtain ⟨_, _, hLt, target, hTargetDecl, _, hTargetArity⟩ :=
    takeClosure_of_closureHeap_targets valid take
  have hTargetEq : target = d := Option.some.inj (hTargetDecl.symm.trans hDecl)
  subst target
  have hDeclMem : d ∈ p.decls.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hDecl)
  have hNameEq : d.name = fn :=
    beq_iff_eq.mp (Array.find?_some (p := fun decl : LCNF.Decl .impure => decl.name == fn) hDecl)
  have hKsArity : ks.size = arity :=
    (FirTalos.Concrete.declarationParameterKinds?_size_of_some hParams).trans hTargetArity
  have hFlatToSingle :
      (∃ branch,
        ([.localGet closureId, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
          p.decls.toList.flatMap
            (compileClosureCandidatesForTarget p declId closureId resultKind
              argumentCode argumentKinds)) ↔
        (∃ branch,
          ([.localGet closureId, .call (.runtime (.closureMatches d.name ks.size caps.size))], branch) ∈
            compileClosureCandidatesForTarget p declId closureId resultKind
              argumentCode argumentKinds d) := by
    rw [hNameEq, hKsArity]
    constructor
    · rintro ⟨branch, hMem⟩
      obtain ⟨target', hTarget'Mem, hRowMem⟩ := List.mem_flatMap.mp hMem
      obtain ⟨_, _, _, _, _, hRowMatcher⟩ := closureCandidateRow_matcher_of_mem_target hRowMem
      have hTarget'Name : target'.name = fn := matcher_name_eq_of_eq hRowMatcher.symm
      have hEqDecl : target' = d :=
        eq_of_pairwise_name_ne hUnique hTarget'Mem hDeclMem (hTarget'Name.trans hNameEq.symm)
      subst hEqDecl
      exact ⟨branch, hRowMem⟩
    · rintro ⟨branch, hRowMem⟩
      exact ⟨branch, List.mem_flatMap.mpr ⟨d, hDeclMem, hRowMem⟩⟩
  rw [hFlatToSingle,
    exists_branch_mem_compileClosureCandidatesForTarget_iff p declId closureId resultKind
      argumentCode argumentKinds d ks caps.size hParams,
    hKsArity]
  constructor
  · rintro ⟨hNonempty, _, hLe, hCompat, hRes⟩
    exact ⟨hNonempty, hLe, hCompat, hRes⟩
  · rintro ⟨hNonempty, hLe, hCompat, hRes⟩
    exact ⟨hNonempty, hLt, hLe, hCompat, hRes⟩

/-- Exact necessary and sufficient hit criterion over the filtered `candidates p`
table for the `(fn, arity, caps.size)` matcher of a closure extracted by
`takeClosureApplication` under `p.NamesUnique` and
`ClosureHeap (ClosureOrigin p (targets p))`. -/
theorem exists_branch_mem_candidates_iff_of_takeClosure
    {p : ImpureProgram} {rt rt' : RuntimeState} {loc : Location}
    {fn : Name} {arity : Nat} {caps : Array Value}
    {d : LCNF.Decl .impure} {ks : Array AbiKind}
    (hUnique : p.NamesUnique)
    (valid : ClosureHeap (ClosureOrigin p (targets p)) rt.heap)
    (take : takeClosureApplication rt loc = .ok (rt', fn, arity, caps))
    (hDecl : p.findDecl? fn = some d)
    (hParams : declarationParameterKinds? p d = some ks)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind) :
    (∃ branch,
      ([.localGet closureId, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
        (candidates p).toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds)) ↔
      argumentKinds.isEmpty = false ∧
      caps.size + argumentKinds.size ≤ arity ∧
      kindsLeanCompatible argumentKinds (ks.extract caps.size (caps.size + argumentKinds.size)) = true ∧
      (if caps.size + argumentKinds.size < arity then
        resultKind.isObjectLike = true
      else
        ∃ r, effectiveDeclarationResultKind? d = some r ∧
          r.leanCompatible resultKind = true) := by
  rw [exists_branch_mem_candidates_iff_allDecls_of_takeClosure valid take declId closureId
    resultKind argumentCode argumentKinds]
  exact exists_branch_mem_allDecls_iff_of_takeClosure hUnique valid take hDecl hParams
    declId closureId resultKind argumentCode argumentKinds

/-- End-to-end reachability corollary: along any `ExecSteps` path of a `WasmSupported`
program with `p.NamesUnique` under a `NoClosureInjection` host, any closure extracted
by `takeClosureApplication` satisfies the exact hit criterion equivalently over
`candidates p` and over `p.decls`. -/
theorem exists_branch_hit_of_execSteps_takeClosure
    {p : ImpureProgram} {impl : ExternalImpl} {entry : Name} {inputs : Array Value}
    {steps : Nat} {s : MachineState} {rt' : RuntimeState} {loc : Location}
    {fn : Name} {arity : Nat} {caps : Array Value}
    {d : LCNF.Decl .impure} {ks : Array AbiKind}
    (supported : WasmSupported p)
    (hUnique : p.NamesUnique)
    (host : impl.Implements NoClosureInjection)
    (enough : ∀ decl, p.findDecl? entry = some decl → decl.params.size ≤ inputs.size)
    (path : ExecSteps impl steps (initialState p entry inputs) s)
    (take : takeClosureApplication s.runtime loc = .ok (rt', fn, arity, caps))
    (hDecl : p.findDecl? fn = some d)
    (hParams : declarationParameterKinds? p d = some ks)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind) :
    ((∃ branch,
      ([.localGet closureId, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
        (candidates p).toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds)) ↔
      (∃ branch,
        ([.localGet closureId, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
          p.decls.toList.flatMap
            (compileClosureCandidatesForTarget p declId closureId resultKind
              argumentCode argumentKinds))) ∧
    ((∃ branch,
      ([.localGet closureId, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
        p.decls.toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds)) ↔
      argumentKinds.isEmpty = false ∧
      caps.size + argumentKinds.size ≤ arity ∧
      kindsLeanCompatible argumentKinds (ks.extract caps.size (caps.size + argumentKinds.size)) = true ∧
      (if caps.size + argumentKinds.size < arity then
        resultKind.isObjectLike = true
      else
        ∃ r, effectiveDeclarationResultKind? d = some r ∧
          r.leanCompatible resultKind = true)) := by
  have hOrigin := stateOrigin_targets_of_execSteps supported host enough path
  exact ⟨
    exists_branch_mem_candidates_iff_allDecls_of_takeClosure hOrigin.heap take
      declId closureId resultKind argumentCode argumentKinds,
    exists_branch_mem_allDecls_iff_of_takeClosure hUnique hOrigin.heap take hDecl hParams
      declId closureId resultKind argumentCode argumentKinds⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
