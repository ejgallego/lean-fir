import Fir.Compiler.LinkCoverage.PartialPlan

/-!
# Back through binary renaming and tail-call elimination

A successful plan needs each used target ID, each used descriptor ID and
every allocation size to be representable. Mapping names leaves the IDs
in place and does not change the captures.
-/

namespace Fir.Compiler.LinkCoverageGeneral.PartialRequirements
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal
open CoreCoverage TableLimit

private def Occurs (op : RuntimeOp) (code : List Instruction) : Prop :=
  ∃ (i : Instruction) (_ : i ∈ code), HasRuntimeOpInstr op i

private theorem occurs_cons {op : RuntimeOp} {i : Instruction} {rest : List Instruction} :
    Occurs op (i :: rest) ↔ HasRuntimeOpInstr op i ∨ Occurs op rest := by
  simp [Occurs, exists_prop]

private theorem renameCalls (r : Name → Name) (op : RuntimeOp) (code : List Instruction)
    (has : Occurs op code) : Occurs (bnOp r op) (bnInstrs r code) := by
  induction n : sizeOf code using Nat.strongRecOn generalizing code with
  | _ sz ih =>
    subst n
    cases code with
    | nil => simp [Occurs] at has
    | cons hd rest =>
      have tail : Occurs op rest → Occurs (bnOp r op) (bnInstrs r rest) :=
        fun h => ih _ (by simp +arith) rest h rfl
      rw [occurs_cons] at has
      cases hd with
      | call target =>
        cases target with
        | runtime value =>
          simp only [bnInstrs, occurs_cons, HasRuntimeOpInstr] at has ⊢
          exact has.imp (congrArg (bnOp r)) tail
        | declaration =>
          simp only [bnInstrs, occurs_cons, HasRuntimeOpInstr, false_or] at has ⊢
          exact tail has
      | block _ inner | loop _ inner =>
        simp only [bnInstrs, occurs_cons] at *
        refine has.imp ?_ tail
        intro seen
        rw [HasRuntimeOpInstr] at seen ⊢
        exact ih _ (by simp +arith) inner seen rfl
      | ifElse yes no =>
        simp only [bnInstrs, occurs_cons] at *
        refine has.imp ?_ tail
        intro seen
        rw [HasRuntimeOpInstr] at seen ⊢
        exact seen.imp (fun h => ih _ (by simp +arith) yes h rfl)
          (fun h => ih _ (by simp +arith) no h rfl)
      | _ =>
        simp only [bnInstrs, occurs_cons, HasRuntimeOpInstr, false_or] at has ⊢
        exact tail has

private theorem renameUsed {m : Fir.Wasm.Module} {op : RuntimeOp}
    (mem : op ∈ collectRuntimeOps m.functions) (r : Name → Name) :
    bnOp r op ∈ collectRuntimeOps (bnRew m r).functions := by
  obtain ⟨f,hf,i,hi,seen⟩ :=
    ((collectRuntimeOps_nodup_and_mem m.functions).2 _).mp (Array.mem_toList_iff.mpr mem)
  apply Array.mem_toList_iff.mp
  apply ((collectRuntimeOps_nodup_and_mem _).2 _).mpr
  rw [bnRew]
  simp only [Array.toList_map]
  obtain ⟨j,hj,h⟩ := renameCalls r op f.body ⟨i,hi,seen⟩
  exact ⟨_,List.mem_map_of_mem hf,j,hj,h⟩

private theorem noPrefix {m : Fir.Wasm.Module} (plain : Plain m) : Plain (BinaryNames.prepare m) := by
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact plain
  · constructor
    · apply Bool.eq_false_iff.mpr
      intro h
      rw [bnRew, Array.contains_iff_mem, Array.mem_map] at h
      obtain ⟨o,mem,eq⟩ := h
      cases o <;> cases eq
      exact Bool.false_ne_true (plain.noTag.symm.trans (Array.contains_eq_true_of_mem mem))
    · apply Bool.eq_false_iff.mpr
      intro h
      rw [bnRew, Array.contains_iff_mem, Array.mem_map] at h
      obtain ⟨o,mem,eq⟩ := h
      cases o <;> cases eq
      exact Bool.false_ne_true (plain.noShared.symm.trans (Array.contains_eq_true_of_mem mem))

private theorem ready_of_prepared {m : Fir.Wasm.Module}
    (calls : ∀ name arity fixed fields k,
      RuntimeOp.partialApply name arity fixed fields k ∈ m.runtimeOperations →
      RuntimeOp.partialApply name arity fixed fields k ∈ collectRuntimeOps m.functions)
    (dispatch : m.closureDispatch = collectClosureDispatch m.runtimeOperations)
    (chk : CheckedTables (BinaryNames.prepare m)) : Ready m := by
  intro name arity fixed fields k mem
  have reached : RuntimeOp.partialApply name arity fixed fields k ∈ collectRuntimeOps m.functions :=
    calls name arity fixed fields k mem
  unfold BinaryNames.prepare at chk
  dsimp only at chk
  split at chk
  · exact chk.ready _ _ _ _ _ reached
  · have use : ∀ r : Name → Name, CheckedTables (bnRew m r) →
        Required m.closureDispatch m.closureDescriptors name arity fields := by
      intro r good
      have image : RuntimeOp.partialApply (r name) arity fixed fields k ∈
          (inventory (bnRew m r)).runtimeOperations := renameUsed reached r
      have req := good.ready _ _ _ _ _ image
      refine ⟨?_,req.arityFits,req.descriptor,req.allocation⟩
      have present : name ∈ m.closureDispatch := by
        rw [dispatch]
        exact (CoreCoverage.dispatchSpec _).2 _ mem _ rfl
      obtain ⟨j,hj,atName⟩ := Array.mem_iff_getElem.mp present
      have uniq : m.closureDispatch.toList.Nodup := by
        rw [dispatch]
        exact (CoreCoverage.dispatchSpec _).1
      refine ⟨j,by rw [← atName,index_get uniq hj],?_⟩
      have small : j < (bnRew m r).closureDispatch.size := by simpa [bnRew] using hj
      exact req.target.bound good.dispatch small (by simp [inventory,bnRew,atName])
    exact use _ chk

variable {m : Spec.Module} {entry : Name} {entries : Array Name} {raw src : Fir.Wasm.Module}

theorem source (acc : Accepted m entry) (sup : WasmSupported m.program)
    (low : Fir.Wasm.lower m.program = .ok raw)
    (tail : lowerWithTailCalls m.program = .ok src)
    (chk : CheckedTables (BinaryNames.prepare src)) : Ready raw := by
  have valid := validateModule_ok_of_lower sup (Coverage.accepted_program_names_unique acc) low
  rw [Coverage.lowerWithTailCalls_eq_of_valid low valid] at tail
  cases tail
  refine ready_of_prepared
    (m := {raw with functions := raw.functions.map (fun f => (TailCall.rewriteFunction f).1)}) ?_ ?_ chk
  · intro name arity fixed fields k hMem
    dsimp only
    rw [TailCall.collectRuntimeOps_rewriteFunctions]
    obtain ⟨declared, _, _, _, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
    change RuntimeOp.partialApply name arity fixed fields k ∈
      Fir.Wasm.addDeclaredCacheOps (cachedDeclarationNames m.program) declared
        (collectRuntimeOps (declared ++ applyFunctions m.program m.program.decls declared)) at hMem
    rcases Fir.Wasm.mem_addDeclaredCacheOps_iff.mp hMem with hOld | ⟨_, _, _, _, _, _, _, hEq⟩
    · exact hOld
    · cases hEq
  · obtain ⟨_,_,_,_,_,_,rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
    rfl

/-- Any violating partial application in a policy without the tag or
sharing rewrites forces a resident linker error before byte encoding. -/
theorem failure {Export Abi : Type} {lookup : ByteArray → Name → Option (Export × Abi)}
    (acc : Accepted m entry) (sup : (binaryBackend lookup).Supported m.program entries)
    (noPanic : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → Spec.isPanicCore d.name attr = false)
    (low : Fir.Wasm.lower m.program = .ok raw) (plain : Plain raw) (bad : ¬ Ready raw) :
    LinkFailure m.program entries := by
  obtain ⟨r,s,base,_,hr,tail,inst,_⟩ :=
    installFunctions_and_route_ok_of_accepted acc sup.1 sup.2 noPanic
      (noErasedCachedCalls_of_wasmSupported sup.1.1 (Coverage.accepted_program_names_unique acc))
      (directErasedJumpsProgram_of_wasmSupported sup.1.1)
      (noApplyNameCollision_of_wasmSupported sup.1.1)
  have valid := validateModule_ok_of_lower sup.1.1 (Coverage.accepted_program_names_unique acc) low
  have rewritten := Except.ok.inj (tail.symm.trans (Coverage.lowerWithTailCalls_eq_of_valid low valid))
  apply reject tail inst (noPrefix ?_)
  · exact fun chk => bad (source acc sup.1.1 low tail chk)
  · rw [rewritten]
    exact ⟨plain.noTag, plain.noShared⟩

end Fir.Compiler.LinkCoverageGeneral.PartialRequirements
