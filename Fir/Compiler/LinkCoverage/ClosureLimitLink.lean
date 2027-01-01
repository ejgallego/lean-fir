import Fir.Compiler.LinkCoverage.PartialRows
import Fir.Compiler.LinkCoverage.ClosureLimit

/-!
# An oversized closure row fails before encoding

Calling the unary closure generates a partial allocation for an unrelated
declaration. Once that row needs 2^32 bytes, there can be no successful
first plan. This conclusion holds for every larger arity as well.
-/

namespace Fir.Compiler.LinkCoverageGeneral.ClosureLimit
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal
open CoreCoverage PartialRequirements

open Lean Elab Command in
local elab "cl_priv " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

cl_priv Fir.Compiler.LinkCoverage.ClosureLimit Fir.Compiler.LinkCoverageGeneral.ClosureLimit.declared as siteLower
cl_priv Fir.Compiler.LinkCoverage.ClosureLimit Fir.Compiler.LinkCoverageGeneral.ClosureLimit.supportedWide as wideSupported
cl_priv Fir.Compiler.LinkCoverage.ClosureLimit Fir.Compiler.LinkCoverageGeneral.ClosureLimit.fn as siteFn
cl_priv Fir.Compiler.LinkCoverage.ClosureLimit Fir.Compiler.LinkCoverageGeneral.ClosureLimit.dispatch as siteDispatch

variable {n : Nat} {raw : Fir.Wasm.Module}

private theorem onlyClosures (low : Fir.Wasm.lower (program n) = .ok raw) :
    ∀ f ∈ raw.functions, InstrsOps ClosureOp f.body := by
  obtain ⟨_,_,rows,_,_,_,eq⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
  intro fn mem
  rw [eq] at mem
  simp only [loweredModule, Array.mem_append] at mem
  rcases mem with old | added
  · obtain ⟨d,hd,compiled⟩ := Coverage.filterMapM_source_of_mem rows old
    simp only [program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · dsimp only [Option.map] at compiled
      rw [siteLower] at compiled
      cases compiled
      simp only [siteFn, siteDispatch, opsAppend]
      exact ⟨⟨trivial,trivial,trivial⟩,⟨⟨siteCalls _ _ _ _,trivial,trivial⟩,trivial,trivial,trivial⟩⟩
    · obtain ⟨_,_,_,_,_,_,body⟩ := declaration
        (c := .unreach LCNF.ImpureType.object) rfl (wideSupported n) compiled
      rw [compileCode_unreach] at body
      rw [← Except.ok.inj body]
      exact ⟨trivial,trivial⟩
  · obtain ⟨k,rfl⟩ := mem_applyFunctions added
    exact applyCalls _ _ _

private theorem quiet (low : Fir.Wasm.lower (program n) = .ok raw) : Plain raw := by
  have all := (CoreCoverage.collected _ (onlyClosures low)).1
  apply Plain.of_ops
  intro op mem
  obtain ⟨declared, _, _, _, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
  change op ∈ Fir.Wasm.addDeclaredCacheOps (cachedDeclarationNames (program n)) declared
    (collectRuntimeOps (declared ++ applyFunctions (program n) (program n).decls declared)) at mem
  rcases Fir.Wasm.mem_addDeclaredCacheOps_iff.mp mem with hOld | ⟨_, _, _, _, _, _, _, rfl⟩
  · have valid := all op hOld
    constructor <;> intro eq <;> subst op <;> cases valid
  · constructor <;> intro eq <;> cases eq

private def unused (_ : ByteArray) (_ : Name) : Option (Unit × Unit) := none

theorem compile_overflow (over : firstOverflow < n) :
    LinkFailure (program n) entries := by
  obtain ⟨acc,sup⟩ := admission unused n (Nat.le_trans (by decide : 65536 ≤ firstOverflow) (Nat.le_of_lt over))
  obtain ⟨raw,low⟩ := lower_ok_of_validated sup.1.1
  refine PartialRequirements.failure (m := source n) (lookup := unused) acc sup ?_ low
    (quiet low) ?_
  · intro d hd attr ext
    change d ∈ (program n).decls at hd
    simp only [program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> cases ext
  · intro ready
    have size : firstOverflow - 1 + 1 = firstOverflow := by decide
    have hit := allocations (n := n) (fixed := firstOverflow-1) low (by rw [size]; exact over)
    have fit := (ready _ _ _ _ _ hit).allocation
    rw [Array.size_replicate,size] at fit
    exact allocation_limit.2 fit

theorem admitted_failure {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi))
    (over : firstOverflow < n) :
    Accepted (source n) `site ∧ (binaryBackend lookup).Supported (program n) entries ∧
    ∃ e : Source.CompileError,
      compileBinaryArtifact (program n) entries = .error (binaryReportError (ResidentPanicReport.Error.linker e)) ∧
      (binaryBackend lookup).compile (program n) entries =
        .error (binaryReportError (ResidentPanicReport.Error.linker e)) := by
  obtain ⟨acc,sup⟩ := admission lookup n (Nat.le_trans (by decide : 65536 ≤ firstOverflow) (Nat.le_of_lt over))
  exact ⟨acc,sup,(compile_overflow over).both lookup⟩

end Fir.Compiler.LinkCoverageGeneral.ClosureLimit
