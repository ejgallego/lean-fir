import FirTalos.Binary.ResetReuseOpsPlaced
import FirTalos.Binary.RuntimeOperations

/-!
# Binary linker operations for `.reset`, `.reuse`, `.usizeProj`, and `.usizeSet`

Closes all four unemitted non-closure core runtime operations in the binary
linker proof cone:
- `RuntimeOp.reset objectFields`
- `RuntimeOp.reuse info updateHeader fields result`
- `RuntimeOp.usizeProj index`
- `RuntimeOp.usizeSet index`

matching both the polymorphic and concrete `HostedStoreRel` interfaces of
`RuntimeOperations.lean` and extending the 15-op `AllocOpsPlaced` 3-clause
`MeetsContract` theorems to 19 runtime operations (20/23 alongside `cacheSet`,
leaving only the 3 closure operations).

## Architectural summary
- In `Fir/LeanIR/Spec/Step.lean`, raw `.reset` and `.reuse` have already been
  expanded to `isShared`/`del`/`oset`/`uset`/`sset`/`setTag`, so `Spec.evalLet`
  rejects raw `.reset`/`.reuse` with `.invalid`.
- In `Fir/Wasm/Emit/ResidentLinker.lean`, no `ResidentLinker.Step` emits,
  installs, or rewrites `.reset`, `.reuse`, `.usizeProj`, or `.usizeSet`
  (`ResetReuseOpsPlaced.unemittedCore_touches_false`), and
  `ConcreteResolver.reuseStep?` returns `none` for all four.
- Therefore, in any closed linked binary (`out.imports = #[]`), the linker's
  substitution map satisfies `c (.runtime op) = [.call (.runtime op)]`, which
  cannot adapt in a closed module. Consequently:
  - `(Linker.table before out c ρ).code j l q` is provably empty at every
    `.reset`, `.reuse`, `.usizeProj`, and `.usizeSet` import slot
    (`unemittedCore_code_impossible`), even if an unreachable (dead-pruned)
    source declaration introduced that import in `art.source`;
  - `Linking.Operation` for all four operations holds unconditionally over
    both arbitrary polymorphic `(R, view, full, ends)` and the concrete
    `HostedStoreRel` + `CallGuard.strict.wrap` host surface of
    `RuntimeOperations.lean`.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.ExecSteps
open FirTalos.Resident.Reuse FirTalos.GenericTargetMachine
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare reference)

/-! ## 1. Host-resolution specialization (`reusingFn?` and `CallGuard.strict`) -/

/-- `reusingFn?` on `.reset objectFields` selects the concrete `resetFn`. -/
@[simp] theorem reusingFn?_reset (objectFields : Nat) :
    reusingFn? (.reset objectFields) = some (resetFn objectFields) := rfl

/-- `reusingFn?` on `.reuse info updateHeader fields result` selects the
concrete `reuseFn`. -/
@[simp] theorem reusingFn?_reuse (info : LCNF.CtorInfo) (updateHeader : Bool)
    (fields : Array AbiKind) (result : AbiKind) :
    reusingFn? (.reuse info updateHeader fields result) =
      some (reuseFn info updateHeader fields result) := rfl

/-- `reusingFn?` on `.usizeProj index` selects the concrete `usizeProjFn`. -/
@[simp] theorem reusingFn?_usizeProj (index : Nat) :
    reusingFn? (.usizeProj index) = some (usizeProjFn index) := rfl

/-- `reusingFn?` on `.usizeSet index` selects the concrete `usizeSetFn`. -/
@[simp] theorem reusingFn?_usizeSet (index : Nat) :
    reusingFn? (.usizeSet index) = some (usizeSetFn index) := rfl

/-- Extract the exact strict-guarded `resetFn` host function at runtime import
slot `l`. -/
theorem host_reset_at_strict {hosted : HostedArtifact}
    {hosts : FirTalos.Concrete.ResolvedHosts} {l objectFields : Nat}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.reset objectFields)) :
    hosts.env.funcs[l]? = some (CallGuard.strict.wrap (.reset objectFields) (resetFn objectFields)) ∧
      imp.params.length = 1 ∧
      imp.results.length = 1 := by
  obtain ⟨hf, hReuse, hHost, hParams, hResults, _⟩ :=
    host_runtime_at_strict resolved hImp hSrc hKey
  rw [reusingFn?_reset] at hReuse
  cases Option.some.inj hReuse
  exact ⟨hHost, by simpa [RuntimeOp.signature] using hParams,
    by simpa [RuntimeOp.signature] using hResults⟩

/-- Extract the exact strict-guarded `reuseFn` host function at runtime import
slot `l`. -/
theorem host_reuse_at_strict {hosted : HostedArtifact}
    {hosts : FirTalos.Concrete.ResolvedHosts} {l : Nat}
    {info : LCNF.CtorInfo} {updateHeader : Bool}
    {fields : Array AbiKind} {result : AbiKind}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.reuse info updateHeader fields result)) :
    hosts.env.funcs[l]? =
        some (CallGuard.strict.wrap (.reuse info updateHeader fields result)
          (reuseFn info updateHeader fields result)) ∧
      imp.params.length = 1 + fields.size ∧
      imp.results.length = 1 := by
  obtain ⟨hf, hReuse, hHost, hParams, hResults, _⟩ :=
    host_runtime_at_strict resolved hImp hSrc hKey
  rw [reusingFn?_reuse] at hReuse
  cases Option.some.inj hReuse
  exact ⟨hHost, by simpa [RuntimeOp.signature, Nat.add_comm] using hParams,
    by simpa [RuntimeOp.signature] using hResults⟩

/-- Extract the exact strict-guarded `usizeProjFn` host function at runtime
import slot `l`. -/
theorem host_usizeProj_at_strict {hosted : HostedArtifact}
    {hosts : FirTalos.Concrete.ResolvedHosts} {l index : Nat}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.usizeProj index)) :
    hosts.env.funcs[l]? = some (CallGuard.strict.wrap (.usizeProj index) (usizeProjFn index)) ∧
      imp.params.length = 1 ∧
      imp.results.length = 1 := by
  obtain ⟨hf, hReuse, hHost, hParams, hResults, _⟩ :=
    host_runtime_at_strict resolved hImp hSrc hKey
  rw [reusingFn?_usizeProj] at hReuse
  cases Option.some.inj hReuse
  exact ⟨hHost, by simpa [RuntimeOp.signature] using hParams,
    by simpa [RuntimeOp.signature] using hResults⟩

/-- Extract the exact strict-guarded `usizeSetFn` host function at runtime
import slot `l`. -/
theorem host_usizeSet_at_strict {hosted : HostedArtifact}
    {hosts : FirTalos.Concrete.ResolvedHosts} {l index : Nat}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.usizeSet index)) :
    hosts.env.funcs[l]? = some (CallGuard.strict.wrap (.usizeSet index) (usizeSetFn index)) ∧
      imp.params.length = 2 ∧
      imp.results.length = 0 := by
  obtain ⟨hf, hReuse, hHost, hParams, hResults, _⟩ :=
    host_runtime_at_strict resolved hImp hSrc hKey
  rw [reusingFn?_usizeSet] at hReuse
  cases Option.some.inj hReuse
  exact ⟨hHost, by simpa [RuntimeOp.signature] using hParams,
    by simpa [RuntimeOp.signature] using hResults⟩

/-! ## 2. Polymorphic `Linking.Operation` closure for `.reset`, `.reuse`, `.usizeProj`, and `.usizeSet` -/

/-- Polymorphic `Linking.Operation` for any `IsUnemittedCoreOp` operation
(`.reset`, `.reuse`, `.usizeProj`, `.usizeSet`) in a closed linked module. -/
theorem operation_unemittedCore_poly
    {H V : Type} {m n : Wasm.Module} {env : Wasm.HostEnv H}
    {R : Wasm.Store H → Wasm.Store Unit → Prop}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {ends : Wasm.Store H → Prop}
    {before out : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat}
    {op : RuntimeOp} {j l : Nat} {z : Shape} {q : Wasm.Program}
    (closed : out.imports = #[])
    (resolved : Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ)
    (hOp : IsUnemittedCoreOp op)
    (target : FirTalos.callIndex? before (.runtime op) = some l)
    (hit : (Linker.table before out c ρ).code j l q) :
    Operation m n env R view full ends z l q :=
  (unemittedCore_code_impossible closed resolved hOp target hit).elim

/-- Polymorphic `Linking.Operation` for `RuntimeOp.usizeProj index`. -/
theorem operation_usizeProj_poly
    {H V : Type} {m n : Wasm.Module} {env : Wasm.HostEnv H}
    {R : Wasm.Store H → Wasm.Store Unit → Prop}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {ends : Wasm.Store H → Prop}
    {before out : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat}
    {index j l : Nat} {z : Shape} {q : Wasm.Program}
    (closed : out.imports = #[])
    (resolved : Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ)
    (target : FirTalos.callIndex? before (.runtime (.usizeProj index)) = some l)
    (hit : (Linker.table before out c ρ).code j l q) :
    Operation m n env R view full ends z l q :=
  operation_unemittedCore_poly closed resolved (.inr (.inl ⟨index, rfl⟩)) target hit

/-- Polymorphic `Linking.Operation` for `RuntimeOp.usizeSet index`. -/
theorem operation_usizeSet_poly
    {H V : Type} {m n : Wasm.Module} {env : Wasm.HostEnv H}
    {R : Wasm.Store H → Wasm.Store Unit → Prop}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {ends : Wasm.Store H → Prop}
    {before out : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat}
    {index j l : Nat} {z : Shape} {q : Wasm.Program}
    (closed : out.imports = #[])
    (resolved : Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ)
    (target : FirTalos.callIndex? before (.runtime (.usizeSet index)) = some l)
    (hit : (Linker.table before out c ρ).code j l q) :
    Operation m n env R view full ends z l q :=
  operation_unemittedCore_poly closed resolved (.inr (.inr ⟨index, rfl⟩)) target hit

/-- Compiled-artifact polymorphic `Linking.Operation` for any
`IsUnemittedCoreOp` (`.reset`, `.reuse`, `.usizeProj`, `.usizeSet`). -/
theorem operation_unemittedCore_of_compiled
    {H V : Type} {m n : Wasm.Module} {env : Wasm.HostEnv H}
    {R : Wasm.Store H → Wasm.Store Unit → Prop}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {ends : Wasm.Store H → Prop}
    {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {srcImp : Fir.Wasm.Import}
    {c : Linker.Code} {ρ : Nat → Nat} {op : RuntimeOp}
    {j l : Nat} {z : Shape} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (resolved : Resolved UnemittedCoreMaker IsUnemittedCoreOp art.linked c ρ)
    (hOp : IsUnemittedCoreOp op)
    (found : art.source.imports[l]? = some srcImp)
    (key : srcImp.key = .runtime op)
    (hit : (Linker.table (prepare art.source) art.linked c ρ).code j l q) :
    Operation m n env R view full ends z l q :=
  (unemittedCore_compiled_code_impossible compiled resolved hOp found key hit).elim

/-- Polymorphic `Linking.Operation` for any `IsResetReuse` operation in a
closed linked module (`out.imports = #[]`). Holds for every store relation `R`,
view `view`, exhaustion predicate `full`/`ends`, and host environment `env`,
because no `ResidentLinker` step rewrites `.reset`/`.reuse` and the unchanged
runtime call cannot survive in a closed linking table. -/
theorem operation_resetReuse_poly
    {H V : Type} {m n : Wasm.Module} {env : Wasm.HostEnv H}
    {R : Wasm.Store H → Wasm.Store Unit → Prop}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {ends : Wasm.Store H → Prop}
    {before out : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat}
    {op : RuntimeOp} {j l : Nat} {z : Shape} {q : Wasm.Program}
    (closed : out.imports = #[])
    (resolved : Resolved ResetReuseMaker IsResetReuse out c ρ)
    (hOp : IsResetReuse op)
    (target : FirTalos.callIndex? before (.runtime op) = some l)
    (hit : (Linker.table before out c ρ).code j l q) :
    Operation m n env R view full ends z l q :=
  (resetReuse_code_impossible closed resolved hOp target hit).elim

/-- Polymorphic `Linking.Operation` for `RuntimeOp.reset objectFields`. -/
theorem operation_reset_poly
    {H V : Type} {m n : Wasm.Module} {env : Wasm.HostEnv H}
    {R : Wasm.Store H → Wasm.Store Unit → Prop}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {ends : Wasm.Store H → Prop}
    {before out : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat}
    {objectFields j l : Nat} {z : Shape} {q : Wasm.Program}
    (closed : out.imports = #[])
    (resolved : Resolved ResetReuseMaker IsResetReuse out c ρ)
    (target : FirTalos.callIndex? before (.runtime (.reset objectFields)) = some l)
    (hit : (Linker.table before out c ρ).code j l q) :
    Operation m n env R view full ends z l q :=
  operation_resetReuse_poly closed resolved (.inl ⟨objectFields, rfl⟩) target hit

/-- Polymorphic `Linking.Operation` for
`RuntimeOp.reuse info updateHeader fields result`. -/
theorem operation_reuse_poly
    {H V : Type} {m n : Wasm.Module} {env : Wasm.HostEnv H}
    {R : Wasm.Store H → Wasm.Store Unit → Prop}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {ends : Wasm.Store H → Prop}
    {before out : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat}
    {info : LCNF.CtorInfo} {updateHeader : Bool}
    {fields : Array AbiKind} {result : AbiKind}
    {j l : Nat} {z : Shape} {q : Wasm.Program}
    (closed : out.imports = #[])
    (resolved : Resolved ResetReuseMaker IsResetReuse out c ρ)
    (target : FirTalos.callIndex? before
      (.runtime (.reuse info updateHeader fields result)) = some l)
    (hit : (Linker.table before out c ρ).code j l q) :
    Operation m n env R view full ends z l q :=
  operation_resetReuse_poly closed resolved
    (.inr ⟨info, updateHeader, fields, result, rfl⟩) target hit

/-- Compiled-artifact polymorphic `Linking.Operation` for `.reset` and `.reuse`,
ready to plug into `RuntimeOperations.operations_of_core_poly`. -/
theorem operation_resetReuse_of_compiled
    {H V : Type} {m n : Wasm.Module} {env : Wasm.HostEnv H}
    {R : Wasm.Store H → Wasm.Store Unit → Prop}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {ends : Wasm.Store H → Prop}
    {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {srcImp : Fir.Wasm.Import}
    {c : Linker.Code} {ρ : Nat → Nat} {op : RuntimeOp}
    {j l : Nat} {z : Shape} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (resolved : Resolved ResetReuseMaker IsResetReuse art.linked c ρ)
    (hOp : IsResetReuse op)
    (found : art.source.imports[l]? = some srcImp)
    (key : srcImp.key = .runtime op)
    (hit : (Linker.table (prepare art.source) art.linked c ρ).code j l q) :
    Operation m n env R view full ends z l q :=
  (resetReuse_compiled_code_impossible compiled resolved hOp found key hit).elim

/-! ## 3. Concrete `HostedStoreRel` + `CallGuard.strict` specializations -/

/-- Concrete `HostedStoreRel` `Linking.Operation` for `.reset objectFields`
against `CallGuard.strict.wrap (.reset objectFields) (resetFn objectFields)`,
matching the exact signature of `RuntimeOperations.operation_of_coreOpSpec`. -/
theorem operation_reset_strict
    {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {code : Linker.Code} {ρ : Nat → Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle} {init : TargetInit}
    {g j l objectFields : Nat} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (_d : Decoded art.linked art.bytes rows decoded)
    (hSame : hosted.symbolic = art.source)
    (resolvedHosts : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (resolvedCode : Resolved ResetReuseMaker IsResetReuse art.linked code ρ)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.reset objectFields))
    (hit : (Linker.table (prepare art.source) art.linked code ρ).code j l q) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))
    hosts.env.funcs[l]? =
        some (CallGuard.strict.wrap (.reset objectFields) (resetFn objectFields)) ∧
      Operation m n hosts.env R (shows (observer n [] init)) (ReadableMarked n g)
        HostedExhausted z l q :=
  ⟨(host_reset_at_strict resolvedHosts hImp hSrc hKey).1,
   operation_resetReuse_of_compiled compiled resolvedCode (.inl ⟨objectFields, rfl⟩)
     (hSame ▸ hSrc) hKey hit⟩

/-- Concrete `HostedStoreRel` `Linking.Operation` for
`.reuse info updateHeader fields result` against
`CallGuard.strict.wrap (.reuse info updateHeader fields result)
  (reuseFn info updateHeader fields result)`,
matching the exact signature of `RuntimeOperations.operation_of_coreOpSpec`. -/
theorem operation_reuse_strict
    {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {code : Linker.Code} {ρ : Nat → Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle} {init : TargetInit}
    {g j l : Nat} {info : LCNF.CtorInfo} {updateHeader : Bool}
    {fields : Array AbiKind} {result : AbiKind} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (_d : Decoded art.linked art.bytes rows decoded)
    (hSame : hosted.symbolic = art.source)
    (resolvedHosts : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (resolvedCode : Resolved ResetReuseMaker IsResetReuse art.linked code ρ)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.reuse info updateHeader fields result))
    (hit : (Linker.table (prepare art.source) art.linked code ρ).code j l q) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))
    hosts.env.funcs[l]? =
        some (CallGuard.strict.wrap (.reuse info updateHeader fields result)
          (reuseFn info updateHeader fields result)) ∧
      Operation m n hosts.env R (shows (observer n [] init)) (ReadableMarked n g)
        HostedExhausted z l q :=
  ⟨(host_reuse_at_strict resolvedHosts hImp hSrc hKey).1,
   operation_resetReuse_of_compiled compiled resolvedCode
     (.inr ⟨info, updateHeader, fields, result, rfl⟩)
     (hSame ▸ hSrc) hKey hit⟩

/-- Concrete `HostedStoreRel` `Linking.Operation` for `.usizeProj index`
against `CallGuard.strict.wrap (.usizeProj index) (usizeProjFn index)`. -/
theorem operation_usizeProj_strict
    {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {code : Linker.Code} {ρ : Nat → Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle} {init : TargetInit}
    {g j l index : Nat} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (_d : Decoded art.linked art.bytes rows decoded)
    (hSame : hosted.symbolic = art.source)
    (resolvedHosts : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (resolvedCode : Resolved UnemittedCoreMaker IsUnemittedCoreOp art.linked code ρ)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.usizeProj index))
    (hit : (Linker.table (prepare art.source) art.linked code ρ).code j l q) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))
    hosts.env.funcs[l]? =
        some (CallGuard.strict.wrap (.usizeProj index) (usizeProjFn index)) ∧
      Operation m n hosts.env R (shows (observer n [] init)) (ReadableMarked n g)
        HostedExhausted z l q :=
  ⟨(host_usizeProj_at_strict resolvedHosts hImp hSrc hKey).1,
   operation_unemittedCore_of_compiled compiled resolvedCode (.inr (.inl ⟨index, rfl⟩))
     (hSame ▸ hSrc) hKey hit⟩

/-- Concrete `HostedStoreRel` `Linking.Operation` for `.usizeSet index`
against `CallGuard.strict.wrap (.usizeSet index) (usizeSetFn index)`. -/
theorem operation_usizeSet_strict
    {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {code : Linker.Code} {ρ : Nat → Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle} {init : TargetInit}
    {g j l index : Nat} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (_d : Decoded art.linked art.bytes rows decoded)
    (hSame : hosted.symbolic = art.source)
    (resolvedHosts : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (resolvedCode : Resolved UnemittedCoreMaker IsUnemittedCoreOp art.linked code ρ)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.usizeSet index))
    (hit : (Linker.table (prepare art.source) art.linked code ρ).code j l q) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))
    hosts.env.funcs[l]? =
        some (CallGuard.strict.wrap (.usizeSet index) (usizeSetFn index)) ∧
      Operation m n hosts.env R (shows (observer n [] init)) (ReadableMarked n g)
        HostedExhausted z l q :=
  ⟨(host_usizeSet_at_strict resolvedHosts hImp hSrc hKey).1,
   operation_unemittedCore_of_compiled compiled resolvedCode (.inr (.inr ⟨index, rfl⟩))
     (hSame ▸ hSrc) hKey hit⟩

/-! ## 4. Direct emitter-absence witnesses -/

/-- No `ResidentLinker.Step` touches `RuntimeOp.reset`. -/
theorem residentLinker_does_not_emit_reset (s : Fir.Wasm.Emit.ResidentLinker.Step)
    (objectFields : Nat) :
    touches s (.reset objectFields) = false :=
  resetReuse_touches_false s (.inl ⟨objectFields, rfl⟩)

/-- No `ResidentLinker.Step` touches `RuntimeOp.reuse`. -/
theorem residentLinker_does_not_emit_reuse (s : Fir.Wasm.Emit.ResidentLinker.Step)
    (info : LCNF.CtorInfo) (updateHeader : Bool)
    (fields : Array AbiKind) (result : AbiKind) :
    touches s (.reuse info updateHeader fields result) = false :=
  resetReuse_touches_false s (.inr ⟨info, updateHeader, fields, result, rfl⟩)

/-- No `ResidentLinker.Step` touches `RuntimeOp.usizeProj`. -/
theorem residentLinker_does_not_emit_usizeProj (s : Fir.Wasm.Emit.ResidentLinker.Step)
    (index : Nat) :
    touches s (.usizeProj index) = false :=
  unemittedCore_touches_false s (.inr (.inl ⟨index, rfl⟩))

/-- No `ResidentLinker.Step` touches `RuntimeOp.usizeSet`. -/
theorem residentLinker_does_not_emit_usizeSet (s : Fir.Wasm.Emit.ResidentLinker.Step)
    (index : Nat) :
    touches s (.usizeSet index) = false :=
  unemittedCore_touches_false s (.inr (.inr ⟨index, rfl⟩))

/-! ## 5. End-to-end 3-clause `MeetsContract` extending `AllocOpsPlaced` with `.reset`/`.reuse` -/

section EndToEndContract

open Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentAllocator (setFrontierName)
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementFunction)
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.RuntimeDecrementBridge
open FirTalos.DecrementPass
open FirTalos.HostedTrace
open FirTalos.Linker (Falls Layout)
open Headroom
open private availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker
open private rewrite operation from Fir.Wasm.Emit.BinaryNames

private theorem prepare_placed_ops_with_unemitted {m : Fir.Wasm.Module}
    (h : ∀ i ∈ m.imports,
      ∃ op, i.key = .runtime op ∧
        (NonAllocatingOps op ∨ AllocatingOps op ∨ IsUnemittedCoreOp op)) :
    ∀ i ∈ (prepare m).imports,
      ∃ op, i.key = .runtime op ∧
        (NonAllocatingOps op ∨ AllocatingOps op ∨ IsUnemittedCoreOp op) := by
  unfold prepare
  dsimp only
  split
  · exact h
  intro i mem
  simp only [rewrite] at mem
  obtain ⟨j, memJ, rfl⟩ := Array.mem_map.mp mem
  obtain ⟨op, key, one⟩ := h j memJ
  rw [key]
  refine ⟨_, rfl, ?_⟩
  rcases one with non | (direct | ⟨fn, ar, fixed, fields, result, rfl⟩) | unemitted
  · have fixed : ∀ ren, operation ren op = op := fun ren => nonAllocating_operation_fixed ren non
    rw [fixed]
    exact .inl non
  · right; left; left
    rcases direct with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first
      | exact .inl ⟨_, _, _, rfl⟩
      | exact .inr (.inl ⟨_, _, rfl⟩)
      | exact .inr (.inr ⟨_, _, rfl⟩)
  · exact .inr (.inl (.inr ⟨_, _, _, _, _, rfl⟩))
  · rcases unemitted with (⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact .inr (.inr (.inl (.inl ⟨_, rfl⟩)))
    · exact .inr (.inr (.inl (.inr ⟨_, _, _, _, rfl⟩)))
    · exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨_, rfl⟩)))

/-- Full 3-clause `MeetsContract binaryModel` for regular and simple-ground
entries whose source imports are drawn from all 15 core runtime operations plus
all 4 unemitted core ops (`.reset`, `.reuse`, `.usizeProj`, `.usizeSet` — 19
runtime operations total, closing 20/23 alongside `cacheSet`). -/
theorem binaryMeetsContract_regular_or_ground_placed_with_unemitted
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧
        (NonAllocatingOps op ∨ AllocatingOps op ∨ IsUnemittedCoreOp op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction f = f)
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround) :
    MeetsContract binaryModel artifact src tgt := by
  have ok := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have rt : RuntimeOnly artifact.artifact.source := fun i hi =>
    let ⟨op, hKey, _⟩ := ops i hi
    ⟨op, hKey⟩
  obtain ⟨dRep, hLinked⟩ := FirTalos.Linker.compiled_link ok
  obtain ⟨pMod, s, install, front, c, ρ, shape, non, alloc, unemittedRes, falls⟩ :=
    link_all_core_and_unemitted rfl (closed_before_allocator _ _) hLinked
  have rtPrep : RuntimeOnly (prepare artifact.artifact.source) :=
    FirTalos.Linker.prepare_runtimeOnly rt
  have ⟨_, _, _, rtP⟩ := FirTalos.Linker.installed_of_runtimeOnly rtPrep install
  have hUnchRef : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction
        (ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites (FirTalos.Linker.artifactFrontPolicy artifact.artifact entries).steps pMod) f) =
      ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites (FirTalos.Linker.artifactFrontPolicy artifact.artifact entries).steps pMod) f := by
    intro f memF
    rw [Binary.RuntimeDecrementBridge.refineFunctionLocals_eq_self_of_no_refinement _
      (Binary.RuntimeDecrementBridge.availableCallSiteRewrites_no_refinement_of_runtimeOnly rtP _)]
    exact unchanged f memF
  have hFalls : ∀ op, (∃ i ∈ (prepare artifact.artifact.source).imports, i.key = .runtime op) →
      Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
    rintro op ⟨imp, hImpMem, hKey⟩
    obtain ⟨op', hKey', placed⟩ := prepare_placed_ops_with_unemitted ops imp hImpMem
    rw [hKey] at hKey'
    cases hKey'
    exact falls op placed
  have layout : Layout (prepare artifact.artifact.source) artifact.artifact.linked c ρ :=
    FirTalos.Linker.layout_of_runtime_shape ok empty rt install front shape hUnchRef hFalls
  obtain ⟨rows, decoded, hDec⟩ := compileBinaryArtifact_decodes ok
  have installed : ∀ j l srcImp op q,
      (Linker.table (prepare artifact.artifact.source) artifact.artifact.linked c ρ).code j l q →
      artifact.artifact.source.imports[l]? = some srcImp → srcImp.key = .runtime op →
      CoreOpSpec artifact.artifact
        ((Linker.table (prepare artifact.artifact.source) artifact.artifact.linked c ρ).shape j)
        op q := by
    intro j l srcImp op q hit found key
    obtain ⟨op', key', one⟩ := ops srcImp (Array.mem_of_getElem? found)
    rw [key] at key'
    cases key'
    rcases one with plain | allocating | u
    · exact coreOpSpec_of_nonAllocating_hit hDec rt non hit found key plain
        (FirTalos.Linker.getTagCallersClean_of_compiled ok empty rt)
    · exact allocating_coreOpSpec ok alloc allocating found key hit
    · exact (unemittedCore_compiled_code_impossible ok unemittedRes u found key hit).elim
  rcases kind with regular | ground
  · exact binaryMeetsContract_regular_core artifact h accepted empty rt layout regular installed
  · exact binaryMeetsContract_simpleGround_core artifact h accepted empty rt layout ground installed

/-- Regular specialization of `binaryMeetsContract_regular_or_ground_placed_with_unemitted`. -/
theorem binaryMeetsContract_regular_placed_with_unemitted
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧
        (NonAllocatingOps op ∨ AllocatingOps op ∨ IsUnemittedCoreOp op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction f = f)
    (regular : (mod.metaOf entry).initClass = .regular) :
    MeetsContract binaryModel artifact src tgt :=
  binaryMeetsContract_regular_or_ground_placed_with_unemitted
    artifact h accepted empty ops unchanged (.inl regular)

/-- Full 3-clause `MeetsContract binaryModel` for regular and simple-ground
entries whose source imports are drawn from all 15 core runtime operations plus
`.reset` and `.reuse` (17 runtime operations total). -/
theorem binaryMeetsContract_regular_or_ground_placed_with_resetReuse
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op ∨ IsResetReuse op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction f = f)
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround) :
    MeetsContract binaryModel artifact src tgt :=
  binaryMeetsContract_regular_or_ground_placed_with_unemitted artifact h accepted empty
    (fun i hi =>
      let ⟨op, key, one⟩ := ops i hi
      ⟨op, key, one.imp_right (fun h => h.imp_right Or.inl)⟩)
    unchanged kind

/-- Regular specialization of `binaryMeetsContract_regular_or_ground_placed_with_resetReuse`. -/
theorem binaryMeetsContract_regular_placed_with_resetReuse
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op ∨ IsResetReuse op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction f = f)
    (regular : (mod.metaOf entry).initClass = .regular) :
    MeetsContract binaryModel artifact src tgt :=
  binaryMeetsContract_regular_or_ground_placed_with_resetReuse
    artifact h accepted empty ops unchanged (.inl regular)

private theorem rr_front_clean {m : Fir.Wasm.Module} {policy : ResidentLinker.Policy}
    {rewritten : Bool} (runtime : RuntimeOnly m)
    (sep : Renaming.Separate m (reference m)) (valid : Fir.Wasm.validateModule m = .ok ())
    (clean : Linker.GetTagCallersClean (prepare m)) :
    Linker.GetTagCallersClean (postBefore policy m rewritten) := by
  have base : Renaming.renMod (srcFrontBase policy m) (reference m) =
      srcFrontBase policy (prepare m) := by
    rw [Renaming.prepare_eq]
    unfold srcFrontBase
    split
    · exact (specializeCheckedDecrements_renMod runtime sep valid).symm
    · rfl
  have first : Linker.GetTagCallersClean (srcFrontBase policy (prepare m)) := by
    unfold srcFrontBase
    split
    · exact Linker.getTagCallersClean_afterSpecialize clean
    · exact clean
  unfold postBefore
  rw [base]
  cases rewritten
  · exact first
  · exact Linker.getTagCallersClean_afterTailCall first

private theorem rr_placed_front_falls_unemitted {m p : Fir.Wasm.Module}
    {policy : ResidentLinker.Policy} {code : Linker.Code}
    (rtP : RuntimeOnly p) (runtime : RuntimeOnly m)
    (sep : Renaming.Separate m (reference m)) (valid : Fir.Wasm.validateModule m = .ok ())
    (ops : ∀ i ∈ m.imports,
      ∃ op, i.key = .runtime op ∧
        (NonAllocatingOps op ∨ AllocatingOps op ∨ IsUnemittedCoreOp op))
    (falls : ∀ op, NonAllocatingOps op ∨ AllocatingOps op ∨ IsUnemittedCoreOp op →
      Falls (code (.runtime op)) ∧ code (.runtime op) ≠ []) :
    ∀ op, (∃ i ∈ (Linker.frontUserBase policy p (prepare m)).imports, i.key = .runtime op) →
      Falls (code (.runtime op)) ∧ code (.runtime op) ≠ [] := by
  have ok : Fir.Wasm.validateModule (prepare m) = .ok () := by
    rw [Renaming.prepare_eq]
    exact Renaming.valid_ren sep valid
  rw [frontUserBase_of_runtimeOnly rtP]
  rintro op ⟨i, mem, key⟩
  obtain ⟨j, old, key'⟩ := postSource_runtime_import_sub (policy := policy) (rewritten := false)
    (Linker.prepare_runtimeOnly runtime) ok mem key
  obtain ⟨op', eq, one⟩ := prepare_placed_ops_with_unemitted ops j old
  rw [key'] at eq
  cases eq
  exact falls op one

/-- Front-adjusted `ResidentOperationsAt` and `RoomOperationsAt` extending
`AllocOpsPlaced.placed_front_operations` with all 4 unemitted core operations
(`.reset`, `.reuse`, `.usizeProj`, `.usizeSet`). -/
theorem placed_front_operations_with_unemitted
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {policy : ResidentLinker.Policy} {code : Linker.Code} {ρ : Nat → Nat}
    {tgt : TargetOracle}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (empty : art.source.initializers = #[])
    (runtime : RuntimeOnly art.source)
    (ops : ∀ i ∈ art.source.imports, ∃ op, i.key = .runtime op ∧
      (NonAllocatingOps op ∨ AllocatingOps op ∨ IsUnemittedCoreOp op))
    (non : Resolved NonAllocatingRecycledMaker NonAllocatingOps art.linked code ρ)
    (alloc : Resolved (AllocatingMaker (prepare art.source)) AllocatingOps art.linked code ρ)
    (unemittedRes : Resolved UnemittedCoreMaker IsUnemittedCoreOp art.linked code ρ)
    (validBase : Fir.Wasm.validateModule (srcFrontBase policy art.source) = .ok ())
    (rewritten : Bool) (hosted : HostedArtifact) (hosts : FirTalos.Concrete.ResolvedHosts)
    (same : hosted.symbolic = postSource policy art.source rewritten)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (rows : List Wasm.Function) (decoded : Wasm.Module)
    (dec : Decoded art.linked art.bytes rows decoded) (init : TargetInit) :
    let before := postBefore policy art.source rewritten
    ResidentOperationsAt before art hosted code ρ rows hosts tgt init ∧
      RoomOperationsAt before art hosted code ρ rows hosts init := by
  intro before
  have valid := Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success
    (compileBinaryArtifact_source compiled)
  obtain ⟨low, hLow, _, sep⟩ := Renaming.compiled_separate compiled
  have eq : low = art.source := Except.ok.inj (hLow.symm.trans (compileBinaryArtifact_source compiled))
  subst low
  have clean : Linker.GetTagCallersClean before := rr_front_clean runtime sep valid
    (Linker.getTagCallersClean_of_compiled compiled empty runtime)
  have installed : ∀ j l srcImp op q,
      (Linker.table before art.linked code ρ).code j l q →
      hosted.symbolic.imports[l]? = some srcImp → srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table before art.linked code ρ).shape j) op q := by
    intro j l imp op q hit found key
    rw [same] at found
    obtain ⟨i, mem, old⟩ := postSource_runtime_import_sub runtime valid
      (Array.mem_of_getElem? found) key
    obtain ⟨op', eq, one⟩ := ops i mem
    rw [old] at eq
    cases eq
    have target := postBefore_runtime_import_index runtime sep valid validBase found key
    rcases one with plain | allocating | u
    · have fixed : Renaming.renOp (reference art.source) op = op :=
        nonAllocating_operation_fixed _ plain
      rw [fixed] at target
      exact coreOpSpec_of_nonAllocating_hit_at dec non hit target plain clean
    · exact allocating_coreOpSpec_at compiled alloc allocating target hit
    · rw [unemittedCore_operation_fixed (reference art.source) u] at target
      exact (unemittedCore_code_impossible dec.closed unemittedRes u target hit).elim
  have rt : RuntimeOnly hosted.symbolic := by rw [same]; exact postSource_runtimeOnly runtime
  have ok := valid_of_adapt hosted.adaptedFromSource
  have separate : Renaming.Separate hosted.symbolic (reference art.source) := by
    rw [same]
    exact postSource_separate runtime sep valid
  have metadata := postSource_metadata (policy := policy) (m := art.source) (rewritten := rewritten)
  rw [← same] at metadata
  have names := congrArg Array.toList metadata.1
  simp only [Array.toList_map] at names
  have exports := Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ compiled
  have setter : setFrontierName ∈ art.linked.exports := by
    rw [exports.2.2.1]
    simp [ResidentLinker.allocatorExports]
  exact ⟨residentOperationsAt_of_core dec rt resolved ok names metadata.2.1 metadata.2.2
      separate setter (compiled_ships compiled) installed,
    roomOperationsAt_of_core dec rt resolved ok names metadata.2.1 metadata.2.2
      separate setter (compiled_ships compiled) installed⟩

/-- Front-adjusted headroom and `MeetsContract` extending
`AllocOpsPlaced.binary_regular_placed_front` with `.reset`, `.reuse`,
`.usizeProj`, and `.usizeSet` (19 runtime operations total, no `unchanged`
checked-decrement premise). -/
theorem binary_regular_placed_front_with_unemitted
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧
        (NonAllocatingOps op ∨ AllocatingOps op ∨ IsUnemittedCoreOp op))
    (regular : (mod.metaOf entry).initClass = .regular) :
    let art := artifact.artifact
    let policy := Linker.artifactFrontPolicy art entries
    let srcBase := srcFrontBase policy art.source
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    (∃ aBase, FirTalos.adapt srcBase Fir.Wasm.Symbol.spelling = .ok aBase) →
    (∀ rewritten : Bool,
      ∃ a, FirTalos.adapt (postSource policy art.source rewritten) Fir.Wasm.Symbol.spelling = .ok a) →
    (policy.steps.contains .releases = true →
      ∀ (hostsSrc : FirTalos.Concrete.ResolvedHosts),
        resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hostsSrc →
        ∀ rows decoded, Decoded art.linked art.bytes rows decoded →
        ∀ input init, legal artifact.abi input → starts input init →
        ∀ blocks, RelatedStart (BinaryBlocks art blocks) artifact input init →
        let initial := binaryHostedInit art rows blocks init
        ∀ f w, h.artifact.symbolic.functions[h.exportSymbol.sourceIndex]? = some f →
          h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some w →
          TaggedKinds id h.artifact.symbolic h.artifact.adapted.wasmModule
            (returnMachine (readInstance h.artifact initial)
              (fun _ a => .goesWrong a.host.runtime.trace)
              h.artifact.adapted.wasmModule hostsSrc.env)
            (entryFrame (entryStore h.artifact initial (hostedServices.externals tgt)) w initial) f) →
    NoExhaustionWithinHeadroom artifact legal (RelatedStart (binaryHeapRel art))
      (binaryModel.FitsHeadroom art tgt mod entry) (binaryModel.Behaves tgt) ∧
    ((artifact.abi : HostedAbi).results ≠ [] → MeetsContract binaryModel artifact src tgt) := by
  intro art policy base legal starts adaptBase adaptPost tagged
  have ok := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have rt : RuntimeOnly artifact.artifact.source := fun i hi =>
    let ⟨op, hKey, _⟩ := ops i hi
    ⟨op, hKey⟩
  obtain ⟨dRep, hLinked⟩ := FirTalos.Linker.compiled_link ok
  obtain ⟨pMod, s, install, front, c, ρ, shape, non, alloc, unemittedRes, falls⟩ :=
    link_all_core_and_unemitted rfl (closed_before_allocator _ _) hLinked
  have rtPrep : RuntimeOnly (prepare artifact.artifact.source) :=
    FirTalos.Linker.prepare_runtimeOnly rt
  have ⟨_, _, _, rtP⟩ := FirTalos.Linker.installed_of_runtimeOnly rtPrep install
  have valid := Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success
    (compileBinaryArtifact_source ok)
  obtain ⟨low, hLow, _, sep⟩ := Renaming.compiled_separate ok
  have eq : low = art.source := Except.ok.inj (hLow.symm.trans (compileBinaryArtifact_source ok))
  subst low
  have hFalls := rr_placed_front_falls_unemitted (policy := policy) rtP rt sep valid ops falls
  obtain ⟨aBase, adapted⟩ := adaptBase
  have operations := placed_front_operations_with_unemitted (policy := policy) (tgt := tgt)
    ok empty rt ops non alloc unemittedRes (valid_of_adapt adapted)
  have room := runtime_headroom_front (src := src) (tgt := tgt)
    artifact h accepted empty rt install front shape hFalls regular
    ⟨aBase, adapted⟩ adaptPost tagged (by
      intro rewritten hosted hosts same _ resolved rows decoded dec input init _ _
      exact (operations rewritten hosted hosts same resolved rows decoded dec init).2)
  refine ⟨room, fun result => ⟨?_, room, binaryModel_validCutIsReal artifact src tgt⟩⟩
  refine binaryArtifactRefines_regular_runtime_front (src := src) (tgt := tgt)
    artifact h accepted empty rt install front shape hFalls regular result
    ⟨aBase, adapted⟩ adaptPost tagged ?_
  intro rewritten hosted hosts base' source' before same _ resolved rows decoded dec input init _ _
  exact (operations rewritten hosted hosts same resolved rows decoded dec init).1

/-- Front-adjusted `ResidentOperationsAt` and `RoomOperationsAt` extending
`AllocOpsPlaced.placed_front_operations` with `.reset` and `.reuse`. -/
theorem placed_front_operations_with_resetReuse
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {policy : ResidentLinker.Policy} {code : Linker.Code} {ρ : Nat → Nat}
    {tgt : TargetOracle}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (empty : art.source.initializers = #[])
    (runtime : RuntimeOnly art.source)
    (ops : ∀ i ∈ art.source.imports, ∃ op, i.key = .runtime op ∧
      (NonAllocatingOps op ∨ AllocatingOps op ∨ IsResetReuse op))
    (non : Resolved NonAllocatingRecycledMaker NonAllocatingOps art.linked code ρ)
    (alloc : Resolved (AllocatingMaker (prepare art.source)) AllocatingOps art.linked code ρ)
    (rrRes : Resolved ResetReuseMaker IsResetReuse art.linked code ρ)
    (validBase : Fir.Wasm.validateModule (srcFrontBase policy art.source) = .ok ())
    (rewritten : Bool) (hosted : HostedArtifact) (hosts : FirTalos.Concrete.ResolvedHosts)
    (same : hosted.symbolic = postSource policy art.source rewritten)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (rows : List Wasm.Function) (decoded : Wasm.Module)
    (dec : Decoded art.linked art.bytes rows decoded) (init : TargetInit) :
    let before := postBefore policy art.source rewritten
    ResidentOperationsAt before art hosted code ρ rows hosts tgt init ∧
      RoomOperationsAt before art hosted code ρ rows hosts init := by
  intro before
  have valid := Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success
    (compileBinaryArtifact_source compiled)
  obtain ⟨low, hLow, _, sep⟩ := Renaming.compiled_separate compiled
  have eq : low = art.source := Except.ok.inj (hLow.symm.trans (compileBinaryArtifact_source compiled))
  subst low
  have clean : Linker.GetTagCallersClean before := rr_front_clean runtime sep valid
    (Linker.getTagCallersClean_of_compiled compiled empty runtime)
  have installed : ∀ j l srcImp op q,
      (Linker.table before art.linked code ρ).code j l q →
      hosted.symbolic.imports[l]? = some srcImp → srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table before art.linked code ρ).shape j) op q := by
    intro j l imp op q hit found key
    rw [same] at found
    obtain ⟨i, mem, old⟩ := postSource_runtime_import_sub runtime valid
      (Array.mem_of_getElem? found) key
    obtain ⟨op', eq, one⟩ := ops i mem
    rw [old] at eq
    cases eq
    have target := postBefore_runtime_import_index runtime sep valid validBase found key
    rcases one with plain | allocating | rr
    · have fixed : Renaming.renOp (reference art.source) op = op :=
        nonAllocating_operation_fixed _ plain
      rw [fixed] at target
      exact coreOpSpec_of_nonAllocating_hit_at dec non hit target plain clean
    · exact allocating_coreOpSpec_at compiled alloc allocating target hit
    · rw [resetReuse_operation_fixed (reference art.source) rr] at target
      exact (resetReuse_code_impossible dec.closed rrRes rr target hit).elim
  have rt : RuntimeOnly hosted.symbolic := by rw [same]; exact postSource_runtimeOnly runtime
  have ok := valid_of_adapt hosted.adaptedFromSource
  have separate : Renaming.Separate hosted.symbolic (reference art.source) := by
    rw [same]
    exact postSource_separate runtime sep valid
  have metadata := postSource_metadata (policy := policy) (m := art.source) (rewritten := rewritten)
  rw [← same] at metadata
  have names := congrArg Array.toList metadata.1
  simp only [Array.toList_map] at names
  have exports := Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ compiled
  have setter : setFrontierName ∈ art.linked.exports := by
    rw [exports.2.2.1]
    simp [ResidentLinker.allocatorExports]
  exact ⟨residentOperationsAt_of_core dec rt resolved ok names metadata.2.1 metadata.2.2
      separate setter (compiled_ships compiled) installed,
    roomOperationsAt_of_core dec rt resolved ok names metadata.2.1 metadata.2.2
      separate setter (compiled_ships compiled) installed⟩

/-- Front-adjusted headroom and `MeetsContract` extending
`AllocOpsPlaced.binary_regular_placed_front` with `.reset` and `.reuse`
(no `unchanged` checked-decrement premise). -/
theorem binary_regular_placed_front_with_resetReuse
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op ∨ IsResetReuse op))
    (regular : (mod.metaOf entry).initClass = .regular) :
    let art := artifact.artifact
    let policy := Linker.artifactFrontPolicy art entries
    let srcBase := srcFrontBase policy art.source
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    (∃ aBase, FirTalos.adapt srcBase Fir.Wasm.Symbol.spelling = .ok aBase) →
    (∀ rewritten : Bool,
      ∃ a, FirTalos.adapt (postSource policy art.source rewritten) Fir.Wasm.Symbol.spelling = .ok a) →
    (policy.steps.contains .releases = true →
      ∀ (hostsSrc : FirTalos.Concrete.ResolvedHosts),
        resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hostsSrc →
        ∀ rows decoded, Decoded art.linked art.bytes rows decoded →
        ∀ input init, legal artifact.abi input → starts input init →
        ∀ blocks, RelatedStart (BinaryBlocks art blocks) artifact input init →
        let initial := binaryHostedInit art rows blocks init
        ∀ f w, h.artifact.symbolic.functions[h.exportSymbol.sourceIndex]? = some f →
          h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some w →
          TaggedKinds id h.artifact.symbolic h.artifact.adapted.wasmModule
            (returnMachine (readInstance h.artifact initial)
              (fun _ a => .goesWrong a.host.runtime.trace)
              h.artifact.adapted.wasmModule hostsSrc.env)
            (entryFrame (entryStore h.artifact initial (hostedServices.externals tgt)) w initial) f) →
    NoExhaustionWithinHeadroom artifact legal (RelatedStart (binaryHeapRel art))
      (binaryModel.FitsHeadroom art tgt mod entry) (binaryModel.Behaves tgt) ∧
    ((artifact.abi : HostedAbi).results ≠ [] → MeetsContract binaryModel artifact src tgt) :=
  binary_regular_placed_front_with_unemitted artifact h accepted empty
    (fun i hi =>
      let ⟨op, key, one⟩ := ops i hi
      ⟨op, key, one.imp_right (fun h => h.imp_right Or.inl)⟩)
    regular

end EndToEndContract

end FirTalos.Linking
