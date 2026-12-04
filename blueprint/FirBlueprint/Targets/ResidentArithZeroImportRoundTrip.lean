import FirBlueprint.Targets.BinaryRoundTrip
import FirBlueprint.Targets.ResidentArithZeroImportHost
import FirBlueprint.Targets.ResidentArithZeroImportLink

open Fir.Wasm Fir.Wasm.Emit
open FirBlueprint.Targets.BinaryRoundTrip FirBlueprint.Targets.WasmBinaryDecoder

namespace FirBlueprint.Targets.ResidentArithZeroImport

/-- Identify a physical row before the adapter or encoder adds a terminal
marker. The two markers need not agree. -/
def BodyRow (source : Fir.Wasm.Module) (adapted : Wasm.Module)
    (dst : Nat) (expected : Wasm.Function) : Prop :=
  ∃ (fn : Fir.Wasm.Function) (g : Wasm.Function), source.functions[dst]? = some fn ∧
    adapted.funcs[dst]? = some g ∧ g.params = expected.params ∧
    g.locals = expected.locals ∧ g.results = expected.results ∧
    FirTalos.instructions source fn [] fn.body = .ok expected.body

private theorem mappedAt {ε α β : Type} (f : α → Except ε β) (xs : List α) {ys : List β}
    (mapped : xs.mapM f = .ok ys) {i : Nat} {x : α} (atX : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing i ys with
  | nil => simp at atX
  | cons a xs ih =>
    cases h : f a with
    | error e => simp [List.mapM_cons, h, Bind.bind, Except.bind] at mapped
    | ok b =>
      cases t : xs.mapM f with
      | error e => simp [List.mapM_cons, h, t, Bind.bind, Except.bind] at mapped
      | ok bs =>
        have ysEq : b :: bs = ys := by simpa [List.mapM_cons, h, t, Bind.bind, Except.bind, pure, Except.pure] using mapped
        subst ys
        cases i with
        | zero => cases Option.some.inj atX; exact ⟨b, rfl, h⟩
        | succ i => exact ih t atX

theorem bodyRowOfSource {source : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    (adapted : FirTalos.adapt source = .ok target) {dst : Nat}
    (f : Fir.Wasm.Function) (atF : source.functions[dst]? = some f) (expected : Wasm.Function)
    (params : f.params.toList.map (FirTalos.abiKind ∘ Prod.snd) = expected.params)
    (locals : f.locals.toList.map (FirTalos.abiKind ∘ Prod.snd) = expected.locals)
    (results : f.results.toList.map FirTalos.abiKind = expected.results)
    (body : FirTalos.instructions source f [] f.body = .ok expected.body) :
    BodyRow source target.wasmModule dst expected := by
  obtain ⟨gs, mapped, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapted
  obtain ⟨g, found, compiled⟩ := mappedAt _ _ mapped (by simpa using atF)
  obtain ⟨p, l, r⟩ := FirTalos.Correctness.function_preserves_signature compiled
  exact ⟨f, g, atF, by simpa only [layout] using found, p.trans params, l.trans locals, r.trans results, body⟩

structure LinkedRows (source : Fir.Wasm.Module) (adapted : Wasm.Module) (table : List CallRow) : Prop where
  helper : ∀ {i dst : Nat} {op}, table[i]? = some (CallRow.arithmetic op dst) →
    BodyRow source adapted dst (helperFunction op none [])
  user : ∀ {i dst : Nat} {fn : Wasm.Function}, table[i]? = some (.localFunction fn dst) →
    BodyRow source adapted dst { fn with body := relocate table fn.body }

/-- Transport all local and arithmetic rows across the production encoder.
The caller supplies encoder bounds and source-side row layout. Encoding,
decoding, the empty import table, and decoded execution are conclusions. -/
theorem residentLinkedImage
    {symbolic linked : Fir.Wasm.Module} {target : FirTalos.AdaptedModule} {table : List CallRow}
    (link : linkImmediate symbolic = .ok linked) (adapt : FirTalos.adapt linked = .ok target)
    (indices : ModuleIndexAgreement linked) (fits : ModuleInstructionsFit linked)
    (bounds : ModuleByteBounds linked) (data : linked.dataSegments = #[] ∨ linked.memory.isSome)
    (rows : LinkedRows linked target.wasmModule table) :
    ∃ bytes decoded, encodeValidated linked = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk header ∧ decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = [] ∧ decoded.exports = target.wasmModule.exports ∧
      Installed table decoded := by
  obtain ⟨noImports, valid⟩ := linkImmediate_checked link
  obtain ⟨bytes, decoded, encoded, magic, dec, imports, exports, _, row⟩ :=
    decodeModule_encodeValidated linked target valid adapt indices fits bounds data
  obtain ⟨_, _, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapt
  have closed : decoded.imports = [] := by simpa [layout, noImports] using imports
  have transfer {dst : Nat} {expected : Wasm.Function}
      (body : BodyRow linked target.wasmModule dst expected) :
      ∃ suffix, decoded.funcs[dst]? = some {expected with typeIdx := some dst, body := expected.body ++ suffix} := by
    obtain ⟨fn, g, sourceAt, adaptedAt, params, locals, results, compiled⟩ := body
    obtain ⟨fn', prog, flow, sourceAt', compiled', _, _, found⟩ := row dst g adaptedAt
    cases Option.some.inj (sourceAt.symm.trans sourceAt')
    cases Except.ok.inj (compiled'.symm.trans compiled)
    exact ⟨_, by simpa only [noImports, Array.size_empty, Nat.zero_add, params, locals, results] using found⟩
  have installed : Installed table decoded := by
    refine ⟨closed, ?_, ?_⟩
    · intro i op dst r
      obtain ⟨suffix, found⟩ := transfer (rows.helper r)
      exact ⟨some dst, suffix, by simpa [helperFunction] using found⟩
    · intro i fn dst r
      obtain ⟨suffix, found⟩ := transfer (rows.user r)
      exact ⟨some dst, suffix, found⟩
  exact ⟨bytes, decoded, encoded, magic, dec, closed, exports, installed⟩

/-- Bounded executions of pre-link recursive Wasm functions retain their exact
result lanes and store on the decoded, import-free module. -/
theorem arithFragmentResidentLinkedPreservation
    {symbolic linked : Fir.Wasm.Module} {target : FirTalos.AdaptedModule} {table : List CallRow}
    (link : linkImmediate symbolic = .ok linked) (adapt : FirTalos.adapt linked = .ok target)
    (indices : ModuleIndexAgreement linked) (fits : ModuleInstructionsFit linked)
    (bounds : ModuleByteBounds linked) (data : linked.dataSegments = #[] ∨ linked.memory.isSome)
    (rows : LinkedRows linked target.wasmModule table) :
    ∃ bytes decoded, encodeValidated linked = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk header ∧ decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = [] ∧ decoded.exports = target.wasmModule.exports ∧
      ∀ {host : Type} {i dst : Nat} {fn : Wasm.Function}, table[i]? = some (.localFunction fn dst) →
        ∀ (s : Wasm.Store host) (args out : List Wasm.Value),
          ImmediateExecution table fn.body (fn.toLocals (args.take fn.numParams).reverse) out →
          Wasm.TerminatesWith Wasm.HostEnv.empty decoded dst s args (fun final vs =>
            final = s ∧ vs = out.take fn.results.length ++ args.drop fn.numParams) := by
  obtain ⟨bytes, decoded, encoded, magic, dec, closed, exports, installed⟩ :=
    residentLinkedImage link adapt indices fits bounds data rows
  exact ⟨bytes, decoded, encoded, magic, dec, closed, exports, fun r s args out run =>
    terminatesWith_replaceHostImportsWithDefined installed r s args out run⟩

end FirBlueprint.Targets.ResidentArithZeroImport
