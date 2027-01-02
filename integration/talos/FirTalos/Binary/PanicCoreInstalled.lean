module

public import FirTalos.Binary.IncrementInstalled
public import FirTalos.Binary.PanicCoreRun
public import FirTalos.Binary.ImportlessLayout
public import FirTalos.Binary.ReadWriteOpsPlaced
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.Binary.PanicCoreRun
import all FirTalos.Binary.ReadWriteOpsPlaced

/-! The decoded panic wrapper must call the generated increment and decrement
and exactly the appender checked when the module reserves the report range. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.Wasm.Emit Fir.Compiler.Contract Fir.Wasm.Emit.ResidentPanicReport
open FirTalos.Linking FirTalos.Binary.CompiledAbi FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledTransport FirTalos.Binary.CompiledDecode
open FirTalos.Linker (reserveRange_reserved link_reserved)
open FirTalos.HostedSteps (boundOk)
open private function_eq_of_beq from FirTalos.Binary.ReadWriteOpsPlaced

private theorem reserve_appender {d : Descriptor} {m out : Fir.Wasm.Module}
    (ok : reserveRange d m = .ok out)
    {f : Fir.Wasm.Function} (mem : f ∈ m.functions) (name : f.name = appendName) :
    f = appendFunction d := by
  unfold reserveRange at ok
  peel ok
  have checked := ‹(m.exports.contains resetName && _) = true›
  obtain ⟨_, expected⟩ := Bool.and_eq_true _ _ |>.mp checked
  have one := Array.all_eq_true_iff_forall_mem.mp expected (appendFunction d) (by simp)
  have ours := Array.all_eq_true_iff_forall_mem.mp one f mem
  apply function_eq_of_beq
  simpa only [name, show (appendFunction d).name = appendName from rfl, bne_self_eq_false,
    Bool.false_or] using ours

private theorem reserved_appender {d : Descriptor} {m out : Fir.Wasm.Module}
    (ok : reserveRange d m = .ok out)
    {f : Fir.Wasm.Function} (mem : f ∈ out.functions) (name : f.name = appendName) :
    f = appendFunction d := by
  obtain ⟨_, reserved⟩ := reserveRange_reserved ok
  obtain ⟨φ, eq, named, keep⟩ := reserved.functions
  rw [eq] at mem
  obtain ⟨orig, origIn, rfl⟩ := Array.mem_map.mp mem
  rw [(named orig).1] at name
  rw [keep orig (by rw [name]; decide_names)]
  exact reserve_appender ok origIn name

private theorem linked_appender {m out : Fir.Wasm.Module} {d : Descriptor}
    {config : Config} {policy : ResidentLinker.Policy} (link : ResidentPanicReport.link config policy m = .ok (out, d))
    {f : Fir.Wasm.Function} (mem : f ∈ out.functions) (name : f.name = appendName) :
    f = appendFunction d := by
  unfold ResidentPanicReport.link at link
  obtain ⟨⟨prepared, desc⟩, _, link⟩ := boundOk link
  dsimp only at link
  obtain ⟨_, _, link⟩ := boundOk link
  obtain ⟨_, reserved, link⟩ := boundOk link
  cases link
  exact reserved_appender reserved mem name

/-- No shape, descriptor or installed-body assumption is needed at the
append call. Its name must resolve, which the wrapper's adaptation ensures. -/
theorem compiled_appender
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rs : List Wasm.Function} {decoded : Wasm.Module} {idx : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (bytes : Decoded art.linked art.bytes rs decoded)
    (call : FirTalos.callIndex? art.linked (.declaration appendName) = some idx) :
    let n := translated art.linked rs
    ∃ tf, FirTalos.function art.linked (appendFunction (reportDescriptor n)) = .ok tf ∧
      n.funcs[idx]? = some tf := by
  obtain ⟨desc, link⟩ := FirTalos.Linker.compiled_link compiled
  obtain ⟨data, placed, _⟩ := link_reserved rfl link
  rw [← data] at placed
  have same : reportDescriptor (translated art.linked rs) = desc :=
    (reportDescriptor_eq_of_memory_eq bytes.layout.memory.symm).trans
      (reportDescriptor_eq_residentPlace bytes placed)
  obtain ⟨j, lt, name, eq⟩ := FirTalos.Linker.defined_target call (by simp [bytes.closed])
  injection name with name
  have app := linked_appender link (Array.getElem_mem lt) name.symm
  have found : art.linked.functions[idx]? = some (appendFunction desc) := by
    have sameIdx : idx = j := by simpa [bytes.closed] using eq
    rw [sameIdx, Array.getElem?_eq_getElem lt, app]
  obtain ⟨tf, here, adapted⟩ := (decoded_rows bytes).row idx _ found
  exact ⟨tf, by rw [same]; exact adapted, here⟩

open Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.PanicCoreRun
open FirTalos.Binary.HelperStays (Resolved Increments IsIncrement Decrements IsDecrement)
open FirTalos.Linker (HeapStart targets targetsOne targets_found)
open Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentRelease (decrementWrapper)
open FirTalos.Binary.PanicCoreRun (panicRuntimeRewrite)

/-- The wrapper and its three callees in the same decoded binary. -/
structure Installation (sm : Fir.Wasm.Module) (n : Wasm.Module)
    (tables : ClosureTables) (idx g : Nat) where
  incName : Name
  decName : Name
  wrap : Fir.Wasm.Function
  wasm : Wasm.Function
  incIdx : Nat
  appendIdx : Nat
  decIdx : Nat
  linked : LinkedPanicShape incName decName wrap
  adapted : FirTalos.function sm wrap = .ok wasm
  closed : n.imports = []
  found : n.funcs[idx]? = some wasm
  incCall : FirTalos.callIndex? sm (.declaration incName) = some incIdx
  appendCall : FirTalos.callIndex? sm (.declaration ResidentPanicReport.appendName) = some appendIdx
  decCall : FirTalos.callIndex? sm (.declaration decName) = some decIdx
  increment : ∃ ordinal f e tf,
    ResidentReferenceCount.incrementFunction ordinal 1 true = .ok f ∧
    FirTalos.Binary.HelperStays.Same f e ∧
    FirTalos.function sm e = .ok tf ∧ n.funcs[incIdx]? = some tf
  append : ∃ tf,
    FirTalos.function sm (ResidentPanicReport.appendFunction (reportDescriptor n)) = .ok tf ∧
    n.funcs[appendIdx]? = some tf
  decrement : ∃ ordinal f tf self release recycle,
    decrementWrapper ordinal 1 false = .ok f ∧
    FirTalos.callIndex? sm (.declaration decrementOnceName) = some self ∧
    FirTalos.function sm f = .ok tf ∧ n.funcs[decIdx]? = some tf ∧
    Installed n self release recycle g (closureProgram self recycle tables.descriptors.toList 0) ∧
    ClosureCode tables.descriptors n self recycle (closureProgram self recycle tables.descriptors.toList 0)

/-- The wrapper's adapted body forces all three call targets to resolve.
The two resolved runtime calls use the same lookup proof as ordinary imports. -/
theorem installation_of_resolved
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rs : List Wasm.Function} {decoded : Wasm.Module} {idx g : Nat} {tables : ClosureTables}
    {incName decName : Name} {f : Fir.Wasm.Function} {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (bytes : Decoded art.linked art.bytes rs decoded)
    (heap : HeapStart art.linked g)
    (descriptors : tables.descriptors = art.source.closureDescriptors)
    (call : FirTalos.callIndex? art.linked (.declaration panicFunction.name) = some idx)
    (mem : f ∈ art.linked.functions) (name : f.name = panicFunction.name)
    (linked : LinkedPanicShape incName decName f)
    (incs : Resolved Increments IsIncrement art.linked c ρ)
    (decs : Resolved Decrements IsDecrement art.linked c ρ)
    (inc : c (.runtime (.inc 1 true)) = [.call (.declaration incName)])
    (dec : c (.runtime (.dec 1 false none)) = [.call (.declaration decName)]) :
    Nonempty (Installation art.linked (translated art.linked rs) tables idx g) := by
  have r := decoded_rows bytes
  obtain ⟨i, wasm, index, found, adapted⟩ := found_by_name r bytes.closed mem
  rw [name, call] at index
  cases index
  have calls : ∀ t ∈ targets f.body, ∃ j, FirTalos.callIndex? art.linked t = some j := by
    have code := adapted
    unfold FirTalos.function at code
    obtain ⟨_, code, _⟩ := FirTalos.Linker.bind_ok code
    exact targets_found _ _ _ code
  rw [linked.body] at calls
  simp only [linkedPanicSource, panicFunction, ResidentPanicReport.panicFunctionFor, List.map_cons, List.map_nil,
    panicRuntimeRewrite, targets, targetsOne, List.nil_append, List.cons_append] at calls
  obtain ⟨incIdx, incCall⟩ := calls (.declaration incName) (by simp)
  obtain ⟨appendIdx, appendCall⟩ := calls (.declaration appendName) (by simp)
  obtain ⟨decIdx, decCall⟩ := calls (.declaration decName) (by simp)
  refine ⟨⟨incName, decName, f, wasm, incIdx, appendIdx, decIdx, linked, adapted,
    ?_, found, incCall, appendCall, decCall, ?_, compiled_appender compiled bytes appendCall, ?_⟩⟩
  · rw [r.imports, bytes.closed]
    rfl
  · obtain ⟨orig, moved, ⟨ordinal, _, _, eq, made, _⟩, here, same⟩ :=
      operation_at r bytes.closed incs ⟨1, true, rfl⟩
        (by rintro _ _ ⟨_, _, _, _, _, call⟩; exact call) inc incCall
    cases eq
    obtain ⟨tf, at_, adapted⟩ := r.row incIdx moved here
    exact ⟨ordinal, orig, moved, tf, made,
      ⟨same.name, same.params, same.results, same.locals, same.body.trans (increment_still made ρ)⟩,
      adapted, at_⟩
  · obtain ⟨orig, moved, ⟨ordinal, _, _, eq, made, _⟩, here, same⟩ :=
      operation_at r bytes.closed decs ⟨false, none, rfl⟩
        (by rintro _ _ ⟨_, _, _, _, _, call⟩; exact call) dec decCall
    cases eq
    rw [moved_same same (wrapper_moves made ρ).1 (wrapper_moves made ρ).2] at here
    obtain ⟨_, small, tf, self, release, recycle, adapted, at_, own, installed⟩ :=
      decrement_wrapper_installed compiled bytes heap made here
    rw [descriptors]
    exact ⟨ordinal, orig, tf, self, release, recycle, made, own, adapted, at_, installed,
      closureCode small⟩

end FirTalos.Binary.PanicCoreService
