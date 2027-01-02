module

public import FirTalos.Binary.ClosurePlacement
public import FirTalos.Binary.ClosureImports
import all FirTalos.HostedBackend
import all Fir.Wasm.Emit.ResidentRuntime

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap hiding offset
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open FirTalos.Binary.Endless FirTalos.Resident.Reuse
open Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Renaming (renOp)

open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals ClosureApplicationGlobals.mk
  closureProjectionFunction closureMatchFunction)
open private list_mapM_getElem?
  from FirTalos.HostedBackend

/-! Decoded rows for the two closure helpers. -/

private theorem closureProjectionFunction_terminal_nil
    {globals : ClosureApplicationGlobals} {index : Nat} {result : AbiKind}
    {recycle : Bool} {f : Fir.Wasm.Function}
    (h : closureProjectionFunction globals true index result recycle = .ok f) :
    FirTalos.Linker.terminal f.body = [] := by
  unfold closureProjectionFunction at h
  dsimp only at h
  cases hN : closureProjectionName? (.closureProj `resident (index + 2) (index + 1) index result) with
  | none => rw [hN] at h; cases h
  | some name =>
    rw [hN] at h
    obtain ⟨off, _, hOk⟩ := FirTalos.Linker.bind_ok h
    cases hOk
    dsimp only
    simp [FirTalos.Linker.terminal]

private theorem closureMatchFunction_terminal_nil
    {dispatch : Array Name} {op : RuntimeOp} {f : Fir.Wasm.Function}
    (h : closureMatchFunction dispatch true op = .ok f) :
    FirTalos.Linker.terminal f.body = [] := by
  unfold closureMatchFunction at h
  dsimp only at h
  cases hC : closureMatchCoordinate? dispatch op with
  | none =>
    rw [hC] at h
    cases hTgt : op.closureTarget? <;> simp [hTgt] at h
  | some coord =>
    rw [hC] at h
    cases hN : closureMatchName? dispatch op with
    | none => rw [hN] at h; cases h
    | some name =>
      rw [hN] at h
      obtain ⟨_, _, h⟩ := FirTalos.Linker.bind_ok h
      obtain ⟨_, _, h⟩ := FirTalos.Linker.bind_ok h
      obtain ⟨_, _, h⟩ := FirTalos.Linker.bind_ok h
      cases h
      dsimp only
      simp [FirTalos.Linker.terminal]

/-- The adapted projection uses the image of the two installation slots
under the global remapping produced by pruning. -/
theorem closureProj_hit_at
    {art : BinaryArtifact} {before : Fir.Wasm.Module}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {c : Linker.Code} {ρ : Nat → Nat}
    {fn : Name} {arity fixed index j k : Nat} {result : AbiKind} {q : Wasm.Program}
    (d : Decoded art.linked art.bytes rows decoded)
    {obj rem : Nat} {D : RuntimeOp → Prop}
    (resolved : Resolved (ClosureProjsAt (fun a r => a = obj ∧ r = rem))
      D art.linked c ρ)
    (hSupp : D
      (.closureProj fn arity fixed index result))
    (target : FirTalos.callIndex? before
      (.runtime (.closureProj fn arity fixed index result)) = some k)
    (hit : (Linker.table before art.linked c ρ).code j k q) :
    ∃ i recycle f' g,
      q = [.call i] ∧
      closureProjectionFunction (ClosureApplicationGlobals.mk (ρ obj) (ρ rem)) true
        index result recycle = .ok f' ∧
      FirTalos.function art.linked f' = .ok g ∧
      (translated art.linked rows).funcs[i]? = some g := by
  obtain ⟨i, f, h, rfl, made, hAt, hMoved⟩ :=
    operation_hit (decoded_rows d) d.closed resolved hSupp
      (fun _ _ h => closureProj_calls (closureProjsAt_forget h)) target hit
  obtain ⟨_, _, _, _, _, objGlobal, remGlobal, recycle, hOpEq, hEmit, ⟨rfl, rfl⟩, _⟩ := made
  cases hOpEq
  have hEmitRemapped := closureProjectionFunction_regl_ok ρ hEmit
  have hSame : Same { f with body := Linker.regl ρ f.body } h :=
    ⟨hMoved.name, hMoved.params, hMoved.results, hMoved.locals, hMoved.body⟩
  obtain ⟨g, hRow, hAdaptH⟩ := list_mapM_getElem? d.translated (Array.getElem?_toList.trans hAt)
  have hAdaptF' : FirTalos.function art.linked { f with body := Linker.regl ρ f.body } = .ok g :=
    function_of_same_terminal_nil d.valid (Array.mem_of_getElem? hAt) hSame hAdaptH
      (closureProjectionFunction_terminal_nil hEmitRemapped)
  exact ⟨i, recycle, { f with body := Linker.regl ρ f.body }, g,
    rfl, hEmitRemapped, hAdaptF', hRow⟩

/-- A closure projection whose maker records both installation slots and the
recycler choice adapts to a helper emitted with recycling enabled. -/
theorem closureProj_hit_with_at
    {art : BinaryArtifact} {before : Fir.Wasm.Module}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {c : Linker.Code} {ρ : Nat → Nat}
    {fn : Name} {arity fixed index j k : Nat} {result : AbiKind} {q : Wasm.Program}
    (d : Decoded art.linked art.bytes rows decoded)
    {obj rem : Nat} {P : Nat → Nat → Bool → Prop} {D : RuntimeOp → Prop}
    (resolved : Resolved (ClosureProjsWith P) D art.linked c ρ)
    (slots : ∀ {a r recycle}, P a r recycle → a = obj ∧ r = rem ∧ recycle = true)
    (hSupp : D (.closureProj fn arity fixed index result))
    (target : FirTalos.callIndex? before
      (.runtime (.closureProj fn arity fixed index result)) = some k)
    (hit : (Linker.table before art.linked c ρ).code j k q) :
    ∃ i f' g,
      q = [.call i] ∧
      closureProjectionFunction (ClosureApplicationGlobals.mk (ρ obj) (ρ rem)) true
        index result true = .ok f' ∧
      FirTalos.function art.linked f' = .ok g ∧
      (translated art.linked rows).funcs[i]? = some g := by
  obtain ⟨i, f, h, rfl, made, hAt, hMoved⟩ :=
    operation_hit (decoded_rows d) d.closed resolved hSupp
      (fun _ _ h => closureProjsWith_calls h) target hit
  obtain ⟨_, _, _, _, _, objGlobal, remGlobal, recycle, hOpEq, hEmit, hSlots, _⟩ := made
  cases hOpEq
  obtain ⟨rfl, rfl, rfl⟩ := slots hSlots
  have hEmitRemapped := closureProjectionFunction_regl_ok ρ hEmit
  have hSame : Same { f with body := Linker.regl ρ f.body } h :=
    ⟨hMoved.name, hMoved.params, hMoved.results, hMoved.locals, hMoved.body⟩
  obtain ⟨g, hRow, hAdaptH⟩ := list_mapM_getElem? d.translated (Array.getElem?_toList.trans hAt)
  have hAdaptF' : FirTalos.function art.linked { f with body := Linker.regl ρ f.body } = .ok g :=
    function_of_same_terminal_nil d.valid (Array.mem_of_getElem? hAt) hSame hAdaptH
      (closureProjectionFunction_terminal_nil hEmitRemapped)
  exact ⟨i, { f with body := Linker.regl ρ f.body }, g,
    rfl, hEmitRemapped, hAdaptF', hRow⟩

/-- Lift a `Linker.table` hit for `.closureProj` to the adapted row that
uses the same two global slots as the ownership helper. -/
theorem closureProj_hit_adapted
    {art : BinaryArtifact} {before : Fir.Wasm.Module}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {c : Linker.Code} {ρ : Nat → Nat}
    {fn : Name} {arity fixed index j k : Nat} {result : AbiKind} {q : Wasm.Program}
    (d : Decoded art.linked art.bytes rows decoded)
    (fixedGlobals : ρ = id)
    (resolved : Resolved (ClosureProjsAt (fun obj rem => obj = 1 ∧ rem = 2))
      IsClosureProj art.linked c ρ)
    (hSupp : ResidentRuntime.supportsClosureProjection
      (.closureProj (reference art.source fn) arity fixed index result) = true)
    (target : FirTalos.callIndex? before
      (.runtime (.closureProj (reference art.source fn) arity fixed index result)) = some k)
    (hit : (Linker.table before art.linked c ρ).code j k q) :
    ∃ i recycle f' g,
      q = [.call i] ∧
      closureProjectionFunction (ClosureApplicationGlobals.mk 1 2) true
        index result recycle = .ok f' ∧
      FirTalos.function art.linked f' = .ok g ∧
      (translated art.linked rows).funcs[i]? = some g := by
  subst ρ
  exact closureProj_hit_at d resolved hSupp target hit

/-- Lift a `Linker.table` hit for `.closureMatches` via
`Resolved (ClosureMatches (prepare art.source).closureDispatch)`,
`compileBinaryArtifact`, `Decoded`, and `compiled_match_emission` directly to
the unrenamed source `closureMatchFunction` and its adapted Wasm function row. -/
theorem closureMatches_hit_at
    {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {before : Fir.Wasm.Module}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {c : Linker.Code} {ρ : Nat → Nat}
    {fn : Name} {arity fixed j k : Nat} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    {D : RuntimeOp → Prop}
    (resolved : Resolved (ClosureMatches (prepare art.source).closureDispatch)
      D art.linked c ρ)
    (supported : D (.closureMatches (reference art.source fn) arity fixed))
    (hOpMem : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (target : FirTalos.callIndex? before
      (.runtime (.closureMatches (reference art.source fn) arity fixed)) = some k)
    (hit : (Linker.table before art.linked c ρ).code j k q) :
    ∃ i f g,
      q = [.call i] ∧
      art.source.closureDispatch.toList.Nodup ∧
      closureMatchFunction art.source.closureDispatch true (.closureMatches fn arity fixed) = .ok f ∧
      FirTalos.function art.linked f = .ok g ∧
      (translated art.linked rows).funcs[i]? = some g := by
  obtain ⟨i, f, h, rfl, made, hAt, hMoved⟩ :=
    operation_hit (decoded_rows d) d.closed resolved supported
      (fun _ _ => closureMatch_calls) target hit
  obtain ⟨_, _, _, hOpEq, hEmitPrep, _⟩ := made
  cases hOpEq
  have hPrepDisp : (prepare art.source).closureDispatch = art.linked.closureDispatch := by
    have hEq := (FirTalos.Binary.ClosureTables.compiled compiled).2
    have hPrepEq : (prepare art.source).closureDispatch.toList =
        art.source.closureDispatch.toList.map (reference art.source) := by
      have hPrep := Renaming.prepare_eq art.source
      rw [hPrep]
      exact Array.toList_map
    exact Array.toList_inj.mp (hPrepEq.trans hEq.symm)
  obtain ⟨hNodup, hMatchEq⟩ := compiled_match_emission compiled d hOpMem
  rw [hPrepDisp, hMatchEq] at hEmitPrep
  have hStill := (closureMatchFunction_facts hEmitPrep).2.2.2.2.1
  have hSame : Same f h :=
    ⟨hMoved.name, hMoved.params, hMoved.results, hMoved.locals, hMoved.body.trans (hStill ρ)⟩
  obtain ⟨g, hRow, hAdaptH⟩ := list_mapM_getElem? d.translated (Array.getElem?_toList.trans hAt)
  have hAdaptF : FirTalos.function art.linked f = .ok g :=
    function_of_same_terminal_nil d.valid (Array.mem_of_getElem? hAt) hSame hAdaptH
      (closureMatchFunction_terminal_nil hEmitPrep)
  exact ⟨i, f, g, rfl, hNodup, hEmitPrep, hAdaptF, hRow⟩

theorem closureMatches_hit_adapted
    {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {before : Fir.Wasm.Module}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {c : Linker.Code} {ρ : Nat → Nat}
    {fn : Name} {arity fixed j k : Nat} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : Resolved (ClosureMatches (prepare art.source).closureDispatch)
      IsClosureMatch art.linked c ρ)
    (hOpMem : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (target : FirTalos.callIndex? before
      (.runtime (.closureMatches (reference art.source fn) arity fixed)) = some k)
    (hit : (Linker.table before art.linked c ρ).code j k q) :
    ∃ i f g,
      q = [.call i] ∧
      art.source.closureDispatch.toList.Nodup ∧
      closureMatchFunction art.source.closureDispatch true (.closureMatches fn arity fixed) = .ok f ∧
      FirTalos.function art.linked f = .ok g ∧
      (translated art.linked rows).funcs[i]? = some g := by
  exact closureMatches_hit_at compiled d resolved (by simp [IsClosureMatch, isClosureMatch])
    hOpMem target hit

end FirTalos.Linking
