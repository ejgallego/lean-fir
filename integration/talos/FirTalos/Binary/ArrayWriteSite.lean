import FirTalos.Binary.ArrayCall
import FirTalos.Binary.JointArrayWrite
import FirTalos.Binary.JointRows

/-!
# Called sites for out-of-line array helpers

The call table determines the replacement function. Decode it once from the
original import and use the exact same ownership predicate for installation,
signature checking and transport to the consuming host.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayWrite

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Compiler.PrimitiveSignatures
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperExports FirTalos.Binary.LinkerArrayWrite

/-- Both the called slot and the adapted wrapper come from the same
source import. Successors can recover any additional callee from the
corresponding import plan. -/
theorem decoded_wrapper {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {owns : Name → Prop} {nm : Name} {l j : Nat} {row : Fir.Wasm.Import}
    {fs : List FwFunction} {q : Wasm.Program}
    (orig : hosted.symbolic.imports[l]? = some row)
    (eq : targetOf art.source row = .declaration nm)
    (decl : ArrayWriteOutOfLineDecl nm)
    (last : (arrayWriteHelper nm).body.getLast? = some .ret)
    (made : arrayWriteOutOfLineMake owns (BinaryNames.prepare art.source)
      (targetOf art.source row) (c (targetOf art.source row)) fs)
    (moved : ∀ u ∈ fs, (∃ h ∈ art.linked.functions, h.name = u.name) →
      ∃ h ∈ art.linked.functions, Moved ρ u h)
    (hit : (Linker.table before art.linked c ρ).code j l q) :
    row.key = .external nm ∧ art.source.imports[l]? = some row ∧
      ∃ i gf, q = [.call i] ∧ FirTalos.function art.linked (arrayWriteHelper nm) = .ok gf ∧
        (translated art.linked rows).funcs[i]? = some gf := by
  have key : row.key = .external nm := by
    unfold targetOf at eq
    split at eq
    · next k => cases eq; exact k
    · cases eq
  rw [eq] at made
  obtain ⟨_, sameName, _, call, rfl⟩ := made
  cases sameName
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨i, rfl, idx⟩ :=
    compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
  obtain ⟨k, gf, atIndex, mem, named, adapted, found⟩ := decoded_func_of_callIndex site.bytes idx
  obtain ⟨_, there, move⟩ := moved (arrayWriteHelper nm) (by simp) ⟨k, mem, named⟩
  have inv := arrayWriteOwnHelpers_invariants (.inl decl) (arrayWriteHelper nm)
    (ArrayWriteOutOfLineDecl.helpers decl)
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move inv.still) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  refine ⟨key, srcAt, i, gf, rfl, ?_, found⟩
  rw [← function_same same last]
  exact adapted

/-- Install precisely the owned names. Serving the typed rows and executing
the installed code are the two operation-specific obligations. -/
noncomputable def outOfLineEntry {host : Spec.Module → TargetOracle}
    {typed : Spec.Module → Name → Prop} {owns : Name → Prop}
    (clean : ∀ {n}, owns n → ArrayWriteOutOfLineDecl n)
    (signature : ∀ {m n}, typed m n → owns n ∧ ∃ r : Row, r.name = n ∧ Declared m r)
    (served : Served callPrimitives host typed)
    (operates : Operates host (fun m t => ∃ n, t = .declaration n ∧ typed m n)
      (arrayWriteOutOfLineMake owns) (fun _ => []))
    (same : SameOn host callHost (fun m t => ∃ n, t = .declaration n ∧ typed m n)) :
    HelperEntry callPrimitives callHost :=
  let base : HelperEntry callPrimitives host := {
    covers m t := ∃ n, t = .declaration n ∧ typed m n
    owns t := ∃ n, t = .declaration n ∧ owns n
    owned := fun ⟨n, eq, sig⟩ => ⟨n, eq, (signature sig).1⟩
    make := arrayWriteOutOfLineMake owns
    scratch _ := []
    reserved := by rintro _ _ h; cases h
    names := by
      rintro _ n ⟨_, eq, sig⟩
      cases eq
      rintro ⟨_, bad⟩
      rcases clean (signature sig).1 with rfl | rfl | rfl | rfl | rfl | rfl <;> cases bad
    ordinary := by
      rintro m n d attr ⟨_, eq, sig⟩ found ext
      cases eq
      obtain ⟨_, r, rfl, _, _, known, other, quiet, _⟩ := signature sig
      cases Option.some.inj (found.symm.trans known)
      cases ext.symm.trans other
      exact quiet
    free := by
      rintro _ _ _ _ ⟨n, _, own, _, rfl⟩ f hf
      rw [List.mem_singleton.mp hf]
      exact (arrayWriteOwnHelpers_invariants (.inl (clean own))
        (arrayWriteHelper n) (ArrayWriteOutOfLineDecl.helpers (clean own))).free
    falls := by
      rintro _ _ _ _ ⟨_, _, _, rfl, _⟩
      simp [Linker.Falls, Linker.flows, Linker.flowsOne]
    served := {
      total := fun w prog ⟨_, eq, sig⟩ => by cases eq; exact served.total w prog sig
      related := fun prog ⟨_, eq, sig⟩ => by cases eq; exact served.related prog sig }
    installed := arrayWriteOutOfLineInstalled owns clean
    operates := operates }
  base.move (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) same

end FirTalos.Linking.Joint.ArrayWrite
