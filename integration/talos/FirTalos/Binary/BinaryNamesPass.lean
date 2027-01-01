module

public import FirTalos.Binary.BinaryNamesHosts
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Symbol
import all Fir.LeanIR.FloatPrimitives

/-!
# `BinaryNames.prepare` does not change the program

The binary compiler gives new names to the functions of a module before it
installs the helpers of the linker. This file says that only names change. The
theorems hold for every symbolic module.

* Same code. If a module and its renaming both translate, the two Wasm modules
  have equal functions, imports, globals and memory, and export the same
  indices in the same order (`prepare_same`). If the names stay apart, the
  renamed module translates whenever the original does (`prepare_adapt_ok`).
* Names. The checker accepts the renamed module exactly when the names stay
  apart (`Separate`, `prepare_valid_iff`). For the output of `lowerWithTailCalls`
  this means that no external declaration has the name that the pass gives to a
  function of the module (`Fresh`, `lowered_prepare_iff`), which follows from a
  condition on the program (`NoClash`, `Lowered.fresh`). A program can break this. The linker checks its input and refuses such a program, so a compiled
  program has no clash (`compiled_separate`). A program whose external functions
  are all in the linker has none either (`noClash_of_resident`).
* Hosts. The names in the host environment change with the module, and each
  import does the same on the renamed state (`resolveHosts_ren`).

What the theorem on linking needs. In `Linked T a.wasmModule n env R ..` the
module and the environment `env` are those of the original module `m`. The
renamed module never runs, and its environment is not needed. But the linker
reads the tables of `prepare m`, and the `Operation` premises speak of the
operations of `m`. The bridge is `Tables`: the import with index `k` calls the
renamed operation of the import `k` of `m`, a closure target has the same number,
a cached constant has the same slot, and the capture descriptors are equal. A
proof about the code that the linker writes for `renOp ρ op`, with the tables of
`prepare m`, is then a proof about the numbers that the host of `m` writes for
`op`. `compiled_same` gives all of this for a compiled program.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Renaming

open Lean (Name)
open Fir.LeanIR
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit FirTalos.Correctness Fir.Wasm.Concrete
open Fir.Compiler.Contract (lowerWithTailCalls compileBinaryArtifact)

open private validateInput from Fir.Wasm.Emit.ResidentPanicReport

/-! ### The translation -/

theorem exportsAs_names {m : Mod} (known : ∀ n ∈ m.exports.toList, n ∈ defined m) (spell : Name → String) :
    (exportsAs m spell).map (·.name) = m.exports.toList.map spell := by
  unfold exportsAs
  generalize m.exports.toList = l at known
  induction l with
  | nil => rfl
  | cons n l ih =>
    obtain ⟨f, mem, name⟩ := List.mem_map.mp (known n (by simp))
    have some_ : ∃ i, m.functions.findIdx? (·.name == n) = some i := by
      cases found : m.functions.findIdx? (·.name == n) with
      | some i => exact ⟨i, rfl⟩
      | none => have := Array.findIdx?_eq_none_iff.mp found f (by simpa using mem); simp [name] at this
    obtain ⟨i, found⟩ := some_
    rw [List.filterMap_cons, found, List.map_cons]
    exact congrArg (spell n :: ·) (ih fun n h => known n (List.mem_cons_of_mem _ h))

theorem exportsAs_indices (m : Mod) (spell spell' : Name → String) :
    (exportsAs m spell').map (·.funcIdx) = (exportsAs m spell).map (·.funcIdx) := by
  unfold exportsAs
  rw [List.map_filterMap, List.map_filterMap]
  congr 1; funext n
  cases m.functions.findIdx? (·.name == n) <;> rfl

/-- The two modules differ only in the names of the exports. The export of
`binaryName e` in the second has the index of the export of `e` in the first. -/
theorem prepare_same {m : Mod} {spell spell' : Name → String} {a b : AdaptedModule} (ok : adapt m spell = .ok a)
    (ok' : adapt (BinaryNames.prepare m) spell' = .ok b) :
    b.wasmModule = { a.wasmModule with exports := b.wasmModule.exports } ∧
    b.wasmModule.funcs = a.wasmModule.funcs ∧ b.wasmModule.imports = a.wasmModule.imports ∧
    b.wasmModule.globals = a.wasmModule.globals ∧ b.wasmModule.memory = a.wasmModule.memory ∧
    a.wasmModule.exports.map (·.name) = m.exports.toList.map spell ∧
    b.wasmModule.exports.map (·.name) = m.exports.toList.map (fun e => spell' (binaryName e)) ∧
    b.wasmModule.exports.map (·.funcIdx) = a.wasmModule.exports.map (·.funcIdx) := by
  have eq := prepare_adapt ok ok'
  obtain ⟨fs, _, at_⟩ := layout ok
  have known := (valid_names (adapt_source_valid ok)).2.2.2
  have out : a.wasmModule.exports = exportsAs m spell := by rw [at_]
  refine ⟨by rw [eq], by rw [eq], by rw [eq], by rw [eq], by rw [eq], ?_, ?_, ?_⟩
  · rw [out, exportsAs_names known]
  · rw [eq]; dsimp only
    rw [exportsAs_names known]
    exact List.map_congr_left fun e h => congrArg spell' (reference_defined (known e h))
  · rw [eq, out]; exact exportsAs_indices m spell _

/-! ### The tables that the linker reads -/

/-- The tables of the second module are those of the first, with new names at the same places. -/
structure Tables (m m' : Mod) (ρ : Name → Name) : Prop where
  imports : ∀ k : Nat, (m'.imports[k]?).map (·.key) = (m.imports[k]?).map fun i =>
    match i.key with | .runtime op => .runtime (renOp ρ op) | .external n => .external n
  signatures : ∀ k : Nat, (m'.imports[k]?).map (·.signature) = (m.imports[k]?).map (·.signature)
  targets : ∀ f ∈ m.closureDispatch, closureTargetId m'.closureDispatch (ρ f) = closureTargetId m.closureDispatch f
  descriptors : m'.closureDescriptors = m.closureDescriptors
  slots : ∀ n ∈ m.initializers, m'.initializers.findIdx? (· == ρ n) = m.initializers.findIdx? (· == n)

theorem tables_ren {m : Mod} {ρ : Name → Name} (S : Separate m ρ) (ok : validateModule m = .ok ()) :
    Tables m (renMod m ρ) ρ := by
  have once := ((data_iff _ _).mp (data_ren S.toApart ok)).2.1
  rw [renMod_eq] at once ⊢; dsimp only at once
  refine ⟨fun k => ?_, fun k => ?_, fun f h => targetId_ren S.dispatch h, rfl, fun n h => ?_⟩
  · simp only [Array.getElem?_map, Option.map_map]
    cases m.imports[k]? with
    | none => rfl
    | some i => exact congrArg some (renImport_key i)
  · simp only [Array.getElem?_map, Option.map_map]
    cases m.imports[k]? with
    | none => rfl
    | some i => exact congrArg some (renImport_wire ρ i).2.1
  · rw [Array.toList_map] at once
    exact resolve_ren once h

/-! ### The binary compiler -/

/-- The linker checks its input, so a compiled program never has a clash of names. -/
theorem compiled_separate {p : ImpureProgram} {entries : Array Name} {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : compileBinaryArtifact p entries = .ok art) :
    ∃ m, lowerWithTailCalls p = .ok m ∧ validateModule (BinaryNames.prepare m) = .ok () ∧
      Separate m (BinaryNames.reference m) := by
  unfold compileBinaryArtifact at ok
  obtain ⟨m, low, ok⟩ := ok_bind ok
  have low : lowerWithTailCalls p = .ok m := by
    cases h : lowerWithTailCalls p <;> rw [h] at low <;> cases low
    rfl
  obtain ⟨r, linked, _⟩ := ok_bind ok
  refine ⟨m, low, ?_⟩
  have valid : validateModule (BinaryNames.prepare m) = .ok () := by
    cases link : ResidentPanicReport.link { capacity := Fir.Compiler.Contract.floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare m) (entries.map binaryName))
        (BinaryNames.prepare m) with
    | error => rw [link] at linked; cases linked
    | ok out =>
      unfold ResidentPanicReport.link at link
      obtain ⟨_, installed, _⟩ := ok_bind link
      unfold ResidentPanicReport.installFunctions at installed
      obtain ⟨_, input, _⟩ := ok_bind installed
      unfold validateInput at input
      cases v : validateModule (BinaryNames.prepare m) with
      | ok => rfl
      | error => rw [v] at input; cases input
  exact ⟨valid, (prepare_valid_iff (Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success low)).mp valid⟩

/-! ### Supported programs -/

/-- The name has the form that the pass gives. -/
def isEscaped : Name → Bool
  | .str (.str .anonymous s) _ => s == "#fir$"
  | _ => false

/-- No function of the linker has a name of that form. -/
theorem family_names : (ResidentLinker.residentFamilies.all fun f => f.1.all fun n => !isEscaped n) = true := by
  simp only [← Array.all_toList]
  decide +kernel

theorem escaped_of_odd {n : Name} (odd : binaryPlain n = false) : isEscaped (binaryName n) = true := by
  unfold binaryName; rw [odd]; rfl

theorem not_escaped {n : Name} {s : Signature} (h : ResidentLinker.implements n s = true) : isEscaped n = false := by
  unfold ResidentLinker.implements ResidentLinker.residentSignature? at h
  split at h
  · cases h
  · have found := eq_of_beq h
    obtain ⟨f, mem, some_⟩ := List.exists_of_findSome?_eq_some found
    have all := List.all_eq_true.mp family_names f mem
    dsimp only at some_
    split at some_
    · rename_i has
      have := (Array.all_eq_true'.mp all) n (by simpa using has)
      simpa using this
    · cases some_

/-- A program whose external functions are all in the linker has no clash. -/
theorem noClash_of_resident {p : ImpureProgram}
    (h : ∀ d ∈ p.decls, ∀ attr, d.value = .extern attr → Fir.Compiler.Contract.residentExtern d = true) : NoClash p := by
  intro n _ e he ⟨a, ext⟩ odd eq
  have r := h e he a ext
  unfold Fir.Compiler.Contract.residentExtern at r
  split at r
  · have := not_escaped r
    rw [← eq, escaped_of_odd odd] at this; cases this
  · cases r

/-- What the pass keeps, for a compiled program. The first part is the statement
for the theorem on linking. -/
theorem compiled_same {p : ImpureProgram} {entries : Array Name} {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : compileBinaryArtifact p entries = .ok art) :
    ∃ m, lowerWithTailCalls p = .ok m ∧ Tables m (BinaryNames.prepare m) (BinaryNames.reference m) ∧
      (∀ {spell spell' : Name → String} {a : AdaptedModule}, adapt m spell = .ok a →
        (∀ e ∈ m.exports.toList, spell' (binaryName e) = spell e) →
        ∃ b, adapt (BinaryNames.prepare m) spell' = .ok b ∧ b.wasmModule = a.wasmModule) ∧
      ∀ {hs : FirTalos.Concrete.ResolvedHosts}, FirTalos.Concrete.resolveHosts m = .ok hs →
        ∃ hs' : FirTalos.Concrete.ResolvedHosts, FirTalos.Concrete.resolveHosts (BinaryNames.prepare m) = .ok hs' ∧
          hs'.env.funcs.length = hs.env.funcs.length ∧
          ∀ (k : Nat) f, hs.env.funcs[k]? = some f →
            ∃ f', hs'.env.funcs[k]? = some f' ∧ Follows m (BinaryNames.reference m) f f' := by
  obtain ⟨m, low, _, S⟩ := compiled_separate ok
  have L := lowered low
  refine ⟨m, low, ?_, fun ok names => prepare_adapt_ok S ok names, fun res => ?_⟩
  · rw [prepare_eq]; exact tables_ren S L.valid
  · rw [prepare_eq]; exact resolveHosts_ren S (fun _ h => L.declared h) L.imports res

end FirTalos.Renaming
