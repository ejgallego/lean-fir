import FirTalos.Binary.JointRows
import FirTalos.Binary.JointRefinement

/-!
# The joint contract for programs without closures

`jointPlaced` proves `JointPlaced` for every entry `E` of helpers and every entry `K` of closure operations. One run of
the linker places the whole table, and then every operation agrees with the guarded host in both runs.

`jointContract` is the joint contract for a table without closure operations. `jointContract_bare` is the same for a
table with them, if the program imports none: the two globals and the state of the application are then gone. For a
program that does import them, `jointPlaced` already gives the operations. `jointContract_all` in
`JointApplication` is the contract for them.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge
open FirTalos.Routed (RoutedLink)
open private hostedCompile_lower_and_route from FirTalos.HostedBackend

variable {prims : Primitives} {host : Spec.Module → TargetOracle}

/-- **One run of the linker places every operation of the table**, with the closure operations. -/
theorem jointPlaced (E : HelperEntry prims host) (K : ClosureEntry host) : JointPlaced prims host E K := by
  intro mod entries entry artifact h accepted priv covers imports unchanged art
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  obtain ⟨R, link⟩ := RoutedLink.compiled (entry := entry) compiled h
  have warm := WarmImports.compiled compiled h.compiled link
  have external : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → ExternalDecl mod n := by
    intro i mem n key
    obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key accepted compiled mem key
    exact ⟨d, found, attr, ext⟩
  have flat : ∀ n, ExternalDecl mod n → ¬ ExternalNames.Flat n := fun n ext => E.names (covers n ext)
  have hier : ∀ n ∈ Renaming.externals art.source, ¬ ExternalNames.Flat n := by
    intro n mem
    obtain ⟨i, atI, decl⟩ := Renaming.mem_externals.mp mem
    have key : i.key = .external n := by
      cases eq : i.key <;> simp [Fir.Wasm.Import.declaration?, eq] at decl ⊢
      exact decl
    exact flat n (external i atI n key)
  have fresh : ∀ n, ExternalDecl mod n → ∀ f ∈ art.source.functions,
      n ≠ Fir.Wasm.Emit.BinaryNames.reference art.source f.name := by
    rintro n ⟨d, found, attr, ext⟩
    exact external_fresh (mod := mod) compiled n d attr found ext
  have absent : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → ∀ f ∈ art.linked.functions, f.name ≠ n := by
    intro i mem n key
    obtain ⟨d, found, attr, ext⟩ := external i mem n key
    exact ExternalNames.hierarchical_absent (m := mod) compiled (ExternalNames.closed_steps _ _) found ext
      (flat n ⟨d, found, attr, ext⟩)
  have constants : ConstantsKept art h.artifact := by
    obtain ⟨source, lower, routed⟩ := hostedCompile_lower_and_route h.compiled
    cases Except.ok.inj ((compileBinaryArtifact_source compiled).symm.trans lower)
    exact .of_route routed (external_slots_defined compiled absent)
  obtain ⟨p, s, d, c, ρ, g₀, placed, table, starts⟩ := table_placed (entries := entries) E K compiled
  obtain ⟨layout, clean⟩ := table_layout compiled external hier fresh link.routed unchanged placed
    (table_falls compiled warm.base (imports R link.routed) placed table)
  refine ⟨R, c, ρ, d, MixedParts.of_link artifact h link constants, layout, placed.floor, ?_⟩
  intro hosts resolved rows decoded dec g heap
  have site : Site mod entries entry art h.artifact R p s d c ρ g₀ g rows decoded hosts :=
    ⟨⟨accepted, priv⟩, compiled, warm, placed, dec, resolved, heap⟩
  have apart := fun row mem core => table_callers (E := E) (R := R) compiled external hier fresh link.routed unchanged
    (row := row) mem core
  have all (cells : Option (Nat × Nat))
      (used : cells.isSome = true ↔ ∃ row ∈ art.source.imports, K.covers (targetOf art.source row))
      (fit : AppCells K art.linked (CompiledTransport.translated art.linked rows) ρ art.source.cacheGlobalCount g cells)
      (init : TargetInit) :
      JointOperations K R art h.artifact c ρ rows hosts
        (typedTarget mod (ClosureTables.ofModule h.artifact.symbolic) (host mod)) init (binarySlots art) g cells :=
    ⟨table_operations site clean starts table absent apart (imports R link.routed) used fit
        (runs_observing compiled dec heap (Linker.table R art.linked c ρ) rfl init (binarySlots art) hosts.env),
      table_operations site clean starts table absent apart (imports R link.routed) used fit
        (runs_bounded compiled dec heap (Linker.table R art.linked c ρ) rfl init (binarySlots art) hosts.env)⟩
  by_cases used : ∃ row ∈ art.source.imports, K.covers (targetOf art.source row)
  · obtain ⟨obj, rem, fit⟩ := K.cells site used
    exact ⟨some (obj, rem), by simp [used], fit, all (some (obj, rem)) (by simp [used]) fit⟩
  · exact ⟨none, by simp [used], trivial, all none (by simp [used]) trivial⟩

/-- **The joint contract for every table without closure operations.** -/
theorem jointContract (E : HelperEntry prims host) : JointContract prims host E (.none host) :=
  jointContract_of_placed (jointPlaced E (.none host))

/-- **The joint contract for every table and every program that imports no closure operation.** -/
theorem jointContract_bare (E : HelperEntry prims host) (K : ClosureEntry host) {mod : Spec.Module}
    {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry) (accepted : Accepted mod entry)
    (priv : PrivatePrimitives mod) (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod prims src) (covers : CoversExternals (fun m n => E.covers m (.declaration n)) mod)
    (imports : ImportsCovered (fun m t => E.covers m t ∨ K.covers t) mod entries artifact.artifact.source)
    (unchanged : WarmUnchanged artifact.artifact entries)
    (bare : ∀ row ∈ artifact.artifact.source.imports, ¬ K.covers (targetOf artifact.artifact.source row)) :
    MeetsContract binaryModel artifact src (host mod) :=
  jointContract E artifact accepted priv admissible agrees covers
    (fun R routed row mem called => (imports R routed row mem called).imp_right fun own => .inl (own.resolve_right (bare row mem))) unchanged

end FirTalos.Linking.Joint
