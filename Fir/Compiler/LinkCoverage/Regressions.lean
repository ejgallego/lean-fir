import Fir.Compiler.LinkCoverage.Link

/-! Regression programs for probe names and constructor fields. -/

namespace Fir.Compiler.LinkCoverage

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage

open Internal

attribute [local instance] instReflBEqFVarId_fir instLawfulBEqFVarId_fir instReflBEqSignature instLawfulBEqSignature
  instDecidableEqFVarId_fir instLawfulHashableFVarId_fir instLawfulHashableAbiKind
  instLawfulHashableArrayAbiKind instLawfulHashableCallTarget instLawfulBEqImportKey
  instLawfulHashableImportKey instLawfulBEqValueType instDecidableEqAbiKind
  instLawfulBEqMemoryDecl

/-- **Part 4B — Constructive End-to-End `compileBinaryArtifact` Coverage (Closed Scalar Programs):**
Composes `link_ok_of_closed_scalar_accepted` with `compileBinaryArtifact_of_link_ok`:
every multi-function, possibly recursive, runtime-op-free `Accepted ∧ SupportedEntries`
program (without externs, initializers, or closure descriptors, with deduplicated
`entries`) compiles constructively through the ENTIRE
`lowerWithTailCalls → BinaryNames.prepare → ResidentPanicReport.link → encode → compileBinaryArtifact`
pipeline, either returning a validated, closed, export-ready `BinaryArtifact` within
`maxBinaryBytes` or returning `binaryTooLargeError`. -/
theorem compileBinaryArtifact_ok_of_closed_scalar_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hNoExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → False)
    (hNoErased : NoErasedCachedCalls m.program)
    (hDirect : DirectErasedJumpsProgram m.program)
    (hNoApply : NoApplyNameCollision m.program)
    (hClosedScalar : ∀ raw, Fir.Wasm.lower m.program = .ok raw →
      raw.runtimeOperations = #[] ∧ raw.initializers = #[] ∧ raw.closureDescriptors = #[])
    (hEntriesNd : entries.toList.Nodup) :
    (∃ art : BinaryArtifact,
      compileBinaryArtifact m.program entries = .ok art ∧
      Fir.Wasm.validateModule art.linked = .ok () ∧
      art.linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 } ∧
      art.linked.imports = #[] ∧
      art.linked.runtimeOperations = #[] ∧
      art.bytes.size ≤ maxBinaryBytes ∧
      (∀ e ∈ entries,
        binaryName e ∈ art.linked.exports ∧
        ∃ fn ∈ art.linked.functions, fn.name = binaryName e)) ∨
    ∃ n, compileBinaryArtifact m.program entries = .error (binaryTooLargeError n) := by
  obtain ⟨source, linked, hTail, hLink, hVal, hMem, hImp, hOps, _⟩ :=
    link_ok_of_closed_scalar_accepted hAcc hSup hNoExterns hNoErased hDirect hNoApply
      hClosedScalar hEntriesNd
  rcases compileBinaryArtifact_of_link_ok hTail hLink with ⟨art, hArt, hL, _, hSz, hExp⟩ | hLarge
  · exact Or.inl ⟨art, hArt, hL ▸ hVal, hL ▸ hMem, hL ▸ hImp, hL ▸ hOps, hSz, hExp⟩
  · exact Or.inr hLarge

/-- **Positive Regression (Gap 4 FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-rewrite-probe-name.md`):**
With `Symbol.binaryPlain` escaping `"_fir_"` names, `probeNameCounterexampleModule`
(whose entry is named `_fir_resident_link_rewrite_probe`) now links cleanly through
`ResidentPanicReport.link` and compiles through `compileBinaryArtifact` (returning
a validated, closed, export-ready artifact or `binaryTooLargeError`, never failing
with the reserved-probe manifest error). -/
theorem probeNameCounterexample_fixed {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    let m := probeNameCounterexampleModule
    let e := `_fir_resident_link_rewrite_probe
    Accepted m e ∧
    (binaryBackend lookupExport).Supported m.program #[e] ∧
    (∃ source linked,
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok source ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare source) (#[e].map binaryName))
        (BinaryNames.prepare source) = .ok (linked, floorReportDescriptor) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      binaryName e ∈ linked.exports) ∧
    ((∃ art : BinaryArtifact,
        compileBinaryArtifact m.program #[e] = .ok art ∧
        Fir.Wasm.validateModule art.linked = .ok () ∧
        binaryName e ∈ art.linked.exports) ∨
      ∃ n, compileBinaryArtifact m.program #[e] = .error (binaryTooLargeError n)) := by
  dsimp only
  have hAcc := probeNameCounterexample_accepted
  have hSupEntries : SupportedEntries probeNameCounterexampleProgram
      #[`_fir_resident_link_rewrite_probe] := by
    refine ⟨probeNameCounterexample_supported, by simp, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨probeNameCounterexampleDecl, by simp [probeNameCounterexampleProgram],
      rfl, .return ⟨`u⟩, rfl⟩
  have hNoExterns : ∀ d ∈ probeNameCounterexampleProgram.decls, ∀ attr,
      d.value = .extern attr → False := by
    intro d hd attr hExt
    simp only [probeNameCounterexampleProgram, List.mem_toArray,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; simp [probeNameCounterexampleDecl] at hExt
  have hSup : (binaryBackend lookupExport).Supported probeNameCounterexampleProgram
      #[`_fir_resident_link_rewrite_probe] :=
    ⟨validatedEntries_of_supported hSupEntries, fun d hd attr hExt => False.elim (hNoExterns d hd attr hExt)⟩
  have hNoErased : NoErasedCachedCalls probeNameCounterexampleProgram := by
    intro d hd _ _
    have hCache : cachedDeclarationNames probeNameCounterexampleProgram = #[] := by decide +kernel
    rw [hCache] at hd; simp at hd
  have hDirect : DirectErasedJumpsProgram probeNameCounterexampleProgram := by
    intro d hd
    simp only [probeNameCounterexampleProgram, List.mem_toArray,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    intro locals _
    simp [DirectErasedJumpsCode]
  have hNoApply : NoApplyNameCollision probeNameCounterexampleProgram := by
    intro d hd
    simp only [probeNameCounterexampleProgram, List.mem_toArray,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    rfl
  let fn : Function := {
    name := `_fir_resident_link_rewrite_probe
    params := #[(⟨`u⟩, .uint32)]
    results := #[.uint32]
    locals := #[]
    body := [.localGet ⟨`u⟩, .ret] }
  let rawC : Fir.Wasm.Module := {
    imports := #[]
    functions := #[fn]
    exports := #[`_fir_resident_link_rewrite_probe]
    initializers := #[]
    runtimeOperations := #[]
    closureDispatch := #[]
    closureDescriptors := #[] }
  have hLowC : Fir.Wasm.lower probeNameCounterexampleProgram = .ok rawC := by
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff]
    refine ⟨#[fn], #[], ?_, ?_, ?_, ?_, ?_⟩
    · have hDecl : lowerDeclWithClosureCandidates probeNameCounterexampleProgram #[] none
          probeNameCounterexampleDecl = .ok (some fn) := by
        exact gcLowerDeclCodeEq (code := .return ⟨`u⟩) (params := [(⟨`u⟩, .uint32)])
          (collected := []) (refined := []) (resKind := .uint32)
          rfl rfl
          (by simp [collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
            Bind.bind, Except.bind, pure, Except.pure])
          (by simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
            applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure])
          (by unfold compileCode finishCompileResult; rw [compileCodeCore.eq_def]; rfl)
          rfl
      have hCache : cachedDeclarationNames probeNameCounterexampleProgram = #[] := by
        decide +kernel
      dsimp only [Option.map]
      rw [hCache]
      change Array.filterMapM _ ([probeNameCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [hDecl, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    · change Array.filterMapM _ ([probeNameCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [Fir.Wasm.externalDeclarationRow, probeNameCounterexampleDecl, pure, Except.pure,
        Bind.bind, Except.bind, Functor.map, Except.map]
    · intro f hf
      obtain rfl : f = probeNameCounterexampleDecl := by simpa [probeNameCounterexampleProgram] using hf
      decide +kernel
    · intro op hop
      have hApp : Fir.Wasm.applyFunctions probeNameCounterexampleProgram
          (none.getD probeNameCounterexampleProgram.decls) #[fn] = #[] := by
        apply Fir.Wasm.applyFunctions_eq_empty
        intro g hg
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg; rfl
      dsimp only [Option.map] at hop
      rw [hApp] at hop
      have hOps : collectRuntimeOps (#[fn] ++ #[]) = #[] := by
        apply collectRuntimeOps_eq_empty_of_no_ops
        intro f hf
        simp only [Array.append_empty, List.mem_toArray, List.mem_cons, List.not_mem_nil,
          or_false] at hf
        subst hf; intro i hi; simp [fn] at hi; rcases hi with rfl | rfl <;> simp [LinkerNoRuntimeOpInstr]
      have hCache : cachedDeclarationNames probeNameCounterexampleProgram = #[] := by
        decide +kernel
      rw [hCache, Fir.Wasm.addDeclaredCacheOps_empty, hOps] at hop; simp at hop
    · have hCache : cachedDeclarationNames probeNameCounterexampleProgram = #[] := by
        decide +kernel
      have hApp : Fir.Wasm.applyFunctions probeNameCounterexampleProgram
          probeNameCounterexampleProgram.decls #[fn] = #[] := by
        apply Fir.Wasm.applyFunctions_eq_empty
        intro g hg
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg; rfl
      have hOps : collectRuntimeOps #[fn] = #[] := by
        apply collectRuntimeOps_eq_empty_of_no_ops
        intro f hf
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf; intro i hi; simp [fn] at hi; rcases hi with rfl | rfl <;> simp [LinkerNoRuntimeOpInstr]
      dsimp only [Option.map, Option.getD]
      simp only [Fir.Wasm.loweredModule, hCache, Fir.Wasm.addDeclaredCacheOps_empty, hApp, Array.append_empty, hOps, rawC]
      simp [fn, collectClosureDispatch, collectClosureDescriptors]
  have hClosedScalar : ∀ raw, Fir.Wasm.lower probeNameCounterexampleProgram = .ok raw →
      raw.runtimeOperations = #[] ∧ raw.initializers = #[] ∧ raw.closureDescriptors = #[] := by
    intro raw hL
    have : raw = rawC := Except.ok.inj (hL.symm.trans hLowC)
    subst this; exact ⟨rfl, rfl, rfl⟩
  have hEntriesNd : (#[`_fir_resident_link_rewrite_probe]).toList.Nodup := by simp
  obtain ⟨source, linked, hTail, hLink, hVal, _, _, _, hExp⟩ :=
    link_ok_of_closed_scalar_accepted hAcc hSupEntries hNoExterns hNoErased hDirect hNoApply
      hClosedScalar hEntriesNd
  have hComp :=
    compileBinaryArtifact_ok_of_closed_scalar_accepted hAcc hSupEntries hNoExterns hNoErased
      hDirect hNoApply hClosedScalar hEntriesNd
  refine ⟨hAcc, hSup, ⟨source, linked, hTail, hLink, hVal, (hExp _ (by simp)).1⟩, ?_⟩
  rcases hComp with ⟨art, hArt, hValA, _, _, _, _, hExpA⟩ | hLarge
  · exact Or.inl ⟨art, hArt, hValA, (hExpA _ (by simp)).1⟩
  · exact Or.inr hLarge

/-! ## Part 5. Constructor field coverage and reserved-local regressions -/

/-- Selection and helper generation for both operations at every coordinate
admitted by the Wasm source fragment. The actual generated name is the one
used in the binding and both signatures agree with the lowered calls. -/
theorem constructorField_helpers (field : ConstructorField) (ordinal : Nat)
    (supported : match field with
      | .object index kind => objectFieldOffsetFitsU32 index && kind.isObjectField
      | .usize index => objectFieldOffsetFitsU32 index
      | .scalar width off kind =>
          scalarFieldOffsetFitsU32 width off && supportedScalarProjectionKind kind) :
    ResidentRuntime.supportsReadProjection field.read = true ∧
    ResidentMutation.isSetter field.write = true ∧
    ∃ r w : Fir.Wasm.Function,
      rrReadProjectionFunction field.read = .ok r ∧
      ResidentRuntime.readProjectionName? field.read = some r.name ∧
      r.signature = field.read.signature ∧
      ResidentMutation.setterFunction ordinal field.write = .ok w ∧
      w.name = ResidentMutation.setterName ordinal ∧
      w.signature = field.write.signature := by
  cases field with
  | usize i =>
    have bound : ConstructorField.slotOffset i < UInt32.size := of_decide_eq_true supported
    have small : i < UInt32.size := by
      unfold ConstructorField.slotOffset at bound
      simp only [Concrete.objectSlotBytes_eq] at bound
      omega
    refine ⟨rfl, rfl, ?_⟩
    simp only [ConstructorField.read, ConstructorField.write, rrReadProjectionFunction,
      ResidentMutation.setterFunction, RuntimeOp.abiWellFormed, RuntimeOp.constructorAccess,
      rrUsizeProjectionFunction, rmUsizeSetFunction, rrCheckedProjectionOffset, rmCheckedOffset,
      bound, small, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, ?_⟩
    all_goals simp [Function.signature, RuntimeOp.signature, rrWordProjection]
  | object i k =>
    change (objectFieldOffsetFitsU32 i && k.isObjectField) = true at supported
    obtain ⟨fits, accepted⟩ := Bool.and_eq_true _ _ |>.mp supported
    have bound : ConstructorField.slotOffset i < UInt32.size := of_decide_eq_true fits
    have small : i < UInt32.size := by
      unfold ConstructorField.slotOffset at bound
      simp only [Concrete.objectSlotBytes_eq] at bound
      omega
    cases k <;> try contradiction
    all_goals
      refine ⟨rfl, rfl, ?_⟩
      simp only [ConstructorField.read, ConstructorField.write, rrReadProjectionFunction,
        ResidentMutation.setterFunction, RuntimeOp.abiWellFormed, RuntimeOp.constructorAccess,
        rrObjectProjectionFunction, rmObjectSetFunction, rrCheckedProjectionOffset, rmCheckedOffset,
        bound, small, accepted, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, ?_⟩
      all_goals simp [Function.signature, RuntimeOp.signature, rrWordProjection]
  | scalar width off k =>
    change (scalarFieldOffsetFitsU32 width off && supportedScalarProjectionKind k) = true at supported
    obtain ⟨fits, accepted⟩ := Bool.and_eq_true _ _ |>.mp supported
    have bound : ConstructorField.scalarOffset width off < UInt32.size := of_decide_eq_true fits
    have small : width < UInt32.size ∧ off + 1 < UInt32.size ∧ off + 2 < UInt32.size ∧
        off + 4 < UInt32.size ∧ off + 8 < UInt32.size := by
      unfold ConstructorField.scalarOffset ConstructorField.slotOffset at bound
      simp only [Concrete.objectSlotBytes_eq, Concrete.headerBytes] at bound
      omega
    obtain ⟨w, a, b, c, d⟩ := small
    cases k <;> try contradiction
    all_goals
      refine ⟨rfl, rfl, ?_⟩
      simp only [ConstructorField.read, ConstructorField.write, rrReadProjectionFunction,
        ResidentMutation.setterFunction, RuntimeOp.abiWellFormed, RuntimeOp.constructorAccess,
        rrScalarProjectionFunction, rmScalarSetFunction, rrCheckedProjectionOffset, rmCheckedOffset,
        rmScalarBytes, rmScalarStore, bound, w, a, b, c, d, AbiKind.isScalar, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]
      refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, ?_⟩
      all_goals simp [Function.signature, RuntimeOp.signature]

theorem collectRuntimeOps_prepend_no_ops (a b : Array Function)
    (hNoA : ∀ f ∈ a, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i) :
    collectRuntimeOps (a ++ b) = collectRuntimeOps b := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [Array.foldl_append, ← Array.foldl_toList, ← Array.foldl_toList]
  have go : ∀ (fs : List Function) (acc : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fs, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i) →
      fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) acc = acc := by
    intro fs acc hfs
    induction fs generalizing acc with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.foldl_cons,
          collectRuntimeOpsFromInstrs_no_ops f.body acc (hfs f List.mem_cons_self)]
        exact ih acc (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
  rw [go a.toList _ (fun f hf => hNoA f (Array.mem_toList_iff.mp hf))]
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hFns : ∀ (fs : List Function) (o : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
      (∀ op, s1.contains op = s2.contains op) →
      (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, s1)).1 =
        (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, s2)).1 := by
    intro fs
    induction fs with
    | nil => intro o s1 s2 _; rfl
    | cons f rest ih =>
        intro o s1 s2 h
        have hBody : ∀ (xs : List Instruction) (o : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
            (∀ op, s1.contains op = s2.contains op) →
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).1 =
              (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).1 ∧
            ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).2.contains op =
              (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).2.contains op := by
          have hInstr : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n →
              ∀ (o : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
                (∀ op, s1.contains op = s2.contains op) →
                (collectRuntimeOpsFrom.collectInstruction (o, s1) i).1 =
                  (collectRuntimeOpsFrom.collectInstruction (o, s2) i).1 ∧
                ∀ op, (collectRuntimeOpsFrom.collectInstruction (o, s1) i).2.contains op =
                  (collectRuntimeOpsFrom.collectInstruction (o, s2) i).2.contains op := by
            intro n; induction n with
            | zero => intro i h; cases i <;> simp at h
            | succ k ihN =>
                have goL : ∀ (xs : List Instruction), sizeOf xs ≤ k →
                    ∀ (o : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
                      (∀ op, s1.contains op = s2.contains op) →
                      (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).1 =
                        (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).1 ∧
                      ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).2.contains op =
                        (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).2.contains op := by
                  intro xs; induction xs with
                  | nil => intro _ _ _ _ h; exact ⟨rfl, h⟩
                  | cons x tl ihL =>
                      intro hSz o s1 s2 h
                      have ⟨h1, h2⟩ := ihN x (by simp at hSz; omega) o s1 s2 h
                      have hPair := ihL (by simp at hSz; omega)
                        (collectRuntimeOpsFrom.collectInstruction (o, s1) x).1
                        (collectRuntimeOpsFrom.collectInstruction (o, s1) x).2
                        (collectRuntimeOpsFrom.collectInstruction (o, s2) x).2 h2
                      simp only [List.foldl_cons]
                      rw [show (collectRuntimeOpsFrom.collectInstruction (o, s2) x) =
                          ((collectRuntimeOpsFrom.collectInstruction (o, s1) x).1,
                           (collectRuntimeOpsFrom.collectInstruction (o, s2) x).2) from Prod.ext h1.symm rfl]
                      exact hPair
                intro i hSz o s1 s2 h
                cases i with
                | call t =>
                    cases t with
                    | runtime op =>
                        unfold collectRuntimeOpsFrom.collectInstruction
                        rw [h op]; split
                        · exact ⟨rfl, h⟩
                        · exact ⟨rfl, fun x => by simp [Std.HashSet.contains_insert, h x]⟩
                    | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨rfl, h⟩
                | block _ b => unfold collectRuntimeOpsFrom.collectInstruction; exact goL b (by simp at hSz; omega) o s1 s2 h
                | loop _ b => unfold collectRuntimeOpsFrom.collectInstruction; exact goL b (by simp at hSz; omega) o s1 s2 h
                | ifElse t e =>
                    have ⟨h1, h2⟩ := goL t (by simp at hSz; omega) o s1 s2 h
                    have hP := goL e (by simp at hSz; omega)
                      (t.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).1
                      (t.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).2
                      (t.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).2 h2
                    unfold collectRuntimeOpsFrom.collectInstruction
                    rw [show (t.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)) =
                        ((t.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).1,
                         (t.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).2) from Prod.ext h1.symm rfl]
                    exact hP
                | _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨rfl, h⟩
          intro xs; induction xs with
          | nil => intro _ _ _ h; exact ⟨rfl, h⟩
          | cons x tl ihL =>
              intro o s1 s2 h
              have ⟨h1, h2⟩ := hInstr (sizeOf x) x (Nat.le_refl _) o s1 s2 h
              have hP := ihL
                (collectRuntimeOpsFrom.collectInstruction (o, s1) x).1
                (collectRuntimeOpsFrom.collectInstruction (o, s1) x).2
                (collectRuntimeOpsFrom.collectInstruction (o, s2) x).2 h2
              simp only [List.foldl_cons]
              rw [show (collectRuntimeOpsFrom.collectInstruction (o, s2) x) =
                  ((collectRuntimeOpsFrom.collectInstruction (o, s1) x).1,
                   (collectRuntimeOpsFrom.collectInstruction (o, s2) x).2) from Prod.ext h1.symm rfl]
              exact hP
        have ⟨h1, h2⟩ := hBody f.body o s1 s2 h
        simp only [List.foldl_cons]
        rw [show (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)) =
            ((f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).1,
             (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).2) from Prod.ext h1.symm rfl]
        exact ih _ _ _ h2
  exact hFns b.toList #[] _ _ (fun op => by simp)

/-! ### Part 5A. USize projection -/

/-- Regression for Gap 1a (`bugs/FIR-BUG-wasm-none-binary-linker-usize-field-ops.md`):
`main (p : object, borrow := true) : usize := let u : usize := .uproj 0 p; return u`. -/
def uprojCounterexampleDecl : LCNF.Decl .impure :=
  let p : FVarId := ⟨`p⟩
  let u : FVarId := ⟨`u⟩
  let letU : LCNF.LetDecl .impure :=
    { fvarId := u, binderName := `u, type := LCNF.ImpureType.usize, value := .uproj 0 p }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.usize
    params := #[{ fvarId := p, binderName := `p, type := LCNF.ImpureType.object, borrow := true }]
    value := .code (.let letU (.return u))
    inlineAttr? := none }

def uprojCounterexampleProgram : ImpureProgram :=
  { decls := #[uprojCounterexampleDecl] }

def uprojCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram uprojCounterexampleProgram

private theorem uprojCounterexample_accepted :
    Accepted uprojCounterexampleModule `main ∧
    WasmSupported uprojCounterexampleProgram := by
  have hHyg : ImpureHygiene.declHygienic uprojCounterexampleDecl = true := by
    simp [ImpureHygiene.declHygienic, uprojCounterexampleDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
      bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
      LCNF.ImpureType.usize, LCNF.ImpureType.object]
  have hAcc : Accepted uprojCounterexampleModule `main := by
    refine .of_tier1 ?_ (by decide +kernel)
    unfold Spec.checkTier1Ownership Spec.checkWith
    have hMod : Spec.checkModule .bits32 uprojCounterexampleModule = true := by
      have hChk : (Spec.Check.declaration .bits32 .leanC uprojCounterexampleProgram
          uprojCounterexampleDecl).isOk = true := by decide +kernel
      have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC uprojCounterexampleProgram = true := by
        simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
        refine ⟨⟨by decide, ?_⟩, ?_⟩
        · rw [Array.all_eq_true']; intro d hd
          simp only [uprojCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hHyg
        · rw [Array.all_eq_true']; intro d hd
          simp only [uprojCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hChk
      simp only [Spec.checkModule, uprojCounterexampleModule, Spec.Module.ofProgram, hTyped,
        Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
      rw [Array.all_eq_true']; intro d hd
      simp only [uprojCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; decide +kernel
    rw [hMod]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hCert : (Spec.RC.certify true .bits32 uprojCounterexampleModule `main).isOk = true := by decide +kernel
    cases hC : Spec.RC.certify true .bits32 uprojCounterexampleModule `main with
    | ok _ => rfl
    | error _ => simp [hC, Except.isOk, Except.toBool] at hCert
  have hWasmSup : WasmSupported uprojCounterexampleProgram := by
    unfold WasmSupported supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    simp only [uprojCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    simp only [supportedDecl, hHyg]
    decide +kernel
  exact ⟨hAcc, hWasmSup⟩

/-- The original admitted reader lowers to a selected projection with
a generated helper at the requested signature. -/
theorem uprojCounterexample_fixed {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted uprojCounterexampleModule `main ∧
    (binaryBackend lookupExport).Supported uprojCounterexampleModule.program #[`main] ∧
    NoErasedCachedCalls uprojCounterexampleModule.program ∧
    DirectErasedJumpsProgram uprojCounterexampleModule.program ∧
    NoApplyNameCollision uprojCounterexampleModule.program ∧
    ∃ lowered r, lowerWithTailCalls uprojCounterexampleModule.program = .ok lowered ∧
      lowered.runtimeOperations = #[.usizeProj 0] ∧
      ResidentRuntime.supportsReadProjection (.usizeProj 0) = true ∧
      rrReadProjectionFunction (.usizeProj 0) = .ok r ∧
      ResidentRuntime.readProjectionName? (.usizeProj 0) = some r.name ∧
      r.signature = (RuntimeOp.usizeProj 0).signature := by
  have ⟨hAcc, hWasmSup⟩ := uprojCounterexample_accepted
  have hSupEntries : SupportedEntries uprojCounterexampleModule.program #[`main] := by
    refine ⟨hWasmSup, by simp, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨uprojCounterexampleDecl,
      by simp [uprojCounterexampleModule, Spec.Module.ofProgram, uprojCounterexampleProgram],
      rfl, _, rfl⟩
  have hResExt : ∀ d ∈ uprojCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → residentExtern d = true := by
    intro d hd attr hExt
    simp only [uprojCounterexampleModule, Spec.Module.ofProgram, uprojCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hNoPanic : ∀ d ∈ uprojCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → Spec.isPanicCore d.name attr = false := by
    intro d hd attr hExt
    simp only [uprojCounterexampleModule, Spec.Module.ofProgram, uprojCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hSup : (binaryBackend lookupExport).Supported uprojCounterexampleModule.program #[`main] :=
    ⟨validatedEntries_of_supported hSupEntries, hResExt⟩
  have hNoErased : NoErasedCachedCalls uprojCounterexampleModule.program := by
    intro d hd _ _
    have hCache : cachedDeclarationNames uprojCounterexampleProgram = #[] := by decide +kernel
    change d ∈ cachedDeclarationNames uprojCounterexampleProgram at hd
    rw [hCache] at hd; simp at hd
  have hDirect : DirectErasedJumpsProgram uprojCounterexampleModule.program := by
    intro d hd
    simp only [uprojCounterexampleModule, Spec.Module.ofProgram, uprojCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    intro locals _
    simp [DirectErasedJumpsCode]
    split <;> trivial
  have hNoApply : NoApplyNameCollision uprojCounterexampleModule.program := by
    intro d hd
    simp only [uprojCounterexampleModule, Spec.Module.ofProgram, uprojCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; rfl
  obtain ⟨raw, lowered, _, _, hLow, hTail, _, _, _, _, _, _⟩ :=
    installFunctions_and_route_ok_of_accepted hAcc (Fir.Compiler.validatedEntries_of_supported hSupEntries) hResExt hNoPanic hNoErased hDirect hNoApply
  let op : RuntimeOp := .usizeProj 0
  let fn : Function := {
    name := `main
    params := #[(⟨`p⟩, .object)]
    results := #[.usize]
    locals := #[(⟨`u⟩, .usize)]
    body := [.localGet ⟨`p⟩, .call (.runtime op), .localSet ⟨`u⟩, .localGet ⟨`u⟩, .ret] }
  let rawC : Fir.Wasm.Module := {
    imports := #[Fir.Wasm.runtimeImport 0 op]
    functions := #[fn]
    exports := #[`main]
    initializers := #[]
    runtimeOperations := #[op] }
  have hLowC : Fir.Wasm.lower uprojCounterexampleModule.program = .ok rawC := by
    change Fir.Wasm.lower uprojCounterexampleProgram = .ok rawC
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff]
    refine ⟨#[fn], #[], ?_, ?_, ?_, ?_, ?_⟩
    · have hDecl : lowerDeclWithClosureCandidates uprojCounterexampleProgram #[] none
          uprojCounterexampleDecl = .ok (some fn) := by
        exact gcLowerDeclCodeEq
          (code := .let { fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.usize,
                          value := .uproj 0 ⟨`p⟩ } (.return ⟨`u⟩))
          (params := [(⟨`p⟩, .object)])
          (collected := [(⟨`u⟩, .usize)])
          (refined := [(⟨`u⟩, .usize)])
          (resKind := .usize)
          rfl rfl
          (by
            have h1 : checkedAbiKind LCNF.ImpureType.usize = .ok .usize := rfl
            simp only [collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
              letValueKind, h1, Bind.bind, Except.bind, pure, Except.pure]
            rfl)
          (by simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
            applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure]; rfl)
          (by unfold compileCode finishCompileResult
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; rfl)
          rfl
      have hCache : cachedDeclarationNames uprojCounterexampleProgram = #[] := by decide +kernel
      dsimp only [Option.map]
      rw [hCache]
      change Array.filterMapM _ ([uprojCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [hDecl, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    · change Array.filterMapM _ ([uprojCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [Fir.Wasm.externalDeclarationRow, uprojCounterexampleDecl, pure, Except.pure,
        Bind.bind, Except.bind, Functor.map, Except.map]
    · intro f hf
      obtain rfl : f = uprojCounterexampleDecl := by simpa [uprojCounterexampleProgram] using hf
      decide +kernel
    · intro o ho
      have hOps1 : collectRuntimeOps #[fn] = #[op] := by
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
          fn, op]
      have hApp0 : applyFunctions uprojCounterexampleProgram uprojCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, op, Instruction.applyCountCode, Instruction.applyCount]
      have hCache : cachedDeclarationNames uprojCounterexampleProgram = #[] := by decide +kernel
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, hCache, Fir.Wasm.addDeclaredCacheOps_empty, hOps1,
        List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; rfl
    · have hOps1 : collectRuntimeOps #[fn] = #[op] := by
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
          fn, op]
      have hApp0 : applyFunctions uprojCounterexampleProgram uprojCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, op, Instruction.applyCountCode, Instruction.applyCount]
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, Fir.Wasm.loweredModule,
        hOps1, Array.append_empty]
      have hCache : cachedDeclarationNames uprojCounterexampleProgram = #[] := by decide +kernel
      have hCD : collectClosureDispatch #[op] = #[] := by
        unfold collectClosureDispatch; rw [← Array.foldl_toList]; simp [op, RuntimeOp.closureTarget?]
      have hCDs : collectClosureDescriptors #[op] = #[] := by
        unfold collectClosureDescriptors; rw [← Array.foldl_toList]; simp [op, RuntimeOp.closureDescriptor?]
      have hImpMap : #[op].mapIdx Fir.Wasm.runtimeImport = #[Fir.Wasm.runtimeImport 0 op] := rfl
      have hExpMap : #[fn].map (·.name) = #[`main] := by simp [fn]
      simp only [hCache, Fir.Wasm.addDeclaredCacheOps_empty, hCD, hCDs, hImpMap, hExpMap, rawC]
  have hRawEq : raw = rawC := Except.ok.inj (hLow.symm.trans hLowC)
  subst hRawEq
  have hNoSelfFn : ∀ i ∈ fn.body, NoDirectSelfCall fn.name i := by
    intro i hi
    simp only [fn, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [NoDirectSelfCall]
  have hLowEq : lowered = rawC := by
    have ⟨r', hL', hVR'⟩ := (Coverage.lowerWithTailCalls_success_iff uprojCounterexampleModule.program).mp ⟨lowered, hTail⟩
    have hEqR : r' = rawC := Except.ok.inj (hL'.symm.trans hLowC)
    have hT2 := Coverage.lowerWithTailCalls_eq_of_valid hLowC (hEqR ▸ hVR')
    have hEqL := Except.ok.inj (hTail.symm.trans hT2)
    rw [hEqL]
    have hMap1 : rawC.functions.map (fun f => (TailCall.rewriteFunction f).1) = rawC.functions := by
      apply Array.ext'
      simp only [rawC, Array.toList_map, List.map_cons, List.map_nil,
        tailCall_rewriteFunction_eq_of_no_self fn hNoSelfFn]
    simp [hMap1]
  subst hLowEq
  obtain ⟨selected, _, r, _, emitted, name, abi, _⟩ :=
    constructorField_helpers (.usize 0) 0 (by decide)
  exact ⟨hAcc, hSup, hNoErased, hDirect, hNoApply, rawC, r, hTail, rfl, selected, emitted, name, abi⟩

/-! ### Part 5B. USize mutation -/

/-- Regression for Gap 1b (`bugs/FIR-BUG-wasm-none-binary-linker-usize-field-ops.md`):
`main (u : usize) : object := let p : object := .ctor BoxU.mk #[]; .uset p 0 u (return p)`. -/
def usetCounterexampleDecl : LCNF.Decl .impure :=
  let u : FVarId := ⟨`u⟩
  let p : FVarId := ⟨`p⟩
  let info : LCNF.CtorInfo := ⟨`BoxU.mk, 0, 0, 1, 0⟩
  let letP : LCNF.LetDecl .impure :=
    { fvarId := p, binderName := `p, type := LCNF.ImpureType.object, value := .ctor info #[] }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.object
    params := #[{ fvarId := u, binderName := `u, type := LCNF.ImpureType.usize, borrow := false }]
    value := .code (.let letP (.uset p 0 u (.return p)))
    inlineAttr? := none }

def usetCounterexampleProgram : ImpureProgram :=
  { decls := #[usetCounterexampleDecl] }

def usetCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram usetCounterexampleProgram

private def usetBoxCtorOp : RuntimeOp :=
  .allocCtor ⟨`BoxU.mk, 0, 0, 1, 0⟩ #[] .object

private theorem usetCounterexample_accepted :
    Accepted usetCounterexampleModule `main ∧
    WasmSupported usetCounterexampleProgram := by
  have hHyg : ImpureHygiene.declHygienic usetCounterexampleDecl = true := by
    simp [ImpureHygiene.declHygienic, usetCounterexampleDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
      bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, LCNF.ImpureType.usize, LCNF.ImpureType.object]
  have hAcc : Accepted usetCounterexampleModule `main := by
    refine .of_tier1 ?_ (by decide +kernel)
    unfold Spec.checkTier1Ownership Spec.checkWith
    have hMod : Spec.checkModule .bits32 usetCounterexampleModule = true := by
      have hChk : (Spec.Check.declaration .bits32 .leanC usetCounterexampleProgram
          usetCounterexampleDecl).isOk = true := by decide +kernel
      have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC usetCounterexampleProgram = true := by
        simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
        refine ⟨⟨by decide, ?_⟩, ?_⟩
        · rw [Array.all_eq_true']; intro d hd
          simp only [usetCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hHyg
        · rw [Array.all_eq_true']; intro d hd
          simp only [usetCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hChk
      simp only [Spec.checkModule, usetCounterexampleModule, Spec.Module.ofProgram, hTyped,
        Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
      rw [Array.all_eq_true']; intro d hd
      simp only [usetCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; decide +kernel
    rw [hMod]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hCert : (Spec.RC.certify true .bits32 usetCounterexampleModule `main).isOk = true := by decide +kernel
    cases hC : Spec.RC.certify true .bits32 usetCounterexampleModule `main with
    | ok _ => rfl
    | error _ => simp [hC, Except.isOk, Except.toBool] at hCert
  have hWasmSup : WasmSupported usetCounterexampleProgram := by
    unfold WasmSupported supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    simp only [usetCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    simp only [supportedDecl, hHyg]
    decide +kernel
  exact ⟨hAcc, hWasmSup⟩

/-- The original admitted writer emits its constructor and an ordinary
setter. The setter is generated for every linker-assigned ordinal. -/
theorem usetCounterexample_fixed {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted usetCounterexampleModule `main ∧
    (binaryBackend lookupExport).Supported usetCounterexampleModule.program #[`main] ∧
    NoErasedCachedCalls usetCounterexampleModule.program ∧
    DirectErasedJumpsProgram usetCounterexampleModule.program ∧
    NoApplyNameCollision usetCounterexampleModule.program ∧
    ∃ lowered, lowerWithTailCalls usetCounterexampleModule.program = .ok lowered ∧
      lowered.runtimeOperations = #[usetBoxCtorOp, .usizeSet 0] ∧
      ResidentMutation.isSetter (.usizeSet 0) = true ∧
      ∀ ordinal, ∃ w, ResidentMutation.setterFunction ordinal (.usizeSet 0) = .ok w ∧
        w.name = ResidentMutation.setterName ordinal ∧
        w.signature = (RuntimeOp.usizeSet 0).signature := by
  have ⟨hAcc, hWasmSup⟩ := usetCounterexample_accepted
  have hSupEntries : SupportedEntries usetCounterexampleModule.program #[`main] := by
    refine ⟨hWasmSup, by simp, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨usetCounterexampleDecl,
      by simp [usetCounterexampleModule, Spec.Module.ofProgram, usetCounterexampleProgram],
      rfl, _, rfl⟩
  have hResExt : ∀ d ∈ usetCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → residentExtern d = true := by
    intro d hd attr hExt
    simp only [usetCounterexampleModule, Spec.Module.ofProgram, usetCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hNoPanic : ∀ d ∈ usetCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → Spec.isPanicCore d.name attr = false := by
    intro d hd attr hExt
    simp only [usetCounterexampleModule, Spec.Module.ofProgram, usetCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hSup : (binaryBackend lookupExport).Supported usetCounterexampleModule.program #[`main] :=
    ⟨validatedEntries_of_supported hSupEntries, hResExt⟩
  have hNoErased : NoErasedCachedCalls usetCounterexampleModule.program := by
    intro d hd _ _
    have hCache : cachedDeclarationNames usetCounterexampleProgram = #[] := by decide +kernel
    change d ∈ cachedDeclarationNames usetCounterexampleProgram at hd
    rw [hCache] at hd; simp at hd
  have hDirect : DirectErasedJumpsProgram usetCounterexampleModule.program := by
    intro d hd
    simp only [usetCounterexampleModule, Spec.Module.ofProgram, usetCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    intro locals _
    simp [DirectErasedJumpsCode]
    split <;> trivial
  have hNoApply : NoApplyNameCollision usetCounterexampleModule.program := by
    intro d hd
    simp only [usetCounterexampleModule, Spec.Module.ofProgram, usetCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; rfl
  obtain ⟨raw, lowered, _, _, hLow, hTail, _, _, _, _, _, _⟩ :=
    installFunctions_and_route_ok_of_accepted hAcc (Fir.Compiler.validatedEntries_of_supported hSupEntries) hResExt hNoPanic hNoErased hDirect hNoApply
  let opC : RuntimeOp := usetBoxCtorOp
  let opS : RuntimeOp := .usizeSet 0
  let fn : Function := {
    name := `main
    params := #[(⟨`u⟩, .usize)]
    results := #[.object]
    locals := #[(⟨`p⟩, .object)]
    body := [.call (.runtime opC), .localSet ⟨`p⟩,
             .localGet ⟨`p⟩, .localGet ⟨`u⟩, .call (.runtime opS),
             .localGet ⟨`p⟩, .ret] }
  let rawC : Fir.Wasm.Module := {
    imports := #[Fir.Wasm.runtimeImport 0 opC, Fir.Wasm.runtimeImport 1 opS]
    functions := #[fn]
    exports := #[`main]
    initializers := #[]
    runtimeOperations := #[opC, opS] }
  have hLowC : Fir.Wasm.lower usetCounterexampleModule.program = .ok rawC := by
    change Fir.Wasm.lower usetCounterexampleProgram = .ok rawC
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff]
    refine ⟨#[fn], #[], ?_, ?_, ?_, ?_, ?_⟩
    · have hDecl : lowerDeclWithClosureCandidates usetCounterexampleProgram #[] none
          usetCounterexampleDecl = .ok (some fn) := by
        exact gcLowerDeclCodeEq
          (code := .let { fvarId := ⟨`p⟩, binderName := `p, type := LCNF.ImpureType.object,
                          value := .ctor ⟨`BoxU.mk, 0, 0, 1, 0⟩ #[] }
                    (.uset ⟨`p⟩ 0 ⟨`u⟩ (.return ⟨`p⟩)))
          (params := [(⟨`u⟩, .usize)])
          (collected := [(⟨`p⟩, .object)])
          (refined := [(⟨`p⟩, .object)])
          (resKind := .object)
          rfl rfl
          (by
            have h1 : checkedAbiKind LCNF.ImpureType.object = .ok .object := rfl
            simp only [collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
              letValueKind, h1, Bind.bind, Except.bind, pure, Except.pure]
            rfl)
          (by simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
            applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure]; rfl)
          (by unfold compileCode finishCompileResult
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; rfl)
          rfl
      have hCache : cachedDeclarationNames usetCounterexampleProgram = #[] := by decide +kernel
      dsimp only [Option.map]
      rw [hCache]
      change Array.filterMapM _ ([usetCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [hDecl, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    · change Array.filterMapM _ ([usetCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [Fir.Wasm.externalDeclarationRow, usetCounterexampleDecl, pure, Except.pure,
        Bind.bind, Except.bind, Functor.map, Except.map]
    · intro f hf
      obtain rfl : f = usetCounterexampleDecl := by simpa [usetCounterexampleProgram] using hf
      decide +kernel
    · intro o ho
      have hOps2 : collectRuntimeOps #[fn] = #[opC, opS] := by
        have hNe : (opC == opS) = false := by decide
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
          fn, Std.HashSet.contains_insert, hNe]
      have hApp0 : applyFunctions usetCounterexampleProgram usetCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, opC, opS, usetBoxCtorOp, Instruction.applyCountCode, Instruction.applyCount]
      have hCache : cachedDeclarationNames usetCounterexampleProgram = #[] := by decide +kernel
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, hCache, Fir.Wasm.addDeclaredCacheOps_empty, hOps2,
        List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · decide +kernel
      · rfl
    · have hOps2 : collectRuntimeOps #[fn] = #[opC, opS] := by
        have hNe : (opC == opS) = false := by decide
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
          fn, Std.HashSet.contains_insert, hNe]
      have hApp0 : applyFunctions usetCounterexampleProgram usetCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, opC, opS, usetBoxCtorOp, Instruction.applyCountCode, Instruction.applyCount]
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, Fir.Wasm.loweredModule,
        hOps2, Array.append_empty]
      have hCache : cachedDeclarationNames usetCounterexampleProgram = #[] := by decide +kernel
      have hCD : collectClosureDispatch #[opC, opS] = #[] := by
        unfold collectClosureDispatch; rw [← Array.foldl_toList]
        simp [opC, opS, usetBoxCtorOp, RuntimeOp.closureTarget?]
      have hCDs : collectClosureDescriptors #[opC, opS] = #[] := by
        unfold collectClosureDescriptors; rw [← Array.foldl_toList]
        simp [opC, opS, usetBoxCtorOp, RuntimeOp.closureDescriptor?]
      have hImpMap : #[opC, opS].mapIdx Fir.Wasm.runtimeImport =
          #[Fir.Wasm.runtimeImport 0 opC, Fir.Wasm.runtimeImport 1 opS] := rfl
      have hExpMap : #[fn].map (·.name) = #[`main] := by simp [fn]
      simp only [hCache, Fir.Wasm.addDeclaredCacheOps_empty, hCD, hCDs, hImpMap, hExpMap, rawC]
  have hRawEq : raw = rawC := Except.ok.inj (hLow.symm.trans hLowC)
  subst hRawEq
  have hNoSelfFn : ∀ i ∈ fn.body, NoDirectSelfCall fn.name i := by
    intro i hi
    simp only [fn, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [NoDirectSelfCall]
  have hLowEq : lowered = rawC := by
    have ⟨r', hL', hVR'⟩ := (Coverage.lowerWithTailCalls_success_iff usetCounterexampleModule.program).mp ⟨lowered, hTail⟩
    have hEqR : r' = rawC := Except.ok.inj (hL'.symm.trans hLowC)
    have hT2 := Coverage.lowerWithTailCalls_eq_of_valid hLowC (hEqR ▸ hVR')
    have hEqL := Except.ok.inj (hTail.symm.trans hT2)
    rw [hEqL]
    have hMap1 : rawC.functions.map (fun f => (TailCall.rewriteFunction f).1) = rawC.functions := by
      apply Array.ext'
      simp only [rawC, Array.toList_map, List.map_cons, List.map_nil,
        tailCall_rewriteFunction_eq_of_no_self fn hNoSelfFn]
    simp [hMap1]
  subst hLowEq
  refine ⟨hAcc, hSup, hNoErased, hDirect, hNoApply, rawC, hTail, rfl, rfl, ?_⟩
  intro ordinal
  obtain ⟨_, _, _, w, _, _, _, emitted, name, abi⟩ :=
    constructorField_helpers (.usize 0) ordinal (by decide)
  exact ⟨w, emitted, name, abi⟩

/-- Exercise the full binary pipeline independently of the helper proof. -/
private def compilesClosed (m : Spec.Module) : Bool :=
  match compileBinaryArtifact m.program #[`main] with
  | .error _ => false
  | .ok art =>
      art.linked.imports.isEmpty && art.linked.runtimeOperations.isEmpty &&
        art.linked.exports.contains (binaryName `main) && (validateModule art.linked).isOk

#guard compilesClosed uprojCounterexampleModule
#guard compilesClosed usetCounterexampleModule

end Fir.Compiler.LinkCoverage
