import FirBlueprint.Targets.BinaryRoundTripUnconditional
import FirBlueprint.Targets.ResidentLinkerRefinement

/-! Preservation from immediate Nat source programs to decoded production Wasm bytes. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete
open FirBlueprint.Contracts.NatFragment
open FirBlueprint.Targets.BinaryRoundTrip FirBlueprint.Targets.WasmBinaryDecoder

namespace FirBlueprint.Targets.NatFragment

open Resident

/-- Instructions in the two resident bodies only consult the module at direct calls.
The conditional constructor checks both arms, including the cold traps. -/
private inductive Portable : Wasm.Program → Prop where
  | nil : Portable []
  | plain {i rest} (step : ∀ {α : Type} (fuel : Nat) (m n : Wasm.Module)
      (st : Wasm.Store α) (l : Wasm.Locals) (env : Wasm.HostEnv α),
      Wasm.execOne fuel m st l i env = Wasm.execOne fuel n st l i env)
      (tail : Portable rest) : Portable (i :: rest)
  | call (idx) {rest} (tail : Portable rest) : Portable (.call idx :: rest)
  | branch {t e rest} (ht : Portable t) (he : Portable e) (tail : Portable rest) :
      Portable (.iff 0 0 t e :: rest)

private theorem execCons {α : Type} {fuel} {m n : Wasm.Module} {env : Wasm.HostEnv α}
    {i : Wasm.Instruction} {rest : Wasm.Program} {st l}
    (head : Wasm.execOne fuel m st l i env = Wasm.execOne fuel n st l i env)
    (tail : ∀ st l, Wasm.exec fuel m st l rest env = Wasm.exec fuel n st l rest env) :
    Wasm.exec fuel m st l (i :: rest) env = Wasm.exec fuel n st l (i :: rest) env := by
  simp only [Wasm.exec, head]
  split <;> first | apply tail | rfl

private theorem Portable.execEq {α : Type} {m n : Wasm.Module} {env : Wasm.HostEnv α}
    {body : Wasm.Program} (h : Portable body) (fuel : Nat)
    (calls : ∀ k < fuel, ∀ i st args, Wasm.run k m i st args env = Wasm.run k n i st args env)
    (st l) : Wasm.exec fuel m st l body env = Wasm.exec fuel n st l body env := by
  induction h generalizing fuel st l with
  | nil => simp [Wasm.exec]
  | plain step _ ih => exact execCons (step ..) (ih fuel calls)
  | call i _ ih =>
    apply execCons _ (ih fuel calls)
    cases fuel with
    | zero => simp [Wasm.execOne.eq_def]
    | succ k => simp only [Wasm.execOne.eq_def, calls k (Nat.lt_succ_self k)]
  | @branch t e rest ht he tail it ie ir =>
    apply execCons _ (ir fuel calls)
    cases fuel with
    | zero => simp [Wasm.execOne.eq_def]
    | succ k =>
      have sub := fun j (lt : j < k) => calls j (Nat.lt_trans lt (Nat.lt_succ_self _))
      have choose (c : UInt32) (s l) : Wasm.exec k m s l (if c ≠ 0 then t else e) env =
          Wasm.exec k n s l (if c ≠ 0 then t else e) env := by
        split <;> first | apply it k sub | apply ie k sub
      simp only [Wasm.execOne.eq_def, choose]

/-- Each decoded row retains its calling convention. The type index is metadata,
and execution of an explicit return is independent of the encoder's trailer. -/
private def RowTransport (f g : Wasm.Function) : Prop :=
  Portable f.body ∧ ∃ pre suffix idx, f.body = pre ++ [.ret] ∧
    g = {f with typeIdx := idx, body := pre ++ .ret :: suffix}

/-- All fuel-bounded calls agree, including invalid indices. Induction on fuel
handles calls from either row without assuming that a callee terminates. -/
private theorem runTransport {α : Type} {m n : Wasm.Module} (hm : m.imports = [])
    (hn : n.imports = []) (rows : ∀ i : Nat, match m.funcs[i]?, n.funcs[i]? with
      | some f, some g => RowTransport f g | none, none => True | _, _ => False)
    (env : Wasm.HostEnv α) (fuel i st args) :
    Wasm.run fuel m i st args env = Wasm.run fuel n i st args env := by
  induction fuel using Nat.strongRecOn generalizing i st args with
  | ind fuel ih =>
    have tail (j s vs) : Wasm.runTail fuel m j s vs env = Wasm.runTail fuel n j s vs env := by
      cases fuel with
      | zero => simp [Wasm.runTail]
      | succ k => simpa only [Wasm.runTail] using ih k (Nat.lt_succ_self k) j s vs
    simp only [Wasm.run, hm, hn, List.getElem?_nil, List.length_nil, Nat.sub_zero]
    specialize rows i
    cases a : m.funcs[i]? <;> cases b : n.funcs[i]? <;> simp only [a, b] at rows ⊢
    obtain ⟨portable, pre, suffix, idx, endRet, rfl⟩ := rows
    have body (s l) : Wasm.exec fuel m s l _ env =
        Wasm.exec fuel n s l (pre ++ .ret :: suffix) env :=
      (portable.execEq fuel ih s l).trans (endRet ▸ (exec_return_suffix fuel s l pre suffix).symm)
    simp only [Wasm.Function.numParams, Wasm.Function.toLocals, body, tail]

local macro "plainStep" : tactic => `(tactic|
  apply Portable.plain (by intro α fuel m n st l env; cases fuel <;> simp only [Wasm.execOne.eq_def]))

private theorem portableHelper : Portable physicalHelper.body := by
  unfold physicalHelper natAddResidentEntry ResidentPrimitives.immediateNaturalPairTest
    ResidentPrimitives.immediateNaturalPayload
  simp only [List.cons_append, List.nil_append]
  repeat' first | exact Portable.nil | apply Portable.branch | plainStep

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}

private theorem entryTape {bindings source borrowed produced code tape}
    (layout : CodeLayout bindings source borrowed produced code tape) :
    Portable (tape.map (replaceCall source 1)) ∧
    ∃ pre, tape.map (replaceCall source 1) = pre ++ [.ret] := by
  induction layout with
  | ret =>
    simp only [List.map_cons, List.map_nil, replaceCall]
    exact ⟨by plainStep; plainStep; exact .nil, ⟨[_], rfl⟩⟩
  | literal value found imported next ih =>
    obtain ⟨tail, pre, last⟩ := ih
    simp only [List.map_cons, replaceCall, imported, Option.map_some, runtimeImport]
    exact ⟨by plainStep; plainStep; exact tail, ⟨_ :: _ :: pre, by rw [last]; rfl⟩⟩
  | add value _ _ left right found imported next ih =>
    obtain ⟨tail, pre, last⟩ := ih
    simp only [List.map_cons, replaceCall, imported, Option.map_some, additionImport, beq_self_eq_true, ite_true]
    exact ⟨by plainStep; plainStep; apply Portable.call; plainStep; exact tail,
      ⟨_ :: _ :: _ :: _ :: pre, by rw [last]; rfl⟩⟩

open private closedLookups localLookup closedFit controlsFit controlFits
  from FirBlueprint.Targets.BinaryRoundTripUnconditional
open private IndexAgreement.mk signatures globalRows memoryExportName small
  from FirBlueprint.Targets.BinaryRoundTrip

private theorem uniqueRows (p : EntryProfile program entryName) (k : AbiKind) :
    ((linked p k).functions.toList.map Fir.Wasm.Function.name).Nodup := by
  rw [functionRows]
  change [entryName, ``Nat.add].Nodup
  simp [p.distinct]

private theorem indices (p : EntryProfile program entryName) (k : AbiKind) :
    ModuleIndexAgreement (linked p k) := by
  obtain ⟨calls, names⟩ := closedLookups _ rfl (uniqueRows p k)
  constructor
  · intro f _
    exact IndexAgreement.mk (localLookup f) calls
  · intro name mem
    obtain rfl : name = entryName := by simpa only [show (linked p k).exports.toList = [entryName] from rfl,
      List.mem_singleton] using mem
    have first : (linked p k).functions.findIdx? (·.name == name) = some 0 := by
      rw [functionRows, show #[user p k, addHelper] = #[user p k] ++ #[addHelper] from rfl,
        Array.findIdx?_append]
      simp [show (user p k).name = name from rfl]
    exact ⟨0, first, (names name).trans first⟩

private theorem entryControls {borrowed produced code} (h : SourceCode borrowed produced code) :
    controlsFit 0 ((symbolicBody code).map replaceLiteral) := by
  induction h with
  | ret => simp [symbolicBody, replaceLiteral, controlsFit, controlFits]
  | literal value _ _ ih | add value _ _ _ _ ih =>
    simp [symbolicBody, value, replaceLiteral, controlsFit, controlFits, ih]

attribute [local cbv_eval] controlFits.eq_def controlsFit.eq_def
  instructionsByteBound.eq_def instructionByteBound.eq_def

open private firstRule from FirBlueprint.Targets.ResidentLinkerRefinementPass
open private natAddCallSiteRewriteFor natAddCallSiteBody boxImmediatePayload from Fir.Wasm.Emit.ResidentBigNumeric
open private rewriteInstructionsBatch rewriteInstructionBatch from Fir.Wasm.Emit.ResidentLinker
local instance : ReflBEq CallTarget where
  rfl := by
    intro a
    cases a with
    | declaration name => exact beq_self_eq_true name
    | runtime op => exact beq_self_eq_true op

local instance : LawfulBEq CallTarget where
  eq_of_beq := by
    intro a b eq
    cases a <;> cases b
    · exact congrArg CallTarget.declaration (eq_of_beq eq)
    · contradiction
    · contradiction
    · exact congrArg CallTarget.runtime (eq_of_beq eq)

local macro "expandHelper" : tactic => `(tactic|
  simp only [addHelper, firstRule, natAddCallSiteRewriteFor, natAddCallSiteBody,
    Fir.Wasm.Emit.ResidentBigNumeric.immediateNaturalPayload, boxImmediatePayload,
    rewriteInstructionsBatch, rewriteInstructionBatch, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, Std.HashMap.getD_insert_self])

private theorem helperControls : controlsFit 0 addHelper.body := by
  expandHelper
  cbv

/-- Source-computable code-section budget from the round-trip theorem. Each
local declaration and lowered opcode contributes its encoder size bound. -/
def natFragmentCodeByteBound (program : Fir.LeanIR.ImpureProgram) (name : Name) : Nat :=
  match (program.findDecl? name).map (fun d => d.value) with
  | some (LCNF.DeclValue.code c) => 5 + (12 + 2 * (Fir.LeanIR.ImpureHygiene.codeBinders c).length +
      instructionsByteBound ((symbolicBody c).map replaceLiteral) + functionByteBound addHelper)
  | _ => 0

private theorem entrySize (p : EntryProfile program entryName) (k : AbiKind) :
    natFragmentCodeByteBound program entryName =
      5 + (functionByteBound (user p k) + functionByteBound addHelper) := by
  simp [natFragmentCodeByteBound, p.findEntry, p.entryCode, functionByteBound, user,
    rewriteUser, EntryProfile.symbolicFunction, objectRows]

private theorem instructionSizes (p : EntryProfile program entryName) (k : AbiKind)
    (code : natFragmentCodeByteBound program entryName < 2 ^ 32) :
    ModuleInstructionsFit (linked p k) := by
  rw [entrySize p k] at code
  intro f hf
  have count : (linked p k).functions.size < 2 ^ 32 := by
    rw [functionRows]
    exact (by decide : 2 < 2 ^ 32)
  refine closedFit _ _ rfl ?_ count (closedLookups _ rfl (uniqueRows p k)).1 ?_
  all_goals rw [functionRows] at hf
  all_goals change f ∈ [user p k, addHelper] at hf
  all_goals rcases List.mem_cons.mp hf with rfl | hf
  · have params : (user p k).params.size = 2 := rfl
    simp only [functionByteBound] at code
    rw [params]
    omega
  · obtain rfl := List.mem_singleton.mp hf
    change 7 < 2 ^ 32
    decide
  · exact entryControls p.sourceCode
  · obtain rfl := List.mem_singleton.mp hf
    exact helperControls

private theorem sectionSizes (p : EntryProfile program entryName) (k : AbiKind)
    (nameSize : 16 + entryName.toString.toUTF8.size < 2 ^ 32)
    (code : natFragmentCodeByteBound program entryName < 2 ^ 32) : ModuleByteBounds (linked p k) := by
  constructor
  · change 5 + ((signatures (linked p k)).map _).sum < 2 ^ 32
    simp only [signatures, functionRows, show (linked p k).imports = #[] from rfl]
    simp only [List.map_nil, List.nil_append, List.map_cons, List.sum_cons, List.sum_nil,
      Fir.Wasm.Function.signature, Array.size_map]
    change 33 < 2 ^ 32
    decide
  · change 5 < 2 ^ 32; decide
  · rw [functionRows]; exact (by decide : 15 < 2 ^ 32)
  · simp [small, globalRows, Fir.Wasm.Module.cacheGlobalKinds,
      show (linked p k).initializers = #[] from rfl, show (linked p k).globals = #[] from rfl]
  · change 5 + (11 + entryName.toString.toUTF8.size + 0) + 0 < 2 ^ 32
    omega
  · rw [entrySize p k] at code
    simpa [small, functionRows] using code
  · change 5 < 2 ^ 32; decide

private theorem terminalOfRet {f : Fir.Wasm.Function} (m : Fir.Wasm.Module)
    (last : f.body.getLast? = some .ret) : FirTalos.functionTerminal m f = [] := by
  unfold FirTalos.functionTerminal
  simp only [last, ite_self]
  split <;> rfl

private theorem entryLast {borrowed produced code} (h : SourceCode borrowed produced code) :
    ((symbolicBody code).map replaceLiteral).getLast? = some .ret := by
  induction h with
  | ret => rfl
  | literal value _ _ ih | add value _ _ _ _ ih =>
    simp [symbolicBody, value, List.getLast?_cons, ih]

open private adaptLinked multiStepResult multiStepExportName from FirBlueprint.Targets.ResidentLinkerRefinement
open private validationExternals from Fir.Validation.LCNF

private theorem decodedTransport (p : EntryProfile program entryName) (k : AbiKind)
    {tape : Wasm.Program} (layout : CodeLayout p.bindings (p.symbolic k)
      [p.left.fvarId.name, p.right.fvarId.name] [] p.code tape)
    {target : FirTalos.AdaptedModule} (adapt : FirTalos.adapt (linked p k) = .ok target)
    (phys : target.wasmModule = physicalModule p (tape.map (replaceCall (p.symbolic k) 1)))
    (valid : validateModule (linked p k) = .ok ())
    (nameSize : 16 + entryName.toString.toUTF8.size < 2 ^ 32)
    (code : natFragmentCodeByteBound program entryName < 2 ^ 32) :
    ∃ bytes decoded, Fir.Wasm.Emit.encodeValidated (linked p k) = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk Fir.Wasm.Emit.header ∧ decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = [] ∧ decoded.findExport entryName.toString = some 0 ∧
      ∀ (env : Wasm.HostEnv Host) fuel i st args,
        Wasm.run fuel target.wasmModule i st args env = Wasm.run fuel decoded i st args env := by
  obtain ⟨bytes, decoded, encoded, header, dec, imports, exports, len, row⟩ :=
    decodeModule_encodeValidated _ _ valid adapt (indices p k) (instructionSizes p k code)
      (sectionSizes p k nameSize code) (.inl rfl)
  rw [phys] at imports exports len row ⊢
  let body := tape.map (replaceCall (p.symbolic k) 1)
  let m := physicalModule p body
  have atRow (i : Nat) (f : Wasm.Function) (fn : Fir.Wasm.Function)
      (hf : m.funcs[i]? = some f) (hfn : (linked p k).functions[i]? = some fn)
      (last : fn.body.getLast? = some .ret) (portable : Portable f.body)
      (ends : ∃ pre, f.body = pre ++ [.ret]) :
      ∃ g, decoded.funcs[i]? = some g ∧ RowTransport f g := by
    obtain ⟨fn', prog, flow, hf', _, _, hbody, hg⟩ := row i f hf
    obtain rfl := Option.some.inj (hf'.symm.trans hfn)
    rw [terminalOfRet _ last, List.append_nil] at hbody
    obtain ⟨pre, fin⟩ := ends
    exact ⟨_, hg, portable, pre, _, _, fin, by rw [← hbody, fin, List.append_assoc]; rfl⟩
  obtain ⟨hport, hpre⟩ := entryTape layout
  obtain ⟨entry, entryAt, entryRel⟩ := atRow 0 (p.physicalFunction body) (user p k) rfl
    (by rw [functionRows]; rfl) (entryLast p.sourceCode) hport hpre
  obtain ⟨helper, helperAt, helperRel⟩ := atRow 1 physicalHelper addHelper rfl
    (by rw [functionRows]; rfl) (by unfold addHelper; rw [List.getLast?_append]; rfl)
    portableHelper ⟨physicalHelper.body.dropLast, rfl⟩
  refine ⟨bytes, decoded, encoded, header, dec, imports, ?_, ?_⟩
  · simp [Wasm.Module.findExport, exports, physicalModule]
  · apply runTransport rfl imports
    intro i
    match i with
    | 0 => simp only [entryAt]; exact entryRel
    | 1 => simp only [helperAt]; exact helperRel
    | i+2 =>
      have size : decoded.funcs.length = 2 := len
      rw [List.getElem?_eq_none (by omega : decoded.funcs.length ≤ i+2)]
      trivial

/-- Compile and encode once. Every admitted evaluation then terminates on
those exact decoded bytes with the same tagged result and unchanged store.
The two source-side bounds cover the variable-size export and code sections. -/
theorem natFragmentWasmBytesPreservation (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (nameSize : 16 + entryName.toString.toUTF8.size < 2 ^ 32)
    (codeSize : natFragmentCodeByteBound program entryName < 2 ^ 32) :
    ∃ (symbolic linked : Fir.Wasm.Module) (bytes : ByteArray) (decoded : Wasm.Module),
      lowerSupported program = .ok symbolic ∧ Resident.link symbolic = linked ∧
      (∀ {a b result}, evalNamed program entryName a b = some result → linkImmediate symbolic = .ok linked) ∧
      validateModule linked = .ok () ∧ Fir.Wasm.Emit.encodeValidated linked = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ∧
      decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] ∧
      decoded.findExport entryName.toString = some 0 ∧
      ∀ (s : Wasm.Store Host) (a b result : Nat), a ≤ maxImmediatePayload → b ≤ maxImmediatePayload →
        evalNamed program entryName a b = some result →
        (∀ runtime, ∃ final, Fir.LeanIR.Impure.ExecEvaluates validationExternals
          (Fir.LeanIR.Impure.initialState program entryName #[natAddTaggedValue a, natAddTaggedValue b] runtime)
          (FirTalos.Correctness.ReturnedObservation final (natAddTaggedValue result))) ∧
        Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 s [.i32 (word b), .i32 (word a)]
          (fun final vs => final = s ∧ vs = [.i32 (word result)]) := by
  obtain ⟨p⟩ := entryProfile source canonical
  obtain ⟨k, compat, lowered⟩ := p.lowered
  obtain ⟨_, tape, _, _, layout⟩ := p.adapted k compat
  obtain ⟨target, adapt, phys⟩ := adaptLinked p k compat layout
  obtain ⟨symbolic, _, _, linked, target', lower', _, _, _, link, checked, _, valid, adapt', _, _, _, runs⟩ :=
    natFragmentResidentLinkedPreservation source canonical
  obtain rfl := Except.ok.inj (lowered.symm.trans lower')
  subst linked
  obtain rfl := Except.ok.inj (adapt.symm.trans adapt')
  obtain ⟨bytes, decoded, enc, header, dec, closed, exported, runEq⟩ :=
    decodedTransport p k layout adapt phys valid nameSize codeSize
  refine ⟨_, _, bytes, decoded, lowered, rfl, @checked, valid, enc, header, dec, closed, exported, ?_⟩
  intro s a b result ha hb evaluated
  obtain ⟨src, ⟨fuel, runs⟩⟩ := runs s a b result ha hb evaluated
  exact ⟨src, fuel, fun k hk => by simpa only [← runEq] using runs k hk⟩

open private multiStepSource multiStepCanonical multiStepEntry
  from FirBlueprint.Targets.NatFragmentMultiStep

/-- The compiler, checked resident linker, encoder and decoder agree on one artifact. -/
structure MultiStepWasmArtifact (symbolic linked : Fir.Wasm.Module) (bytes : ByteArray)
    (decoded : Wasm.Module) : Prop where
  lower : lowerSupported multiStepProgram = .ok symbolic
  link : linkImmediate symbolic = .ok linked
  valid : validateModule linked = .ok ()
  encode : Fir.Wasm.Emit.encodeValidated linked = .ok bytes
  header : bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]
  decode : decodeWasmModule bytes = .ok decoded
  closed : decoded.imports = []
  exported : decoded.findExport "natFragmentMultiStep" = some 0

private theorem multiStepSize : natFragmentCodeByteBound multiStepProgram `natFragmentMultiStep < 2 ^ 32 := by
  have found : multiStepProgram.findDecl? `natFragmentMultiStep = some multiStepEntry := rfl
  simp only [natFragmentCodeByteBound, found, Option.map_some]
  unfold functionByteBound
  expandHelper
  cbv

theorem multiStepNatFragmentWasmBytes :
    ∃ symbolic linked bytes decoded, MultiStepWasmArtifact symbolic linked bytes decoded ∧
      ∀ (s : Wasm.Store Host) (a b : Nat), (a + b) + (a + 1) ≤ maxImmediatePayload →
        Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 s [.i32 (word b), .i32 (word a)]
          (fun final vs => final = s ∧ vs = [.i32 (UInt32.ofNat (2 * ((a + b) + (a + 1)) + 1))]) := by
  obtain ⟨symbolic, linked, bytes, decoded, lower, _, link, valid, enc, header, dec, closed, exported, run⟩ :=
    natFragmentWasmBytesPreservation multiStepSource multiStepCanonical
      (by rw [multiStepExportName]; decide) multiStepSize
  refine ⟨symbolic, linked, bytes, decoded, ⟨lower, link (multiStepResult 10 15 (by decide)), valid,
    enc, header, dec, closed, multiStepExportName ▸ exported⟩, ?_⟩
  intro s a b fits
  simpa only [word, Nat.mul_comm ((a+b)+(a+1)) 2] using
    (run s a b _ (by omega) (by omega) (multiStepResult a b fits)).2

theorem multiStepNatFragmentWasmBytes_10_15 :
    ∃ symbolic linked bytes decoded, MultiStepWasmArtifact symbolic linked bytes decoded ∧
      ∀ s : Wasm.Store Host, Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 s
        [.i32 31, .i32 21] (fun final vs => final = s ∧ vs = [.i32 73]) := by
  obtain ⟨symbolic, linked, bytes, decoded, artifact, run⟩ := multiStepNatFragmentWasmBytes
  exact ⟨symbolic, linked, bytes, decoded, artifact, fun s => run s 10 15 (by decide)⟩

theorem multiStepNatFragmentWasmBytes_max :
    ∃ symbolic linked bytes decoded, MultiStepWasmArtifact symbolic linked bytes decoded ∧
      ∀ s : Wasm.Store Host, Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 s
        [.i32 4294967293, .i32 1] (fun final vs => final = s ∧ vs = [.i32 4294967295]) := by
  obtain ⟨symbolic, linked, bytes, decoded, artifact, run⟩ := multiStepNatFragmentWasmBytes
  exact ⟨symbolic, linked, bytes, decoded, artifact, fun s => run s 0 2147483646 (by decide)⟩

end FirBlueprint.Targets.NatFragment
