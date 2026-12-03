import FirBlueprint.Targets.BinaryRoundTrip
import FirBlueprint.Targets.NatAddResidentLinkedUnconditional

set_option autoImplicit false

namespace FirBlueprint.Targets.BinaryRoundTrip

open WasmBinaryDecoder

open Lean Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Correctness
open FirTalos.Concrete (Host)
open private validationExternals from Fir.Validation.LCNF
open private linkedCandidate linkedByProduction validated_symbolicNatAdd toString_eval
  from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private inlineBoxImmediate from FirBlueprint.Targets.NatAddResidentLinked

-- Capture the executable encoder output as constructor data. The kernel
-- checks decoding and execution of this byte witness.
set_option maxRecDepth 8192 in
private def natAddBytes : ByteArray := by
  run_tac
    let program ← Fir.Compiler.Lcnf.Reify.readDefinition ``natAddProgram
    let .ok symbolic := lowerSupported program | throwError "Nat.add lowering failed"
    let .ok linked := ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic
      | throwError "Nat.add resident linking failed"
    let .ok bytes := Fir.Wasm.Emit.encodeValidated linked | throwError "Nat.add encoding failed"
    let list ← Meta.mkListLit (mkConst ``UInt8) (bytes.data.toList.map toExpr)
    let array := mkApp2 (mkConst ``List.toArray [Level.zero]) (mkConst ``UInt8) list
    (← Elab.Tactic.getMainGoal).assign (mkApp (mkConst ``ByteArray.mk) array)

set_option maxRecDepth 8192 in
private def natAddDecoded : Wasm.Module := by
  run_tac
    let .ok decoded := decodeWasmModule natAddBytes | throwError "Nat.add binary decoding failed"
    let term ← Lean.ofExcept <| Lean.Parser.runParserCategory (← getEnv) `term
      ((repr decoded).pretty 1000000)
    let witness ← Elab.Term.elabTermEnsuringType term (mkConst ``Wasm.Module)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    (← Elab.Tactic.getMainGoal).assign (← instantiateMVars witness)

-- The generic opcode matcher is wide. Use its small kernel equations on
-- the opcode subset exercised by the resident Nat.add binary.
open private decodeInstr_unreachable decodeInstr_ret decodeInstr_i32
  from FirBlueprint.Targets.BinaryRoundTrip
open private readMemArg from FirBlueprint.Targets.WasmBinaryDecoder

attribute [local cbv_opaque] decodeInstr
attribute [local cbv_eval] decodeInstr_unreachable decodeInstr_ret decodeInstr_i32

@[local cbv_eval] private theorem decodeInstr_eqz (input : List UInt8) :
    decodeInstr 0x45 input = .ok (.eqz, input) := rfl

@[local cbv_eval] private theorem decodeInstr_eq (input : List UInt8) :
    decodeInstr 0x46 input = .ok (.eq, input) := rfl

@[local cbv_eval] private theorem decodeInstr_ne (input : List UInt8) :
    decodeInstr 0x47 input = .ok (.ne, input) := rfl

@[local cbv_eval] private theorem decodeInstr_ltU (input : List UInt8) :
    decodeInstr 0x49 input = .ok (.ltU, input) := rfl

@[local cbv_eval] private theorem decodeInstr_add (input : List UInt8) :
    decodeInstr 0x6a input = .ok (.add, input) := rfl

@[local cbv_eval] private theorem decodeInstr_sub (input : List UInt8) :
    decodeInstr 0x6b input = .ok (.sub, input) := rfl

@[local cbv_eval] private theorem decodeInstr_mul (input : List UInt8) :
    decodeInstr 0x6c input = .ok (.mul, input) := rfl

@[local cbv_eval] private theorem decodeInstr_and (input : List UInt8) :
    decodeInstr 0x71 input = .ok (.and, input) := rfl

@[local cbv_eval] private theorem decodeInstr_shrU (input : List UInt8) :
    decodeInstr 0x76 input = .ok (.shrU, input) := rfl

@[local cbv_eval] private theorem decodeInstr_orI64 (input : List UInt8) :
    decodeInstr 0x84 input = .ok (.orI64, input) := rfl

@[local cbv_eval] private theorem decodeInstr_shlI64 (input : List UInt8) :
    decodeInstr 0x86 input = .ok (.shlI64, input) := rfl

@[local cbv_eval] private theorem decodeInstr_wrapI64 (input : List UInt8) :
    decodeInstr 0xa7 input = .ok (.wrapI64, input) := rfl

@[local cbv_eval] private theorem decodeInstr_extendUI32 (input : List UInt8) :
    decodeInstr 0xad input = .ok (.extendUI32, input) := rfl

@[local cbv_eval] private theorem decodeInstr_br (input : List UInt8) :
    decodeInstr 0x0c input = (Wasm.Instruction.br <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_call (input : List UInt8) :
    decodeInstr 0x10 input = (Wasm.Instruction.call <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_localGet (input : List UInt8) :
    decodeInstr 0x20 input = (Wasm.Instruction.localGet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_localSet (input : List UInt8) :
    decodeInstr 0x21 input = (Wasm.Instruction.localSet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_globalGet (input : List UInt8) :
    decodeInstr 0x23 input = (Wasm.Instruction.globalGet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_globalSet (input : List UInt8) :
    decodeInstr 0x24 input = (Wasm.Instruction.globalSet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_load32 (input : List UInt8) :
    decodeInstr 0x28 input = (Wasm.Instruction.load32 <$> readMemArg : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_store32 (input : List UInt8) :
    decodeInstr 0x36 input = (Wasm.Instruction.store32 <$> readMemArg : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_constI64 (input : List UInt8) :
    decodeInstr 0x42 input = (Wasm.Instruction.constI64 <$> decodeS64 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_memorySize (input : List UInt8) :
    decodeInstr 0x3f input = ((do expectByte 0; pure Wasm.Instruction.memorySize) :
      WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_memoryGrow (input : List UInt8) :
    decodeInstr 0x40 input = ((do expectByte 0; pure Wasm.Instruction.memoryGrow) :
      WasmBinaryDecoder.Parser _) input := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
set_option cbv.maxSteps 10000000 in
private theorem natAdd_decode : decodeWasmModule natAddBytes = .ok natAddDecoded := by
  cbv

private def natAddColdBranch : Wasm.Program := [.localGet 3, .localGet 4, .call 22, .localSet 6]

private def natAddEntryPrefix : Wasm.Program :=
  (natAddResidentEntry natAddColdBranch natAddColdBranch).body.dropLast

set_option maxRecDepth 8192 in
private theorem natAdd_decodedEntry :
    natAddDecoded.funcs[0]? = some
      { natAddResidentEntry natAddColdBranch natAddColdBranch with
        typeIdx := some 0
        body := natAddEntryPrefix ++ [.ret, .unreachable] } := by
  cbv

private theorem natAddBytes_wp
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {store : Wasm.Store α} {entry : Nat} {suffix : Wasm.Program} {typeIdx : Option Nat}
    (noImport : m.imports[entry]? = none)
    (found : m.funcs[entry - m.imports.length]? = some
      { natAddResidentEntry natAddColdBranch natAddColdBranch with
        typeIdx, body := natAddEntryPrefix ++ .ret :: suffix })
    (left right : Nat) (sumFits : left + right ≤ maxImmediatePayload) :
    Wasm.TerminatesWith env m entry store
      [natAddImmediateWord right (by omega), natAddImmediateWord left (by omega)]
      (fun final values => final = store ∧
        values = [natAddImmediateWord (left + right) sumFits]) := by
  have leftFits : left ≤ maxImmediatePayload := by omega
  have rightFits : right ≤ maxImmediatePayload := by omega
  have leftTag : 1 &&& UInt32.ofNat (Word32.encodeImmediate left leftFits).value = 1 := by
    rw [UInt32.and_comm, Word32.encodeImmediate_and_one]
  have rightTag : 1 &&& UInt32.ofNat (Word32.encodeImmediate right rightFits).value = 1 := by
    rw [UInt32.and_comm, Word32.encodeImmediate_and_one]
  have leftDecode := Word32.encodeImmediate_shr_one left leftFits
  have rightDecode := Word32.encodeImmediate_shr_one right rightFits
  have sumLt : UInt32.ofNat (left + right) < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt']
    · change left + right < 2147483648
      unfold maxImmediatePayload at sumFits
      omega
    · change left + right < 4294967296
      unfold maxImmediatePayload at sumFits
      omega
  apply terminatesWith_of_wp_return_suffix
    (f := { natAddResidentEntry natAddColdBranch natAddColdBranch with typeIdx })
    (beforeReturn := natAddEntryPrefix) noImport found
  simp only [natAddEntryPrefix, natAddColdBranch, natAddResidentEntry, List.dropLast,
    Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.map_cons, List.map_nil, natAddImmediateWord,
    FirTalos.Concrete.ResidentPrimitives.immediateNaturalPairTest,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.wp_const_cons,
    Wasm.wp_and_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceLT, ↓reduceIte, leftTag, rightTag]
  apply Wasm.wp_iff_cons (c := 1) rfl
  rw [ite_eq_left (show (1 : UInt32) ≠ 0 by decide)]
  simp only [FirTalos.Concrete.ResidentPrimitives.immediateNaturalPayload,
    List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons,
    Wasm.wp_shrU_cons, show (1 % 32 : UInt32) = 1 from rfl,
    Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get,
    Wasm.Locals.set?, List.length_cons, List.length_nil, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceLT, ↓reduceIte, leftDecode, rightDecode,
    FirTalos.Concrete.ResidentNat.uint32_ofNat_add_comm left right, ite_eq_left sumLt]
  apply Wasm.wp_iff_cons (c := 1) rfl
  rw [ite_eq_left (show (1 : UInt32) ≠ 0 by decide)]
  simp [Wasm.Function.numParams, FunctionBodyPost]
  simpa using inlineBoxImmediate (left + right) sumFits

attribute [local cbv_eval] toString_eval

private theorem natAdd_decodedImports : natAddDecoded.imports = [] := by cbv

private theorem natAdd_decodedExport :
    natAddDecoded.findExport natAddDeclaration.name.toString = some 0 := by cbv

set_option maxRecDepth 8192 in
private theorem natAdd_byteSize : natAddBytes.size = 3722 := by cbv

set_option maxRecDepth 8192 in
private theorem natAdd_artifactHeader :
    natAddBytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] := by
  cbv

/-- The captured resident Nat.add binary preserves immediate addition after decoding. -/
theorem natAddDecodedArtifactPreservation :
    ∃ (symbolic linked : Fir.Wasm.Module) (bytes : ByteArray) (decoded : Wasm.Module) (entry : Nat),
      lowerSupported natAddProgram = .ok symbolic ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      bytes = natAddBytes ∧
      bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ∧
      decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = [] ∧
      decoded.findExport natAddDeclaration.name.toString = some entry ∧
      ∀ (runtime : RuntimeState) (left right : Nat) (sumFits : left + right ≤ 2147483647)
        (observation : Observation) (value : Value),
        ExecEvaluates validationExternals
          (initialState natAddProgram natAddDeclaration.name
            #[natAddTaggedValue left, natAddTaggedValue right] runtime) observation →
        observation.outcome = .returned value →
        value = natAddTaggedValue (left + right) ∧ observation.heap = runtime.heap ∧
        Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) decoded entry
          (FirTalos.Concrete.initialStore linked decoded)
          [natAddImmediateWord right (by change right ≤ 2147483647; omega),
            natAddImmediateWord left (by change left ≤ 2147483647; omega)]
          (fun final values =>
            final = FirTalos.Concrete.initialStore linked decoded ∧
            values = [natAddImmediateWord (left + right) sumFits]) := by
  obtain ⟨kind, compatible, lowered, valid⟩ := validated_symbolicNatAdd
  refine ⟨_, _, natAddBytes, natAddDecoded, 0, lowered, linkedByProduction kind compatible valid,
    rfl, natAdd_artifactHeader, natAdd_decode, natAdd_decodedImports,
    natAdd_decodedExport, ?_⟩
  intro runtime left right sumFits observation value evaluated returned
  obtain ⟨expected, ⟨_, final, run, done⟩, outcome, heap⟩ :=
    natAddResidentSourceObservation runtime left right sumFits
  obtain ⟨_, final', run', done'⟩ := evaluated
  have finalEq : final = final' := ExecSteps.final_eq_of_done run done run' done'
  have observationEq : expected = observation :=
    ExecResult.done.inj (done.symm.trans (finalEq ▸ done'))
  subst observation
  refine ⟨Outcome.returned.inj (returned.symm.trans outcome), heap, ?_⟩
  exact natAddBytes_wp (by simp [natAdd_decodedImports])
    (by simpa only [natAdd_decodedImports, List.length_nil, Nat.sub_zero] using natAdd_decodedEntry)
    left right sumFits

/-- The captured 3,722-byte module returns the tagged representation of 42 for 20 and 22. -/
theorem natAddDecodedArtifact_20_22 :
    ∃ (symbolic linked : Fir.Wasm.Module) (bytes : ByteArray) (decoded : Wasm.Module) (entry : Nat),
      lowerSupported natAddProgram = .ok symbolic ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      bytes = natAddBytes ∧ bytes.size = 3722 ∧
      decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] ∧
      decoded.findExport natAddDeclaration.name.toString = some entry ∧
      Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) decoded entry
        (FirTalos.Concrete.initialStore linked decoded) [.i32 45, .i32 41]
        (fun final values =>
          final = FirTalos.Concrete.initialStore linked decoded ∧ values = [.i32 85]) := by
  obtain ⟨symbolic, linked, bytes, decoded, entry, lowered, linkedOk, sameBytes, _, decodedOk,
    imports, exported, preserved⟩ := natAddDecodedArtifactPreservation
  subst bytes
  obtain ⟨_, evaluated, returned, _⟩ := natAddResidentSourceObservation {} 20 22 (by decide)
  exact ⟨symbolic, linked, natAddBytes, decoded, entry, lowered, linkedOk, rfl,
    natAdd_byteSize, decodedOk, imports, exported,
    (preserved {} 20 22 (by decide) _ _ evaluated returned).2.2⟩

section ProductionIndices

open private Fir.Wasm.Emit.Context from Fir.Wasm.Emit.Binary

open private EncodeIndex EncodeIndex.callTargets EncodeIndex.functionTargets Context Context.module
  Context.function Context.labels Context.index Context.localIndices buildLocalIndex buildEncodeIndex insertCallTarget
  findLabelIndex? from Fir.Wasm.Emit.Binary
open private functionEncodeContext IndexAgreement IndexAgreement.mk InstructionsFit InstructionFits
  FitsIndex pushLabel findLabelIndex_eq signatures globalRows memoryExportName encoderFunctionFlow
  from FirBlueprint.Targets.BinaryRoundTrip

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

private def keepIndex {κ : Type} [BEq κ] [Hashable κ] (m : Std.HashMap κ Nat) (k : κ) (n : Nat) :=
  if m.contains k then m else m.insert k n

private def numberKeys {α κ : Type} [BEq κ] [Hashable κ] (key : α → κ) :
    List α → Nat → Std.HashMap κ Nat → Std.HashMap κ Nat
  | [], _, table => table
  | x :: xs, n, table => numberKeys key xs (n + 1) (keepIndex table (key x) n)

private theorem keepIndex_get {κ : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]
    (m : Std.HashMap κ Nat) (key q : κ) (n : Nat) :
    (keepIndex m key n).get? q = (m.get? q <|> (if key == q then some n else none)) := by
  by_cases same : key = q
  · subst q
    have eq : m.contains key = (m.get? key).isSome := Std.HashMap.contains_eq_isSome_getElem?
    unfold keepIndex
    rw [eq]
    cases h : m.get? key <;> simp; exact h
  · by_cases present : m.contains key <;> simp [keepIndex, present, same, Std.HashMap.getElem?_insert]

private theorem numberKeys_get {α κ : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]
    (key : α → κ) (xs : List α) (n : Nat) (m : Std.HashMap κ Nat) (q : κ) :
    (numberKeys key xs n m).get? q =
      (m.get? q <|> (xs.findIdx? (fun x => key x == q)).map (n + ·)) := by
  induction xs generalizing n m with
  | nil => simp [numberKeys]
  | cons x xs ih =>
    rw [numberKeys, ih, keepIndex_get, List.findIdx?_cons]
    cases m.get? q <;> cases key x == q <;> cases xs.findIdx? (fun x => key x == q) <;>
      simp [Nat.add_comm, Nat.add_left_comm]

private theorem localLookup (fn : Fir.Wasm.Function) (id : FVarId) :
    (buildLocalIndex fn).get? id.name = FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) id := by
  let key := fun p : FVarId × AbiKind => p.1.name
  have fold (xs : List (FVarId × AbiKind)) (m : Std.HashMap Name Nat) (n : Nat) :
      (xs.foldl (fun (t, i) x => (keepIndex t (key x) i, i+1)) (m,n)).1 =
        numberKeys key xs n m := by
    induction xs generalizing m n with
    | nil => rfl
    | cons x xs ih => exact ih _ _
  have search (xs : List (FVarId × AbiKind)) :
      xs.findIdx? (fun x => key x == id.name) = FirTalos.findFVar? xs id := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.findIdx?_cons, FirTalos.findFVar?, key, ih]
  simp only [buildLocalIndex, ← Array.foldl_toList]
  change (((fn.params ++ fn.locals).toList.foldl (fun (t, i) x => (keepIndex t (key x) i, i+1)) (Std.HashMap.emptyWithCapacity _,0)).1).get? _ = _
  rw [fold, numberKeys_get]
  simp [search]

private def declarationKey (f : Fir.Wasm.Function) : CallTarget := .declaration f.name

private theorem namedTables (m : Fir.Wasm.Module) (closed : m.imports = #[])
    (distinct : (m.functions.toList.map Fir.Wasm.Function.name).Nodup) :
    EncodeIndex.callTargets (buildEncodeIndex m) = numberKeys declarationKey m.functions.toList 0 ∅ ∧
    EncodeIndex.functionTargets (buildEncodeIndex m) = numberKeys Fir.Wasm.Function.name m.functions.toList 0 ∅ := by
  let step := fun (acc : Std.HashMap CallTarget Nat × Std.HashMap Name Nat) (f : Fir.Wasm.Function) =>
    (keepIndex acc.1 (declarationKey f) acc.2.size, keepIndex acc.2 f.name acc.2.size)
  have fold (xs : List Fir.Wasm.Function) (calls : Std.HashMap CallTarget Nat) (names : Std.HashMap Name Nat)
      (nd : (xs.map Fir.Wasm.Function.name).Nodup) (fresh : ∀ f ∈ xs, names.contains f.name = false) :
      xs.foldl step (calls, names) = (numberKeys declarationKey xs names.size calls,
        numberKeys Fir.Wasm.Function.name xs names.size names) := by
    induction xs generalizing calls names with
    | nil => rfl
    | cons f xs ih =>
      have absent := fresh f (by simp)
      have hd := (List.nodup_cons.mp nd).1
      have tail := (List.nodup_cons.mp nd).2
      have notMem : f.name ∉ names := Std.HashMap.contains_eq_false_iff_not_mem.mp absent
      have size : (keepIndex names f.name names.size).size = names.size + 1 := by
        simp [keepIndex, absent, Std.HashMap.size_insert, notMem]
      rw [List.foldl_cons, numberKeys, numberKeys]
      dsimp only [step]
      rw [ih _ _ tail, size]
      intro x hx
      have ne : f.name ≠ x.name := fun eq => hd (eq ▸ List.mem_map_of_mem hx)
      simp [keepIndex, absent, Std.HashMap.contains_insert, ne, fresh x (by simp [hx])]
  have eq := fold m.functions.toList ∅ ∅ distinct (by simp)
  simp only [Std.HashMap.size_empty] at eq
  unfold buildEncodeIndex
  rw [closed]
  simp only [Array.size_empty, Nat.zero_add, ← Array.foldl_toList]
  change (m.functions.toList.foldl step (∅,∅)).1 = _ ∧ (m.functions.toList.foldl step (∅,∅)).2 = _
  rw [eq]
  exact ⟨rfl,rfl⟩

private theorem closedLookups (m : Fir.Wasm.Module) (closed : m.imports = #[])
    (distinct : (m.functions.toList.map Fir.Wasm.Function.name).Nodup) :
    (∀ t, (EncodeIndex.callTargets (buildEncodeIndex m)).get? t = FirTalos.callIndex? m t) ∧
    ∀ n, (EncodeIndex.functionTargets (buildEncodeIndex m)).get? n = m.functions.findIdx? (·.name == n) := by
  obtain ⟨c, f⟩ := namedTables m closed distinct
  have arr {α : Type} (a : Array α) (p : α → Bool) : a.toList.findIdx? p = a.findIdx? p := by
    cases a; simp
  constructor
  · intro t
    rw [c, numberKeys_get]
    cases t with
    | runtime op =>
      have none : m.functions.toList.findIdx? (fun f => declarationKey f == .runtime op) = none := by
        apply List.findIdx?_eq_none_iff.mpr
        intro _ _
        rfl
      simp [none, FirTalos.callIndex?, FirTalos.findImportTarget?, closed]
    | declaration name =>
      have empty : (∅ : Std.HashMap CallTarget Nat).get? (.declaration name) = none :=
        Std.HashMap.getElem?_empty
      have pred : (fun fn => declarationKey fn == .declaration name) =
          (fun fn : Fir.Wasm.Function => fn.name == name) := rfl
      rw [empty, pred, arr]
      simp [FirTalos.callIndex?, FirTalos.findImportTarget?,
        FirTalos.findFunctionTarget?, closed]
  · intro n
    rw [f, numberKeys_get, arr]
    simp

mutual

/-- Only free natural indices and the control-stack depth need inspection.
Local and function indices are bounded by their declaration tables. -/
private def controlFits (depth : Nat) : Fir.Wasm.Instruction → Bool
  | .globalGet i _ | .globalSet i _ => decide (i < 2 ^ 32)
  | .br _ => decide (depth < 2 ^ 32)
  | .block _ body | .loop _ body => controlsFit (depth + 1) body
  | .ifElse t e => controlsFit (depth + 1) t && controlsFit (depth + 1) e
  | _ => true
termination_by i => sizeOf i

private def controlsFit (depth : Nat) : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => controlFits depth i && controlsFit depth is
termination_by is => sizeOf is

end

private theorem labelBound (labels : List (Option FVarId)) (id : FVarId) (i : Nat)
    (found : findLabelIndex? labels id = some i) : i < labels.length := by
  induction labels generalizing i with
  | nil => cases found
  | cons l ls ih =>
    cases l with
    | none =>
      simp only [findLabelIndex?] at found
      cases h : findLabelIndex? ls id <;> simp [h] at found
      subst i
      exact Nat.succ_lt_succ (ih _ h)
    | some k =>
      simp only [findLabelIndex?] at found
      split at found
      · simp at found; simp; omega
      · cases h : findLabelIndex? ls id <;> simp [h] at found
        subst i
        exact Nat.succ_lt_succ (ih _ h)

mutual

private theorem instructionFit_of_control (ctx : Fir.Wasm.Emit.Context) (i : Fir.Wasm.Instruction)
    (loc : ∀ id : FVarId, FitsIndex ((Context.localIndices ctx).get? id.name))
    (call : ∀ t, FitsIndex ((EncodeIndex.callTargets (Context.index ctx)).get? t))
    (safe : controlFits (Context.labels ctx).length i) : InstructionFits ctx i := by
  cases i with
  | block l xs | loop l xs =>
    rw [InstructionFits.eq_def]
    exact instructionsFit_of_control (pushLabel ctx (some l)) xs loc call
      (by rw [controlFits.eq_def] at safe; exact safe)
  | ifElse t e =>
    rw [InstructionFits.eq_def]
    rw [controlFits.eq_def] at safe
    obtain ⟨ht, he⟩ := Bool.and_eq_true_iff.mp safe
    exact ⟨instructionsFit_of_control (pushLabel ctx none) t loc call ht,
      instructionsFit_of_control (pushLabel ctx none) e loc call he⟩
  | br l =>
    rw [InstructionFits.eq_def]
    intro n h
    exact Nat.lt_trans (labelBound _ _ _ h) (by simpa only [controlFits.eq_def, decide_eq_true_eq] using safe)
  | _ =>
    rw [InstructionFits.eq_def]
    first | exact loc _ | exact call _ | trivial | simpa only [controlFits.eq_def, decide_eq_true_eq] using safe
termination_by sizeOf i

private theorem instructionsFit_of_control (ctx : Fir.Wasm.Emit.Context) (is : List Fir.Wasm.Instruction)
    (loc : ∀ id : FVarId, FitsIndex ((Context.localIndices ctx).get? id.name))
    (call : ∀ t, FitsIndex ((EncodeIndex.callTargets (Context.index ctx)).get? t))
    (safe : controlsFit (Context.labels ctx).length is) : InstructionsFit ctx is := by
  cases is with
  | nil => rw [InstructionsFit.eq_def]; trivial
  | cons i is =>
    rw [InstructionsFit.eq_def]
    rw [controlsFit.eq_def] at safe
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp safe
    exact ⟨instructionFit_of_control ctx i loc call head, instructionsFit_of_control ctx is loc call tail⟩
termination_by sizeOf is

end

private theorem localBound (xs : List (FVarId × AbiKind)) (id : FVarId) (i : Nat)
    (found : FirTalos.findFVar? xs id = some i) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases found
  | cons x xs ih =>
    simp only [FirTalos.findFVar?] at found
    split at found
    · simp at found; simp; omega
    · cases h : FirTalos.findFVar? xs id <;> simp [h] at found
      subst i
      exact Nat.succ_lt_succ (ih _ h)

private theorem closedFit (m : Fir.Wasm.Module) (fn : Fir.Wasm.Function) (closed : m.imports = #[])
    (loc : fn.params.size + fn.locals.size < 2 ^ 32) (count : m.functions.size < 2 ^ 32)
    (calls : ∀ t, (EncodeIndex.callTargets (buildEncodeIndex m)).get? t = FirTalos.callIndex? m t)
    (safe : controlsFit 0 fn.body) :
    InstructionsFit (functionEncodeContext m (buildEncodeIndex m) fn) fn.body := by
  apply instructionsFit_of_control (functionEncodeContext m (buildEncodeIndex m) fn) fn.body _ _ safe
  · intro id i found
    change (buildLocalIndex fn).get? id.name = some i at found
    rw [localLookup] at found
    exact Nat.lt_trans (localBound _ _ _ found) (by simpa using loc)
  · intro t i found
    change (EncodeIndex.callTargets (buildEncodeIndex m)).get? t = some i at found
    rw [calls] at found
    cases t with
    | runtime op => simp [FirTalos.callIndex?, FirTalos.findImportTarget?, closed] at found
    | declaration name =>
      simp [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?, closed] at found
      exact Nat.lt_trans (Array.findIdx?_eq_some_iff_findIdx_eq.mp found).1 count

open private linkedEntry retainedHelpers linkedAdapted linkedValid observedWasm entryInstructions
  spellingNatadd spellingNatsub spellingNatdecEq spellingNatdecLt spellingNatdecLe
  from FirBlueprint.Targets.NatAddResidentLinkedUnconditional

attribute [local cbv_eval] spellingNatadd spellingNatsub spellingNatdecEq spellingNatdecLt spellingNatdecLe

private theorem linkedView (kind : AbiKind) :
    linkedCandidate kind = {
      imports := #[]
      functions := #[linkedEntry kind] ++ retainedHelpers
      exports := #[``sourceNatAdd] ++ ResidentLinker.allocatorExports
      initializers := #[]
      runtimeOperations := #[]
      memory := some ResidentRuntime.residentMemory
      globals := #[{ kind := .uint32, init := .i32 (UInt32.ofNat heapBase) }] } := rfl

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option cbv.maxSteps 2000000

private theorem linkedDistinct (kind : AbiKind) :
    ((linkedCandidate kind).functions.toList.map Fir.Wasm.Function.name).Nodup := by
  apply of_decide_eq_true
  rw [linkedView]
  cbv

private theorem linkedExportsFound (kind : AbiKind) :
    ∀ n ∈ (linkedCandidate kind).exports.toList,
      ((linkedCandidate kind).functions.findIdx? (·.name == n)).isSome := by
  apply List.all_eq_true.mp
  rw [linkedView]
  cbv

private theorem linkedIndices (kind : AbiKind) : ModuleIndexAgreement (linkedCandidate kind) := by
  obtain ⟨calls, names⟩ := closedLookups (linkedCandidate kind) rfl (linkedDistinct kind)
  constructor
  · intro fn _
    exact IndexAgreement.mk (localLookup fn) calls
  · intro n hn
    obtain ⟨i, found⟩ := Option.isSome_iff_exists.mp (linkedExportsFound kind n hn)
    exact ⟨i, found, (names n).trans (by simpa only [show (linkedCandidate kind).imports.size = 0 from rfl, Nat.zero_add] using found)⟩

attribute [local cbv_eval] instructionByteBound.eq_def instructionsByteBound.eq_def

private theorem linkedLimits (kind : AbiKind) : ModuleByteBounds (linkedCandidate kind) := by
  rw [linkedView]
  -- Check each section's arithmetic independently so the kernel can share the proofs.
  constructor <;> as_aux_lemma => cbv

attribute [local cbv_eval] controlFits.eq_def controlsFit.eq_def

private theorem linkedBodiesSmall (kind : AbiKind) :
    (linkedCandidate kind).functions.toList.all (fun fn =>
      decide (fn.params.size + fn.locals.size < 2 ^ 32) && controlsFit 0 fn.body) := by
  rw [linkedView]
  cbv

private theorem linkedFit (kind : AbiKind) :
    ∀ fn ∈ (linkedCandidate kind).functions.toList,
      InstructionsFit (functionEncodeContext (linkedCandidate kind) (buildEncodeIndex (linkedCandidate kind)) fn)
        fn.body := by
  intro fn h
  have ⟨loc, safe⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (linkedBodiesSmall kind) fn h)
  have noImports : (linkedCandidate kind).imports = #[] := by rw [linkedView]
  have count : (linkedCandidate kind).functions.size < 2 ^ 32 := by
    rw [linkedView]
    simp [retainedHelpers]
  exact closedFit (linkedCandidate kind) fn noImports (of_decide_eq_true loc) count
    (closedLookups (linkedCandidate kind) noImports (linkedDistinct kind)).1 safe

private theorem linkedDecoded (kind : AbiKind) (h : AbiKind.tobject.leanCompatible kind = true) :
    ∃ bytes decoded suffix,
      Fir.Wasm.Emit.encodeValidated (linkedCandidate kind) = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk Fir.Wasm.Emit.header ∧ decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = [] ∧ decoded.findExport natAddDeclaration.name.toString = some 0 ∧
      decoded.funcs[0]? = some {natAddResidentEntry natAddColdBranch natAddColdBranch with
        typeIdx := some 0, body := natAddEntryPrefix ++ .ret :: suffix} := by
  obtain ⟨adapted, adapt, layout⟩ := linkedAdapted kind h
  obtain ⟨bytes, decoded, encoded, header, dec, imports, exports, _, row⟩ :=
    decodeModule_encodeValidated _ _ (linkedValid kind h) adapt (linkedIndices kind) (linkedFit kind)
      (linkedLimits kind) (.inl (by rw [linkedView]))
  rw [layout] at imports exports row
  have entry : observedWasm.funcs[0]? = some (natAddResidentEntry natAddColdBranch natAddColdBranch) := by cbv
  obtain ⟨fn, prog, flow, hf, hp, _, _, phys⟩ := row 0 _ entry
  have first : (linkedCandidate kind).functions[0]? = some (linkedEntry kind) := by
    rw [linkedView]
    apply Array.getElem?_append_left (by change 0 < 1; decide)
  have eqFn := Option.some.inj (hf.symm.trans first)
  subst fn
  have eqProg : prog = (natAddResidentEntry natAddColdBranch natAddColdBranch).body :=
    Except.ok.inj (hp.symm.trans (entryInstructions kind))
  subst prog
  let suffix : Wasm.Program := if flow.fallthrough.isNone then [.unreachable] else []
  have idx : (linkedCandidate kind).imports.size + 0 = 0 := by rw [linkedView]; rfl
  rw [idx] at phys
  refine ⟨bytes, decoded, suffix, encoded, header, dec, imports.trans (by rfl), ?_, ?_⟩
  · unfold Wasm.Module.findExport
    rw [exports]
    cbv
  · exact phys

end ProductionIndices

/-- Production lowering, linking, encoding and decoding preserve immediate Nat.add. -/
theorem natAddWasmBytesPreservation_unconditional :
    ∃ (symbolic linked : Fir.Wasm.Module) (bytes : ByteArray) (decoded : Wasm.Module) (entry : Nat),
      lowerSupported natAddProgram = .ok symbolic ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      Fir.Wasm.Emit.encodeValidated linked = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ∧
      decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = [] ∧
      decoded.findExport natAddDeclaration.name.toString = some entry ∧
      ∀ (runtime : RuntimeState) (left right : Nat) (sumFits : left + right ≤ 2147483647)
        (observation : Observation) (value : Value),
        ExecEvaluates validationExternals
          (initialState natAddProgram natAddDeclaration.name
            #[natAddTaggedValue left, natAddTaggedValue right] runtime) observation →
        observation.outcome = .returned value →
        value = natAddTaggedValue (left + right) ∧ observation.heap = runtime.heap ∧
        Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) decoded entry
          (FirTalos.Concrete.initialStore linked decoded)
          [natAddImmediateWord right (by change right ≤ 2147483647; omega),
            natAddImmediateWord left (by change left ≤ 2147483647; omega)]
          (fun final values =>
            final = FirTalos.Concrete.initialStore linked decoded ∧
            values = [natAddImmediateWord (left + right) sumFits]) := by
  obtain ⟨kind, compatible, lowered, valid⟩ := validated_symbolicNatAdd
  obtain ⟨bytes, decoded, suffix, encoded, header, dec, imports, exported, found⟩ :=
    linkedDecoded kind compatible
  refine ⟨_, _, bytes, decoded, 0, lowered, linkedByProduction kind compatible valid,
    encoded, header, dec, imports, exported, ?_⟩
  intro runtime left right sumFits observation value evaluated returned
  obtain ⟨expected, ⟨_, final, run, done⟩, outcome, heap⟩ :=
    natAddResidentSourceObservation runtime left right sumFits
  obtain ⟨_, final', run', done'⟩ := evaluated
  have finalEq : final = final' := ExecSteps.final_eq_of_done run done run' done'
  have observationEq : expected = observation :=
    ExecResult.done.inj (done.symm.trans (finalEq ▸ done'))
  subst observation
  refine ⟨Outcome.returned.inj (returned.symm.trans outcome), heap, ?_⟩
  exact natAddBytes_wp (by simp [imports])
    (by simpa only [imports, List.length_nil, Nat.sub_zero] using found)
    left right sumFits

/-- The linked production module returns the tagged representation of 42 for 20 and 22. -/
theorem natAddWasmBytes_20_22_unconditional :
    ∃ (symbolic linked : Fir.Wasm.Module) (bytes : ByteArray) (decoded : Wasm.Module) (entry : Nat),
      lowerSupported natAddProgram = .ok symbolic ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      Fir.Wasm.Emit.encodeValidated linked = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk Fir.Wasm.Emit.header ∧
      decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] ∧
      decoded.findExport natAddDeclaration.name.toString = some entry ∧
      Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) decoded entry
        (FirTalos.Concrete.initialStore linked decoded) [.i32 45, .i32 41]
        (fun final values =>
          final = FirTalos.Concrete.initialStore linked decoded ∧ values = [.i32 85]) := by
  obtain ⟨symbolic, linked, bytes, decoded, entry, lowered, linkedOk, encoded, header, decodedOk,
    imports, exported, preserved⟩ := natAddWasmBytesPreservation_unconditional
  obtain ⟨_, evaluated, returned, _⟩ := natAddResidentSourceObservation {} 20 22 (by decide)
  exact ⟨symbolic, linked, bytes, decoded, entry, lowered, linkedOk, encoded,
    header, decodedOk, imports, exported,
    (preserved {} 20 22 (by decide) _ _ evaluated returned).2.2⟩

end FirBlueprint.Targets.BinaryRoundTrip
