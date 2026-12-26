import FirTalos.Binary.AllocOpsPlaced
import FirTalos.Binary.CachePlaced
import FirTalos.Binary.BinaryModel
import FirTalos.HostedBackend
import Fir.Wasm.InstructionLaws

/-!
# A program with lazy constants that meets the premises of the contract theorem

This is a `program-instance` control at the `retain-control` stage. It proves nothing about other programs. It shows
that the premises of the contract theorem for binaries with constants hold for a program that really has constants,
so that theorem is not empty there.

The program has three lazy constants, a ground export and a regular entry.

* `groundAnswer` returns 42 without reading or writing a cache slot.
* `objConst` is an object constant, a boxed `UInt32`. The regular entry `entry` calls it, so its cache operation
  runs and marks the object persistent. It is also an entry itself.
* `scalarConst` is a scalar constant, called by `entry` and an entry itself.
* `deadConst` is called only by `unused`, which no entry reaches. The linker drops both, so the binary has two slots
  for three constants of the source.

Because two lazy constants are entries, export routing adds an evaluator for each, and the routed module differs from the
prepared one.

The premises are checked by evaluation, and `premises_of_check` turns that evaluation into the premises in the form
of the theorem. Compilation and acceptance are not proved in the kernel. The runs at the end use the executable
functions of the binary model: each entry cold, then again from the state that the cold call returns.
-/

set_option autoImplicit false

namespace FirTalos.Binary.ConstantsControl

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract
open Lean.Compiler.LCNF

private def par (n : Name) (t : Expr) (borrow : Bool := false) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := borrow }

private def ld (n : Name) (t : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }

private def decl (n : Name) (t : Expr) (params : Array (Param .impure)) (body : Code .impure) : Spec.Decl :=
  { name := n, levelParams := [], type := t, params := params, value := .code body, inlineAttr? := none }

/-- An object constant: a boxed `UInt32` outside the tagged range. -/
private def objConst : Spec.Decl :=
  decl `objConst ImpureType.tobject #[] <|
    .let (ld `x ImpureType.uint32 (.lit (.uint32 4294967295))) <|
    .let (ld `b ImpureType.tobject (.box ImpureType.uint32 ⟨`x⟩)) <|
    .return ⟨`b⟩

/-- A scalar constant. -/
private def scalarConst : Spec.Decl :=
  decl `scalarConst ImpureType.uint32 #[] <|
    .let (ld `x ImpureType.uint32 (.lit (.uint32 7))) <|
    .return ⟨`x⟩

/-- A constant that only `unused` calls. -/
private def deadConst : Spec.Decl :=
  decl `deadConst ImpureType.uint32 #[] <|
    .let (ld `x ImpureType.uint32 (.lit (.uint32 9))) <|
    .return ⟨`x⟩

/-- No entry reaches this function, so the linker drops it and `deadConst`. -/
private def unused : Spec.Decl :=
  decl `unused ImpureType.uint32 #[par `u ImpureType.uint32] <|
    .let (ld `r ImpureType.uint32 (.fap `deadConst #[])) <|
    .return ⟨`r⟩

/-- A regular entry that calls the object constant and the scalar constant. -/
private def entry : Spec.Decl :=
  decl `entry ImpureType.tobject #[par `u ImpureType.uint32] <|
    .let (ld `s ImpureType.uint32 (.fap `scalarConst #[])) <|
    .let (ld `r ImpureType.tobject (.fap `objConst #[])) <|
    .return ⟨`r⟩

private def groundAnswer : Spec.Decl :=
  decl `groundAnswer ImpureType.uint32 #[] <|
    .let (ld `x ImpureType.uint32 (.lit (.uint32 42))) <|
    .return ⟨`x⟩

def program : ImpureProgram := { decls := #[entry, unused, objConst, scalarConst, deadConst, groundAnswer] }

def mod : Spec.Module := Spec.Module.ofProgram program fun n =>
  if n == `groundAnswer then { initClass := .simpleGround }
  else if n == `objConst || n == `scalarConst || n == `deadConst then { initClass := .closedLazy }
  else { initClass := .regular }

def entries : Array Name := #[`entry, `objConst, `scalarConst, `groundAnswer]

/-- The runtime operations that the contract theorem covers, as a check. -/
def coreOrCache : RuntimeOp → Bool
  | .getTag | .isShared | .delete => true
  | .objectProj .. | .scalarProj .. | .unbox _ | .objectSet .. | .scalarSet .. | .setTag _ => true
  | .inc .. | .dec 1 _ _ => true
  | .allocCtor .. | .literal .. | .box .. | .partialApply .. => true
  | .cacheSet .. => true
  | _ => false

/-- The check is sound for the premise `ops` of the contract theorem. -/
theorem coreOrCache_sound {op : RuntimeOp} (ok : coreOrCache op = true) :
    (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op := by
  cases op
  case getTag => exact .inl (.inl (.inl (.inl rfl)))
  case isShared => exact .inl (.inl (.inl (.inr (.inl rfl))))
  case objectProj i r => exact .inl (.inl (.inl (.inr (.inr (.inl ⟨i, r, rfl⟩)))))
  case scalarProj w o r => exact .inl (.inl (.inl (.inr (.inr (.inr (.inl ⟨w, o, r, rfl⟩))))))
  case unbox k => exact .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl ⟨k, rfl⟩)))))))
  case objectSet i f => exact .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, f, rfl⟩))))))))
  case scalarSet w o f => exact .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨w, o, f, rfl⟩)))))))))
  case setTag t => exact .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t, rfl⟩))))))))))
  case delete => exact .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))
  case inc a c => exact .inl (.inl (.inr (.inl ⟨a, c, rfl⟩)))
  case dec a c k =>
    by_cases one : a = 1
    · subst one
      exact .inl (.inl (.inr (.inr ⟨c, k, rfl⟩)))
    · exfalso
      unfold coreOrCache at ok
      split at ok <;> simp_all
  case allocCtor i f r => exact .inl (.inr (.inl (.inl ⟨i, f, r, rfl⟩)))
  case literal v r => exact .inl (.inr (.inl (.inr (.inl ⟨v, r, rfl⟩))))
  case box s r => exact .inl (.inr (.inl (.inr (.inr ⟨s, r, rfl⟩))))
  case partialApply fn a x fs r => exact .inl (.inr (.inr ⟨fn, a, x, fs, r, rfl⟩))
  case cacheSet d k => exact .inr ⟨d, k, rfl⟩
  all_goals simp [coreOrCache] at ok

private def opTag : RuntimeOp → String
  | .getTag => "getTag" | .isShared => "isShared" | .delete => "delete"
  | .objectProj .. => "objectProj" | .scalarProj .. => "scalarProj" | .unbox _ => "unbox"
  | .objectSet .. => "objectSet" | .scalarSet .. => "scalarSet" | .setTag _ => "setTag"
  | .inc a _ => s!"inc {a}" | .dec a _ _ => s!"dec {a}"
  | .allocCtor .. => "allocCtor" | .literal .. => "literal" | .box .. => "box" | .partialApply .. => "partialApply"
  | .cacheSet d _ => s!"cacheSet {d}"
  | _ => "OTHER"

private def keyTag : ImportKey → String
  | .runtime op => opTag op
  | .external d => s!"external {d}"

/-! ## The premises of the contract theorem, by evaluation -/

-- `Accepted mod e` for each entry.
#guard entries.all fun e => (Spec.checkTier1Ownership .bits32 mod e).isOk

-- `noGround`: no cached constant is a ground constant.
#guard (cachedDeclarationNames program).all fun n =>
  match (mod.metaOf n).initClass with | .simpleGround => false | _ => true

-- The requested ground export itself has no slot.
#guard (mod.metaOf `groundAnswer).initClass == .simpleGround

-- The three constants are cached, so the program really has constants.
#guard cachedDeclarationNames program == #[`scalarConst, `objConst, `deadConst]

-- The hosted backend compiles the program and exports each entry. Routing adds an evaluator for each of the two
-- constants that are entries.
#guard match FirTalos.hostedBackend.compile program entries with
  | .error _ => false
  | .ok h =>
      h.symbolic.initializers == #[`scalarConst, `objConst, `deadConst] &&
      h.symbolic.functions.size == 8 &&
      entries.all fun e => (FirTalos.hostedBackend.lookupExport h e).isSome

-- The binary backend compiles the program and exports each entry. The source has the three constants, all imports
-- are core or cache operations (`ops`), the cache operation of the object constant and the box are among them, and the
-- checked decrements are unchanged (`unchanged`). The linker drops `deadConst`, so the binary has two slots.
#guard match typedBinaryBackend.compile program entries with
  | .error _ => false
  | .ok art =>
      art.source.initializers == #[`scalarConst, `objConst, `deadConst] &&
      binarySlots art == [`scalarConst, `objConst] &&
      art.source.imports.all (fun imp =>
        match imp.key with | .runtime op => coreOrCache op | .external _ => false) &&
      art.source.imports.any (fun imp =>
        match imp.key with | .runtime (.cacheSet `objConst .tobject) => true | _ => false) &&
      art.source.imports.any (fun imp =>
        match imp.key with | .runtime (.box _ _) => true | _ => false) &&
      ((BinaryNames.prepare art.source).functions.all fun f =>
        ResidentRelease.specializeCheckedDecrementFunction f == f) &&
      entries.all fun e => (typedBinaryBackend.lookupExport art e).isSome

-- Export routing changes the prepared module: the routed module `R` has two more functions.
#guard match compileBinaryArtifact program entries with
  | .error _ => false
  | .ok art =>
      match CachedExport.route (BinaryNames.prepare art.source) (entries.map Fir.Wasm.Symbol.binaryName) with
      | .error _ => false
      | .ok R => (BinaryNames.prepare art.source).functions.size == 6 && R.functions.size == 8

/-! ## Cold and warm runs of the binary -/

private def showValue : Wasm.Value → String
  | .i32 n => s!"i32 {n}"
  | .i64 n => s!"i64 {n}"
  | _ => "other"

private def showCache (c : Name × ConcreteValue) : String :=
  match c.2 with
  | .word32 w => s!"{c.1}={w.value}"
  | _ => s!"{c.1}=?"

/-- The flags word of the object at an address: four bytes, little endian. Bit 0 is the persistent marker and bit 1
the live flag, so a live object that the cache operation has marked shows 3. -/
private def flagsWord (memory : Array UInt8) (address : Nat) : Nat :=
  (List.range 4).foldl (fun sum k => sum + (memory.getD (address + headerFlagsOffset + k) 0).toNat * 256 ^ k) 0

/-- One call of the binary model's own executable functions on a start state. With `object`, the single result is an
address, and the line shows the flags word there. -/
private def runOnce (what : String) (art : BinaryArtifact) (d : Wasm.Module) (exp : Nat) (object : Bool)
    (init : TargetInit) : IO (Option InstanceState) := do
  let slots := binarySlots art
  match Wasm.run 50000 d exp (binaryInitialStore d slots init) (binaryEntryArgs init) {} with
  | .Success vs last =>
    match returnedBehavior d slots init last vs with
    | .terminates reps _ r =>
      let count := match object, vs with
        | true, [.i32 address] => s!", flags word={flagsWord r.final.mem.memory address.toNat}"
        | _, _ => ""
      IO.println s!"{what}: {reps.size} reports, values={vs.map showValue}, caches={r.final.caches.map showCache}, heap grew by {r.final.mem.heapCursor - init.state.mem.heapCursor}{count}"
      return some r.final
    | _ => IO.println s!"{what}: other behavior"; return none
  | _ => IO.println s!"{what}: did not succeed"; return none

/-- A cold call of each entry, then a second call from the state that the first one returns. The last line starts the
scalar constant with a cache that its code would not compute, so the value shows that the code did not run. -/
def report : IO Unit := do
  match typedBinaryBackend.compile program entries with
  | .error _ => IO.println "compile error"
  | .ok art =>
    match decodeWasmModule art.bytes with
    | .error _ => IO.println "decode error"
    | .ok d =>
      let base := linkedReportFinish art.linked
      let start (args : Array ConcreteValue) (caches : List (Name × ConcreteValue)) : TargetInit := {
        args := args
        hostAddrs := []
        state := { mem := { memory := Array.replicate base 0, heapCursor := base }, caches := caches }
        world := 0 }
      for (e, args, object) in [(`entry, #[ConcreteValue.word32 (Word32.ofUInt32 0)], true), (`objConst, #[], true),
          (`scalarConst, #[], false), (`groundAnswer, #[], false)] do
        match typedBinaryBackend.lookupExport art e with
        | none => IO.println s!"{e}: no export"
        | some (exp, _) =>
          match ← runOnce s!"{e} cold" art d exp object (start args []) with
          | some final => let _ ← runOnce s!"{e} warm" art d exp object { start args [] with state := final }
          | none => pure ()
      match typedBinaryBackend.lookupExport art `groundAnswer with
      | none => IO.println "groundAnswer: no export"
      | some (exp, _) =>
        let _ ← runOnce "groundAnswer given 85" art d exp false
          (start #[] [(`scalarConst, .word32 (Word32.ofUInt32 85))])
      match typedBinaryBackend.lookupExport art `scalarConst with
      | none => IO.println "scalarConst: no export"
      | some (exp, _) =>
        let _ ← runOnce "scalarConst given 85" art d exp false
          (start #[] [(`scalarConst, .word32 (Word32.ofUInt32 85))])

/--
info: entry cold: 0 reports, values=[i32 66568], caches=[scalarConst=7, objConst=66568], heap grew by 40, flags word=3
entry warm: 0 reports, values=[i32 66568], caches=[scalarConst=7, objConst=66568], heap grew by 0, flags word=3
objConst cold: 0 reports, values=[i32 66568], caches=[objConst=66568], heap grew by 40, flags word=3
objConst warm: 0 reports, values=[i32 66568], caches=[objConst=66568], heap grew by 0, flags word=3
scalarConst cold: 0 reports, values=[i32 7], caches=[scalarConst=7], heap grew by 0
scalarConst warm: 0 reports, values=[i32 7], caches=[scalarConst=7], heap grew by 0
groundAnswer cold: 0 reports, values=[i32 42], caches=[], heap grew by 0
groundAnswer warm: 0 reports, values=[i32 42], caches=[], heap grew by 0
groundAnswer given 85: 0 reports, values=[i32 42], caches=[scalarConst=85], heap grew by 0
scalarConst given 85: 0 reports, values=[i32 85], caches=[scalarConst=85], heap grew by 0
-/
#guard_msgs in
#eval report

/-! ## The premises as one check -/

/-- The premises of the contract theorem for this program and each of its entries, as one evaluation: acceptance and
`notGround` per entry, `noGround`, and `ops` and `unchanged` for the binary that the compiler gives. -/
def premisesHold : Bool :=
  entries.toList.all (fun e => (Spec.checkTier1Ownership .bits32 mod e).isOk) &&
  (cachedDeclarationNames mod.program).toList.all (fun n =>
    match (mod.metaOf n).initClass with | .simpleGround => false | _ => true) &&
  match typedBinaryBackend.compile mod.program entries with
  | .error _ => false
  | .ok art =>
      art.source.imports.toList.all (fun imp =>
        match imp.key with | .runtime op => coreOrCache op | .external _ => false) &&
      (BinaryNames.prepare art.source).functions.toList.all fun f =>
        ResidentRelease.specializeCheckedDecrementFunction f == f

#guard premisesHold

/-- **The premises of the contract theorem for this program, from the check.** For each entry: acceptance, `ops`,
`unchanged` and `noGround`, in the form in which the contract theorem takes them. The check itself is
evaluated by `#guard` and not proved. -/
theorem premises_of_check (checked : premisesHold = true) {e : Name} (request : e ∈ entries)
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries e) :
    Accepted mod e ∧
    (∀ i ∈ artifact.artifact.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)) ∧
    (∀ f ∈ (BinaryNames.prepare artifact.artifact.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f) ∧
    (∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround) := by
  unfold premisesHold at checked
  rw [artifact.compiled] at checked
  simp only [Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff] at checked
  obtain ⟨⟨perEntry, ground⟩, ops, unchanged⟩ := checked
  have mine := perEntry e request
  refine ⟨?_, ?_, fun f member => LawfulBEq.eq_of_beq (unchanged f member), ?_⟩
  · unfold Accepted
    cases run : Spec.checkTier1Ownership .bits32 mod e with
    | ok u => rfl
    | error err => rw [run] at mine; simp [Except.isOk, Except.toBool] at mine
  · intro i member
    have ok := ops i member
    cases key : i.key with
    | runtime op => rw [key] at ok; exact ⟨op, rfl, coreOrCache_sound ok⟩
    | external d => rw [key] at ok; cases ok
  · intro n member eq
    have ok := ground n member
    rw [eq] at ok
    cases ok

end FirTalos.Binary.ConstantsControl
