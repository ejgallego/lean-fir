import FirBlueprint.Targets.ResidentLinkerRefinementPass

open Lean Lean.Compiler Fir.Wasm
open FirBlueprint.Contracts.NatFragment

namespace FirBlueprint.Targets.NatFragment.Resident

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
variable {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}

def physicalModule (p : EntryProfile program entryName) (body : Wasm.Program) : Wasm.Module :=
  { funcs := [p.physicalFunction body, physicalHelper]
    exports := [{ name := entryName.toString, funcIdx := 0 }] }

private inductive PhysicalInstruction (target : Wasm.Module) (locals : Nat) :
    Wasm.Instruction → Prop where
  | get {slot : Nat} (bounded : slot < locals) : PhysicalInstruction target locals (.localGet slot)
  | set {slot : Nat} (bounded : slot < locals) : PhysicalInstruction target locals (.localSet slot)
  | call {index : Nat} {params : List Wasm.ValueType}
      (signature : target.funcSig? index = some { params, results := [.i32] }) :
      PhysicalInstruction target locals (.call index)
  | const (n : UInt32) : PhysicalInstruction target locals (.const n)
  | ret : PhysicalInstruction target locals .ret

private theorem physicalBodyFacts {bindings : LocalKinds} {source : Fir.Wasm.Module}
    {code : LCNF.Code .impure} {body : Wasm.Program}
    (layout : CodeLayout bindings source borrowed produced code body) (target : Wasm.Module)
    (signature : target.funcSig? 1 = some { params := [.i32, .i32], results := [.i32] }) :
    ∀ i ∈ body.map (replaceCall source 1), PhysicalInstruction target bindings.length i := by
  induction layout with
  | ret _ f =>
    simp only [List.map_cons, List.map_nil, replaceCall, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact .get (FirTalos.Correctness.findFVar?_lt_length f)
    · exact .ret
  | literal value f imported next ih =>
    simp only [List.map_cons, replaceCall, imported, Option.map_some, runtimeImport, List.mem_cons]
    rintro _ (rfl | rfl | mem)
    · exact .const _
    · exact .set (FirTalos.Correctness.findFVar?_lt_length f)
    · exact ih _ mem
  | add value _ _ l r f imported next ih =>
    simp only [List.map_cons, replaceCall, imported, Option.map_some, additionImport, List.mem_cons]
    rintro _ (rfl | rfl | rfl | rfl | mem)
    · exact .get (FirTalos.Correctness.findFVar?_lt_length l)
    · exact .get (FirTalos.Correctness.findFVar?_lt_length r)
    · exact .call signature
    · exact .set (FirTalos.Correctness.findFVar?_lt_length f)
    · exact ih _ mem

private theorem physicalFlatten {target : Wasm.Module} {locals : Nat} {body : Wasm.Program}
    (plain : ∀ i ∈ body, PhysicalInstruction target locals i) :
    body.allInstrs = body := by
  rw [Wasm.Program.allInstrs.eq_def]
  calc
    _ = body.attach.flatMap (fun a => [a.val]) := by
      apply List.flatMap_congr
      intro a _
      obtain ⟨i, member⟩ := a
      cases plain i member <;> rfl
    _ = body := by rw [← List.map_eq_flatMap, List.attach_map_subtype_val]

private theorem physicalDepth {target : Wasm.Module} {locals : Nat} {body : Wasm.Program}
    (plain : ∀ i ∈ body, PhysicalInstruction target locals i) :
    body.checkBranchDepth 0 = .ok () := by
  rw [Wasm.Program.checkBranchDepth.eq_def]
  induction body with
  | nil => rfl
  | cons i rest ih =>
    have tail := ih (fun j member => plain j (List.mem_cons_of_mem _ member))
    have head := plain i (List.mem_cons_self ..)
    cases head <;> simpa [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure] using tail

private theorem physicalTypes {bindings : LocalKinds} {source : Fir.Wasm.Module}
    {code : LCNF.Code .impure} {body : Wasm.Program}
    (layout : CodeLayout bindings source borrowed produced code body) (target : Wasm.Module)
    (signature : target.funcSig? 1 = some { params := [.i32, .i32], results := [.i32] })
    (initialized transfers : List Nat) :
    ∃ final : Wasm.CheckState, Wasm.Program.checkTypes target
      (List.replicate bindings.length .i32) [.i32] [(1, some [.i32])] (body.map (replaceCall source 1))
      { stack := [], initialized, transfers } = .ok (some final) ∧
      final.stack = [] ∧ final.unreachable = true := by
  have localType {id : FVarId} {slot : Nat} (found : FirTalos.findFVar? bindings id = some slot) :
      (List.replicate bindings.length Wasm.ValueType.i32)[slot]? = some .i32 := by
    have bounded := FirTalos.Correctness.findFVar?_lt_length found
    simp [bounded]
  induction layout generalizing initialized with
  | ret owned found =>
    refine ⟨{ stack := [], initialized, transfers := 0 :: transfers, unreachable := true },
      ?_, rfl, rfl⟩
    simp [replaceCall, Wasm.Program.checkTypes, localType found, Wasm.ValueType.isDefaultable,
      Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat,
      Wasm.Module.vtCompat, List.forIn_cons, Bind.bind, Except.bind, pure, Except.pure]
  | literal value found imported next ih =>
    rename_i slot index
    obtain ⟨final, checked, empty, terminal⟩ := ih
      (if initialized.contains slot then initialized else slot :: initialized)
    refine ⟨final, ?_, empty, terminal⟩
    simp [replaceCall, imported, runtimeImport, Wasm.Program.checkTypes, Wasm.Instruction.straightSig, localType found,
      Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat,
      Wasm.Module.vtCompat, Wasm.CheckState.initialize, List.forIn_cons, Bind.bind,
      Except.bind, pure, Except.pure]
    by_cases initializedSlot : slot ∈ initialized <;>
      simpa [initializedSlot] using checked
  | add value leftScoped rightScoped left right found imported next ih =>
    rename_i slot index
    obtain ⟨final, checked, empty, terminal⟩ := ih
      (if initialized.contains slot then initialized else slot :: initialized)
    refine ⟨final, ?_, empty, terminal⟩
    simp [replaceCall, imported, additionImport, Wasm.Program.checkTypes, Wasm.Instruction.straightSig, signature, localType left,
      localType right, localType found, Wasm.ValueType.isDefaultable, Wasm.CheckState.applySig,
      Wasm.CheckState.popExpected, Wasm.checkedCompat, Wasm.Module.vtCompat,
      Wasm.CheckState.initialize, List.forIn_cons, Bind.bind, Except.bind, pure, Except.pure]
    by_cases initializedSlot : slot ∈ initialized <;>
      simpa [initializedSlot] using checked

theorem validatePhysical (profile : EntryProfile program entryName)
    (result : AbiKind) {body : Wasm.Program}
    (layout : CodeLayout profile.bindings (profile.symbolic result)
        [profile.left.fvarId.name, profile.right.fvarId.name] [] profile.code body) :
    (physicalModule profile (body.map (replaceCall (profile.symbolic result) 1))).validate = .ok () := by
  let rewritten := body.map (replaceCall (profile.symbolic result) 1)
  let target := physicalModule profile rewritten
  let fn := profile.physicalFunction rewritten
  have addSig : target.funcSig? 1 = some { params := [.i32, .i32], results := [.i32] } := rfl
  have size : fn.params.length + fn.locals.length = profile.bindings.length := by
    simp [fn, EntryProfile.physicalFunction, objectRows]
    omega
  have types : fn.params ++ fn.locals = List.replicate profile.bindings.length .i32 := by
    simp [fn, EntryProfile.physicalFunction, objectRows, List.replicate_succ]
  have plain := physicalBodyFacts layout target addSig
  have flattened := physicalFlatten plain
  have depth := physicalDepth plain
  have straight : target.checkFuncStraight fn = .ok () := by
    obtain ⟨final, checked, empty, terminal⟩ := physicalTypes layout target
      addSig [0, 1] []
    rw [Wasm.Module.checkFuncStraight, types]
    simp only [show fn.body = rewritten from rfl, show fn.results = [Wasm.ValueType.i32] from rfl,
      show fn.params.length = 2 from rfl, show List.range 2 = [0, 1] from rfl,
      List.length_singleton, rewritten, checked, Bind.bind, Except.bind]
    simp [Wasm.CheckState.requireArity, terminal, empty, Wasm.checkedCompat,
      List.forIn_cons, Bind.bind, Except.bind, pure, Except.pure]
  have interface : target.checkInterface = .ok () := by
    change (physicalModule profile rewritten).checkInterface = _
    simp [physicalModule, Wasm.Module.checkInterface, Wasm.Module.funcSig?, Wasm.Module.checkStart,
      List.forIn_cons, Bind.bind, Except.bind, pure, Except.pure]
  change target.validate = _
  unfold Wasm.Module.validate
  rw [interface]
  simp only [show target.funcs = [fn, physicalHelper] from rfl, show target.tables = [] from rfl,
    show target.memory = none from rfl, show target.elements = [] from rfl,
    show target.globals = [] from rfl, show target.gcTypes = [] from rfl,
    show target.dataWithoutMemory = false from rfl, List.zipIdx_nil, List.forIn_nil,
    List.forIn_cons, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  have depth' : fn.body.checkBranchDepth 0 = .ok () := depth
  rw [depth', straight]
  simp only [size]
  generalize equation : fn.body.allInstrs = tape
  have checked : ∀ i ∈ tape, PhysicalInstruction target profile.bindings.length i := by
    have same : tape = rewritten := equation.symm.trans flattened
    exact same ▸ plain
  clear equation plain flattened depth depth' straight layout
  induction tape with
  | nil => cbv
  | cons i rest ih =>
    have tail := ih (fun j member => checked j (List.mem_cons_of_mem _ member))
    have head := checked i (List.mem_cons_self ..)
    cases head
    all_goals
      try have outOfRange := Nat.not_le.mpr (‹_ < _› : _ < profile.bindings.length)
    all_goals
      simpa [List.forIn_cons, Wasm.Instruction.gcTypeRefs,
      Wasm.Instruction.checkBulkMemoryRefs, Wasm.Instruction.checkTableSegmentRefs,
      Wasm.Instruction.checkGlobalRefs, Wasm.Instruction.checkLocalRefs,
      Wasm.Instruction.checkFunctionRefs, Wasm.Instruction.checkSimdImmediates,
      Wasm.Instruction.checkSelectAnnotation, Wasm.Instruction.isScalarMemoryAccess,
      Wasm.Instruction.isSimdMemoryAccess, Nat.not_le, Bind.bind, Except.bind, pure, Except.pure, *]
      using tail

end FirBlueprint.Targets.NatFragment.Resident
