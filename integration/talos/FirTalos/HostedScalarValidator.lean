module

public import FirTalos.HostedReturnInterface
import all FirTalos.HostedReturnInterface

@[expose] public section

namespace FirTalos.HostedSteps

open Wasm

open private successfulList from FirTalos.HostedReturnInterface

/-- Physical Wasm bodies for a chain of numeric constant assignments ending
in a direct return of an in-scope scalar parameter or local. -/
inductive PhysicalScalar (locals : List Wasm.ValueType) (results : List Wasm.ValueType) :
    Wasm.Program → Prop where
  | done (i : Nat) (k : Fir.Wasm.AbiKind)
      (found : locals[i]? = some (FirTalos.abiKind k))
      (res : results = [FirTalos.abiKind k]) :
      PhysicalScalar locals results [.localGet i, .ret]
  | set32 (n : UInt32) (i : Nat) {rest : Wasm.Program}
      (found : locals[i]? = some .i32)
      (tail : PhysicalScalar locals results rest) :
      PhysicalScalar locals results (.const n :: .localSet i :: rest)
  | set64 (n : UInt64) (i : Nat) {rest : Wasm.Program}
      (found : locals[i]? = some .i64)
      (tail : PhysicalScalar locals results rest) :
      PhysicalScalar locals results (.constI64 n :: .localSet i :: rest)

private theorem checkScalarTypes (m : Wasm.Module) (locals results : List Wasm.ValueType)
    (body : Wasm.Program) (shape : PhysicalScalar locals results body) :
    ∀ (initialized : List Nat), ∃ finalInitialized,
      Wasm.Program.checkTypes m locals results [(results.length, some results)] body
          (Wasm.CheckState.mk [] false [] initialized) =
        .ok (some (Wasm.CheckState.mk [] true [0] finalInitialized)) := by
  induction shape with
  | done i k found res =>
      intro initialized
      cases k <;>
        simp [Wasm.Program.checkTypes, FirTalos.abiKind, FirTalos.valueType,
          Fir.Wasm.AbiKind.valueType, found, res, Wasm.ValueType.isDefaultable,
          Wasm.CheckState.applySig, Wasm.CheckState.popExpected,
          Wasm.checkedCompat, Wasm.Module.vtCompat]
  | set32 n i found tail ih =>
      intro initialized
      let initialized' := if i ∈ initialized then initialized else i :: initialized
      obtain ⟨finalInitialized, checked⟩ := ih initialized'
      refine ⟨finalInitialized, ?_⟩
      rw [Wasm.Program.checkTypes.eq_def]
      simp only [Wasm.Instruction.straightSig, bind, Except.bind,
        pure, Except.pure]
      simp [Wasm.CheckState.applySig]
      simp only [pure, Except.pure]
      rw [Wasm.Program.checkTypes.eq_def]
      simp [found, Wasm.CheckState.applySig, Wasm.CheckState.popExpected,
        Wasm.checkedCompat, Wasm.Module.vtCompat, Wasm.CheckState.initialize]
      simp only [bind, Except.bind]
      by_cases already : i ∈ initialized <;>
        simpa [Wasm.CheckState.initialize, initialized', already] using checked
  | set64 n i found tail ih =>
      intro initialized
      let initialized' := if i ∈ initialized then initialized else i :: initialized
      obtain ⟨finalInitialized, checked⟩ := ih initialized'
      refine ⟨finalInitialized, ?_⟩
      rw [Wasm.Program.checkTypes.eq_def]
      simp only [Wasm.Instruction.straightSig, bind, Except.bind,
        pure, Except.pure]
      simp [Wasm.CheckState.applySig]
      simp only [pure, Except.pure]
      rw [Wasm.Program.checkTypes.eq_def]
      simp [found, Wasm.CheckState.applySig, Wasm.CheckState.popExpected,
        Wasm.checkedCompat, Wasm.Module.vtCompat, Wasm.CheckState.initialize]
      simp only [bind, Except.bind]
      by_cases already : i ∈ initialized <;>
        simpa [Wasm.CheckState.initialize, initialized', already] using checked

private theorem scalarResultLength (locals results body) (shape : PhysicalScalar locals results body) :
    results.length = 1 := by
  induction shape with
  | done i k found res => simp [res]
  | set32 n i found tail ih => exact ih
  | set64 n i found tail ih => exact ih

private theorem scalarResultForm (locals results body) (shape : PhysicalScalar locals results body) :
    ∃ k, results = [FirTalos.abiKind k] := by
  induction shape with
  | done i k found res => exact ⟨k, res⟩
  | set32 n i found tail ih => exact ih
  | set64 n i found tail ih => exact ih

private theorem scalarLocalRefs (locals : List Wasm.ValueType) (body : Wasm.Program)
    (shape : PhysicalScalar locals results body) :
    ∀ ins ∈ body, ins.checkLocalRefs locals.length = .ok () := by
  induction shape with
  | done i k found res =>
      intro ins member
      simp at member
      rcases member with get | ret
      · subst ins
        have bound : i < locals.length := (List.getElem?_eq_some_iff.mp found).1
        simp [Wasm.Instruction.checkLocalRefs, Nat.not_le.mpr bound]
      · subst ins
        rfl
  | set32 n i found tail ih =>
      intro ins member
      simp only [List.mem_cons] at member
      rcases member with constant | rest
      · subst ins
        rfl
      ·
        rcases rest with write | rest
        · subst ins
          have bound : i < locals.length := (List.getElem?_eq_some_iff.mp found).1
          simp [Wasm.Instruction.checkLocalRefs, Nat.not_le.mpr bound]
        · exact ih ins rest
  | set64 n i found tail ih =>
      intro ins member
      simp only [List.mem_cons] at member
      rcases member with constant | rest
      · subst ins
        rfl
      · rcases rest with write | rest
        · subst ins
          have bound : i < locals.length := (List.getElem?_eq_some_iff.mp found).1
          simp [Wasm.Instruction.checkLocalRefs, Nat.not_le.mpr bound]
        · exact ih ins rest

private inductive ScalarFlatInstruction : Wasm.Instruction → Prop where
  | const (n : UInt32) : ScalarFlatInstruction (.const n)
  | constI64 (n : UInt64) : ScalarFlatInstruction (.constI64 n)
  | localGet (i : Nat) : ScalarFlatInstruction (.localGet i)
  | localSet (i : Nat) : ScalarFlatInstruction (.localSet i)
  | ret : ScalarFlatInstruction .ret

private theorem flatMap_congr {α β : Type} (xs : List α) (f g : α → List β)
    (same : ∀ x ∈ xs, f x = g x) : List.flatMap f xs = List.flatMap g xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.flatMap_cons]
      rw [same head (by simp)]
      congr 1
      apply ih
      intro x member
      exact same x (by simp [member])

private theorem scalarMember (locals results body) (shape : PhysicalScalar locals results body) :
    ∀ ins ∈ body, ScalarFlatInstruction ins := by
  induction shape with
  | done i k found res =>
      intro ins member
      simp at member
      rcases member with get | ret
      · subst ins; exact .localGet i
      · subst ins; exact .ret
  | set32 n i found tail ih =>
      intro ins member
      simp only [List.mem_cons] at member
      rcases member with constant | rest
      · subst ins; exact .const n
      · rcases rest with write | rest
        · subst ins; exact .localSet i
        · exact ih ins rest
  | set64 n i found tail ih =>
      intro ins member
      simp only [List.mem_cons] at member
      rcases member with constant | rest
      · subst ins; exact .constI64 n
      · rcases rest with write | rest
        · subst ins; exact .localSet i
        · exact ih ins rest

private theorem allInstrs_simple_cons (ins : Wasm.Instruction) (rest : Wasm.Program)
    (simple : ScalarFlatInstruction ins) :
    Wasm.Program.allInstrs (ins :: rest) = ins :: Wasm.Program.allInstrs rest := by
  cases simple <;>
    (conv_lhs => rw [Wasm.Program.allInstrs.eq_def,
      List.attach_cons, List.flatMap_cons, List.flatMap_map]) <;>
    (conv_rhs => rw [Wasm.Program.allInstrs.eq_def]) <;>
    dsimp only <;>
    apply congrArg (List.cons _) <;>
    apply flatMap_congr <;>
    intro a member <;> cases a with
    | mk i _ => cases i <;> rfl

private theorem scalarAllInstrs (locals results body) (shape : PhysicalScalar locals results body) :
    Wasm.Program.allInstrs body = body := by
  induction shape with
  | done i k found res =>
      rw [allInstrs_simple_cons (.localGet i) [.ret] (.localGet i)]
      rw [allInstrs_simple_cons .ret [] .ret]
      simp [Wasm.Program.allInstrs.eq_def]
  | set32 n i found tail ih =>
      rw [allInstrs_simple_cons (.const n) (.localSet i :: _)
        (ScalarFlatInstruction.const n)]
      rw [allInstrs_simple_cons (.localSet i) _ (ScalarFlatInstruction.localSet i)]
      rw [ih]
  | set64 n i found tail ih =>
      rw [allInstrs_simple_cons (.constI64 n) (.localSet i :: _)
        (ScalarFlatInstruction.constI64 n)]
      rw [allInstrs_simple_cons (.localSet i) _ (ScalarFlatInstruction.localSet i)]
      rw [ih]

private theorem successfulDList (xs : List Wasm.Instruction) :
    ∀ (step : (ins : Wasm.Instruction) → ins ∈ xs → PUnit.{1} →
          Except String (ForInStep PUnit.{1}))
      (_all : ∀ ins member, step ins member (PUnit.unit : PUnit.{1}) =
        .ok (.yield (PUnit.unit : PUnit.{1}))),
      ForIn'.forIn' xs (PUnit.unit : PUnit.{1}) step = .ok (PUnit.unit : PUnit.{1}) := by
  induction xs with
  | nil => intro step all; rfl
  | cons head tail ih =>
      classical
      intro step all
      let plainStep : Wasm.Instruction → PUnit.{1} → Except String (ForInStep PUnit.{1}) :=
        fun ins state => if member : ins ∈ head :: tail then step ins member state
          else .ok (.yield state)
      have bridge : ForIn'.forIn' (head :: tail) (PUnit.unit : PUnit.{1}) step =
          ForIn.forIn (head :: tail) (PUnit.unit : PUnit.{1}) plainStep := by
        apply forIn'_eq_forIn
        intro ins member state
        cases state
        by_cases same : ins = head
        · subst ins
          simp [plainStep, all head (by simp)]
        · have inTail : ins ∈ tail := by
            rcases List.mem_cons.mp member with eq | rest
            · exact False.elim (same eq)
            · exact rest
          simp [plainStep, same, inTail, all ins (List.mem_cons_of_mem head inTail)]
      rw [bridge]
      apply successfulList
      intro ins member
      simp [plainStep, all ins member]

private theorem scalarBranchDepth (locals results body)
    (shape : PhysicalScalar locals results body) :
    Wasm.Program.checkBranchDepth 0 body = .ok () := by
  induction shape with
  | done i k found res =>
      rw [Wasm.Program.checkBranchDepth.eq_def]
      rw [successfulDList]
      · rfl
      · intro ins member
        have form := scalarMember locals results [.localGet i, .ret]
          (.done i k found res) ins member
        cases form <;> simp [pure, Except.pure]
  | set32 n i found tail ih =>
      rw [Wasm.Program.checkBranchDepth.eq_def]
      rw [successfulDList]
      · rfl
      · intro ins member
        have form := scalarMember locals results (.const n :: .localSet i :: _)
          (.set32 n i found tail) ins member
        cases form <;> simp [pure, Except.pure]
  | set64 n i found tail ih =>
      rw [Wasm.Program.checkBranchDepth.eq_def]
      rw [successfulDList]
      · rfl
      · intro ins member
        have form := scalarMember locals results (.constI64 n :: .localSet i :: _)
          (.set64 n i found tail) ins member
        cases form <;> simp [pure, Except.pure]

private theorem checkFuncStraight_of_scalar (m : Wasm.Module) (f : Wasm.Function)
    (shape : PhysicalScalar (f.params ++ f.locals) f.results f.body) :
    m.checkFuncStraight f = .ok () := by
  obtain ⟨finalInitialized, checked⟩ := checkScalarTypes m (f.params ++ f.locals)
    f.results f.body shape (List.range f.params.length)
  obtain ⟨k, resultForm⟩ := scalarResultForm (f.params ++ f.locals) f.results f.body shape
  have resultLength := scalarResultLength (f.params ++ f.locals) f.results f.body shape
  have checked' : Wasm.Program.checkTypes m (f.params ++ f.locals) f.results
      [(1, some f.results)] f.body (Wasm.CheckState.mk [] false [] (List.range f.params.length)) =
      .ok (some (Wasm.CheckState.mk [] true [0] finalInitialized)) := by
    simpa [scalarResultLength (f.params ++ f.locals) f.results f.body shape] using checked
  have required : (Wasm.CheckState.mk [] true [0] finalInitialized).requireArity 1 =
      .ok [none] := by
    simp [Wasm.CheckState.requireArity]
  have initialized : ∀ ins ∈ f.body, ins.checkDefaultInit m = .ok () := by
    intro ins member
    cases scalarMember _ _ _ shape ins member <;> rfl
  unfold Wasm.Module.checkFuncStraight
  simp only [scalarAllInstrs _ _ _ shape, bind, Except.bind, pure, Except.pure]
  rw [successfulList _ _ (fun ins member => by rw [initialized ins member])]
  dsimp only
  rw [resultLength]
  rw [checked']
  simp only [bind, Except.bind, pure, Except.pure]
  rw [required]
  dsimp only
  simp [resultForm, Wasm.checkedCompat, Wasm.Module.vtCompat]
  rfl

/-- Every module whose function bodies are physical scalar literal chains
passes the full Talos Wasm module validator. -/
theorem validateScalars (fs : List Wasm.Function) (es : List Wasm.Export)
    (iface : ({ funcs := fs, exports := es } : Wasm.Module).checkInterface = .ok ())
    (shape : ∀ f ∈ fs, PhysicalScalar (f.params ++ f.locals) f.results f.body)
    (plain : ∀ f ∈ fs, PlainTypes f) :
    ({ funcs := fs, exports := es } : Wasm.Module).validate = .ok () := by
  unfold Wasm.Module.validate
  simp only [iface, checkPlainTypes fs es plain, Option.toList_none, List.append_nil, List.zipIdx_nil, List.forIn_nil, Bool.false_eq_true, ite_false,
    bind, Except.bind, pure, Except.pure]
  rw [successfulList]
  · rw [successfulList]
    intro f member
    have fshape := shape f member
    rw [scalarBranchDepth (f.params ++ f.locals) f.results f.body fshape,
      checkFuncStraight_of_scalar ({ funcs := fs, exports := es } : Wasm.Module) f fshape]
  intro f member
  have fshape := shape f member
  rw [scalarAllInstrs (f.params ++ f.locals) f.results f.body fshape]
  rw [successfulList]
  intro ins insMember
  have form := scalarMember (f.params ++ f.locals) f.results f.body fshape ins insMember
  have localRef := scalarLocalRefs (f.params ++ f.locals) f.body fshape ins insMember
  have localRef' : ins.checkLocalRefs (f.params.length + f.locals.length) = .ok () := by
    simpa only [List.length_append] using localRef
  cases form <;> rw [localRef']
  all_goals
    simp [pure, Except.pure, bind, Except.bind, Wasm.Instruction.gcTypeRefs,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes,
      Wasm.Instruction.checkBulkMemoryRefs,
      Wasm.Instruction.isScalarMemoryAccess, Wasm.Instruction.isSimdMemoryAccess,
      Wasm.Instruction.checkTableSegmentRefs, Wasm.Instruction.checkGlobalRefs,
      Wasm.Instruction.checkFunctionRefs,
      Wasm.Instruction.checkSimdImmediates, Wasm.Instruction.checkSelectAnnotation]

end FirTalos.HostedSteps
