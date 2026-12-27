import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentFloat
import FirTalos.ConcreteResidentMemory
import FirTalos.Binary.LinkerCall
import FirTalos.Binary.LinkerSameMemory
import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.OperationCode
import FirTalos.Binary.OperationHit
import FirTalos.Binary.ExternalSlots
import FirTalos.Binary.Endless
import FirTalos.Binary.LinkerFixedWidth

/-!
# Binary linker helper refinement and placement for `Fir.Wasm.Emit.ResidentFloat`

Proves Wasm execution refinement (`Wasm.wp` / `Wasm.TerminatesWith`),
zero-allocation frame preservation, `Linking.Operation` discharge (over general
store relations and `HostedStoreRel`), and complete 42-step linker placement
(`ExtDoes`, `ExtKnown`, `ExternalSlots.Installs`, `Free`, `Still`, `Settled`,
`Kept`) for all **16 pure self-contained scalar Float declarations** in
`Fir.Wasm.Emit.ResidentFloat` (`PureFloatExt`), ready to plug into the Joint
Table.

## Complete Audit of All 17 Declarations in `ResidentFloat.externalDeclarations`

### 1. Proved Pure Scalar Float Subset (`PureFloatExt`: 16 declarations)
Zero calls (`Calls (fun _ => False)`), zero globals (`Still`), zero heap
allocations (exact unchanged store `b' = b`, including scratch-memory
save/restore on the 3 decision helpers), and bit-exact IEEE-754 binary64
semantics:

- **`uint64 → float` (3):** `UInt64.toFloat`, `Float.ofModel`, `Float.ofBits`.
- **`float → float → float` (4):** `Float.add`, `Float.sub`, `Float.mul`,
  `Float.div`.
- **`float → float` (5):** `Float.neg`, `Float.abs`, `Float.sqrt`,
  `Float.floor`, `Float.round` (exact IEEE-754 half-away-from-zero via
  `f64.trunc`, exact fractional magnitude `|x - trunc(x)|`, and
  `f64.copysign(1.0, x)` — avoiding `x ± 0.5` double-rounding).
- **`float → float → uint8` (3):** `Float.beq`, `Float.decLt`, `Float.decLe`
  (exact `f64.eq`/`f64.lt`/`f64.le` followed by `retypeUInt8` restoring
  scratch memory word `[0..4)` identically on any memory with `0 < mem.pages`).
- **`float → uint64` (1):** `Float.toUInt64` (`i64.trunc_sat_f64_u`).

### 2. Excluded Declaration (1 declaration)
- **`UInt64.toNat`:** allocates big `Nat` via `ResidentNumeric.makeNaturalName`;
  covered in `FirTalos.Binary.LinkerFixedWidthNat` (where
  `ResidentFixedWidth` intercepts `UInt64.toNat` ahead of `ResidentFloat` in
  `closedApplicationFamilySteps`).

### 3. Upstream PrimitiveTable Note
`Fir.Compiler.Primitives.leafTable` intentionally omits Float operations
because Lean 4 leaves Float primitives opaque (`extern`). This module therefore
parameterizes `Linking.Operation` over `FloatFollows` against the bit-exact
IEEE-754 specification `floatLaneSpec` / `floatSpec`.
-/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace FirTalos.Binary.LinkerFloat

open Lean (Name FVarId)
open Wasm (Store TerminatesWith)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap hiding Shape
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.HelperStays
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Binary.ExternalSlots (Slot Slots Installs)
open FirTalos.Binary.LinkerFixedWidth (ExtMaker ExtStands ExtDoesAt ExtDoes ExtKnown
  ExtBeside function_same_eq)
open FirTalos.Linker (Code Free Placed Front Falls flows flowsOne bind_ok regl reglOne slots
  subst substOne subst_subst subst_keep keep andThen keep_then planCode PlanResult
  persistentPlan planTargets_defined planTargets probeModule rewriteFunctionBatch_keeps
  KeepsFirst Keeps.first KeepsFirst.trans last_moves shape_moves then_keep
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps
  Rows find_name defined_target instructions_cons)
open FirTalos.Linking

open private applyStep applySteps applyPersistentPlan applyStepsPlanned helperTailCalls
  isTailCallStep requiresMaterializedBodies rewriteFunctionBatch RewritePlan
  rewriteProbeName rewriteProbeLabel from Fir.Wasm.Emit.ResidentLinker
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall
open private binaryFloatFunction unaryFloatFunction decisionFloatFunction bitsToFloatFunction
  retypeUInt8 valueParam leftParam rightParam raw32Local savedScratchLocal
  uint8ResultLocal floatLocal from Fir.Wasm.Emit.ResidentFloat
open private externalName_first_char under_fir_ext_U_of_prefix not_under_fir_ext_U_of_prefix
  residentNumeric_first_nonU residentNumeric_not_under_U residentArray_bounds_not_under_U
  isIdentStr_of functionTerminal_of_endsRet
  hId_UInt64 hId_Int hId_Nat hId_Array from FirTalos.Binary.LinkerFixedWidth

/-! ## 1. Classification & Helper Table (`PureFloatExt`: 16 declarations) -/

/-- All 16 pure self-contained scalar Float declarations in `ResidentFloat`. -/
def pureFloatDecls : Array Name := #[
  `UInt64.toFloat,
  `Float.ofModel,
  `Float.ofBits,
  `Float.add,
  `Float.sub,
  `Float.mul,
  `Float.div,
  `Float.neg,
  `Float.beq,
  `Float.decLt,
  `Float.decLe,
  `Float.abs,
  `Float.sqrt,
  `Float.floor,
  `Float.round,
  `Float.toUInt64]

/-- Membership predicate for the 16 pure self-contained scalar Float declarations. -/
def PureFloatExt (decl : Name) : Prop :=
  pureFloatDecls.contains decl = true

/-- Exact emitted helper function for each `PureFloatExt` declaration. -/
def emittedFloatHelper : Name → Option Fir.Wasm.Function
  | `UInt64.toFloat => some ResidentFloat.uint64ToFloatFunction
  | `Float.ofModel => some ResidentFloat.ofModelFunction
  | `Float.ofBits => some ResidentFloat.ofBitsFunction
  | `Float.add => some ResidentFloat.addFunction
  | `Float.sub => some ResidentFloat.subFunction
  | `Float.mul => some ResidentFloat.mulFunction
  | `Float.div => some ResidentFloat.divFunction
  | `Float.neg => some ResidentFloat.negFunction
  | `Float.beq => some ResidentFloat.beqFunction
  | `Float.decLt => some ResidentFloat.decLtFunction
  | `Float.decLe => some ResidentFloat.decLeFunction
  | `Float.abs => some ResidentFloat.absFunction
  | `Float.sqrt => some ResidentFloat.sqrtFunction
  | `Float.floor => some ResidentFloat.floorFunction
  | `Float.round => some ResidentFloat.roundFunction
  | `Float.toUInt64 => some ResidentFloat.toUInt64Function
  | _ => none

/-- 16-way case eliminator for `PureFloatExt`. -/
theorem pureFloatExt_cases {P : Name → Prop} {decl : Name} (h : PureFloatExt decl)
    (h01 : P `UInt64.toFloat) (h02 : P `Float.ofModel) (h03 : P `Float.ofBits)
    (h04 : P `Float.add) (h05 : P `Float.sub) (h06 : P `Float.mul) (h07 : P `Float.div)
    (h08 : P `Float.neg) (h09 : P `Float.beq) (h10 : P `Float.decLt) (h11 : P `Float.decLe)
    (h12 : P `Float.abs) (h13 : P `Float.sqrt) (h14 : P `Float.floor)
    (h15 : P `Float.round) (h16 : P `Float.toUInt64) : P decl := by
  have hMem : decl ∈ pureFloatDecls.toList :=
    Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h)
  simp only [pureFloatDecls, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem pureFloatExt_mem_externalDeclarations {decl : Name} (h : PureFloatExt decl) :
    decl ∈ ResidentFloat.externalDeclarations := by
  have hAll : (pureFloatDecls.all fun d => ResidentFloat.externalDeclarations.contains d) = true := by
    decide +kernel
  have hMem : decl ∈ pureFloatDecls := Array.contains_iff_mem.mp h
  exact Array.contains_iff_mem.mp (Array.all_eq_true_iff_forall_mem.mp hAll decl hMem)

theorem emittedFloatHelper_isSome {decl : Name} (h : PureFloatExt decl) :
    (emittedFloatHelper decl).isSome = true := by
  have hAll : (pureFloatDecls.all fun d => (emittedFloatHelper d).isSome) = true := by
    decide +kernel
  exact Array.all_eq_true_iff_forall_mem.mp hAll decl (Array.contains_iff_mem.mp h)

theorem emittedFloatHelper_name {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    f.name = ResidentFloat.externalName decl := by
  refine pureFloatExt_cases (P := fun d => ∀ f, emittedFloatHelper d = some f →
      f.name = ResidentFloat.externalName d) h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hf <;>
    (intro g hg; cases hg; rfl)

theorem emittedFloatHelper_mem_externalFunctions {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    f ∈ ResidentFloat.externalFunctions := by
  refine pureFloatExt_cases (P := fun d => ∀ f, emittedFloatHelper d = some f →
      f ∈ ResidentFloat.externalFunctions) h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hf <;>
    (intro g hg; cases hg; rw [← Array.mem_toList_iff]; simp [ResidentFloat.externalFunctions])

theorem emittedFloatHelper_results_size {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    f.results.size = 1 := by
  have hAll : (pureFloatDecls.all fun d =>
      match emittedFloatHelper d with | some g => g.results.size == 1 | none => false) = true := by
    decide +kernel
  have hAt := Array.all_eq_true_iff_forall_mem.mp hAll decl (Array.contains_iff_mem.mp h)
  rw [hf] at hAt
  exact beq_iff_eq.mp hAt

theorem emittedFloatHelper_expectedSignature {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    ResidentFloat.expectedSignature? decl = some { params := f.params.map (·.2), results := f.results } := by
  refine pureFloatExt_cases (P := fun d => ∀ f, emittedFloatHelper d = some f →
      ResidentFloat.expectedSignature? d = some { params := f.params.map (·.2), results := f.results }) h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hf <;>
    (intro g hg; cases hg;
     simp [ResidentFloat.expectedSignature?, ResidentFloat.uint64ToFloatFunction,
       ResidentFloat.ofModelFunction, ResidentFloat.ofBitsFunction, bitsToFloatFunction,
       ResidentFloat.addFunction, ResidentFloat.subFunction, ResidentFloat.mulFunction,
       ResidentFloat.divFunction, binaryFloatFunction,
       ResidentFloat.negFunction, ResidentFloat.absFunction, ResidentFloat.sqrtFunction,
       ResidentFloat.floorFunction, unaryFloatFunction,
       ResidentFloat.beqFunction, ResidentFloat.decLtFunction, ResidentFloat.decLeFunction,
       decisionFloatFunction, ResidentFloat.roundFunction, ResidentFloat.toUInt64Function])

/-! ## 2. Helper Hygiene: `Calls`, `Still`, `Free`, `isHelper`, `Settled`, `Falls`, `Rooted`, `Kept` -/

private def isSilentInst : Nat → Instruction → Bool
  | 0, _ => false
  | _ + 1, .call _ => false
  | k + 1, .block _ b => b.all (isSilentInst k)
  | k + 1, .loop _ b => b.all (isSilentInst k)
  | k + 1, .ifElse a b => a.all (isSilentInst k) && b.all (isSilentInst k)
  | _ + 1, _ => true

private def isSilentList (k : Nat) (p : List Instruction) : Bool :=
  p.all (isSilentInst k)

private theorem calls_false_of_isSilentInst : ∀ (k : Nat) (i : Instruction),
    isSilentInst k i = true → CallsOne (fun _ => False) i
  | 0, _, h => by cases h
  | k + 1, i, h => by
    have listAux : ∀ p : List Instruction, p.all (isSilentInst k) = true → Calls (fun _ => False) p := by
      intro p hp
      induction p with
      | nil => rw [Calls]; trivial
      | cons x xs ih =>
        rw [List.all_cons, Bool.and_eq_true] at hp
        rw [Calls]
        exact ⟨calls_false_of_isSilentInst k x hp.1, ih hp.2⟩
    cases i with
    | call _ => rw [isSilentInst] at h; cases h
    | block _ b => rw [isSilentInst] at h; rw [CallsOne]; exact listAux b h
    | loop _ b => rw [isSilentInst] at h; rw [CallsOne]; exact listAux b h
    | ifElse a b =>
      rw [isSilentInst, Bool.and_eq_true] at h
      rw [CallsOne]
      exact ⟨listAux a h.1, listAux b h.2⟩
    | _ => simp [CallsOne]

private theorem calls_false_of_isSilentList (k : Nat) (p : List Instruction)
    (h : isSilentList k p = true) : Calls (fun _ => False) p := by
  induction p with
  | nil => rw [Calls]; trivial
  | cons x xs ih =>
    rw [isSilentList, List.all_cons, Bool.and_eq_true] at h
    rw [Calls]
    exact ⟨calls_false_of_isSilentInst k x h.1, ih h.2⟩

private def isNoGlobalInst : Nat → Instruction → Bool
  | 0, _ => false
  | _ + 1, .globalGet _ _ => false
  | _ + 1, .globalSet _ _ => false
  | k + 1, .block _ b => b.all (isNoGlobalInst k)
  | k + 1, .loop _ b => b.all (isNoGlobalInst k)
  | k + 1, .ifElse a b => a.all (isNoGlobalInst k) && b.all (isNoGlobalInst k)
  | _ + 1, _ => true

private def isNoGlobalList (k : Nat) (p : List Instruction) : Bool :=
  p.all (isNoGlobalInst k)

private theorem still_of_isNoGlobalInst : ∀ (k : Nat) (i : Instruction),
    isNoGlobalInst k i = true → ∀ ρ, reglOne ρ i = i
  | 0, _, h, _ => by cases h
  | k + 1, i, h, ρ => by
    have listAux : ∀ p : List Instruction, p.all (isNoGlobalInst k) = true → Still p := by
      intro p hp ρ'
      induction p with
      | nil => rw [regl]
      | cons x xs ih =>
        rw [List.all_cons, Bool.and_eq_true] at hp
        rw [regl, still_of_isNoGlobalInst k x hp.1 ρ', ih hp.2]
    cases i with
    | globalGet _ _ => rw [isNoGlobalInst] at h; cases h
    | globalSet _ _ => rw [isNoGlobalInst] at h; cases h
    | block _ b => rw [isNoGlobalInst] at h; rw [reglOne, listAux b h ρ]
    | loop _ b => rw [isNoGlobalInst] at h; rw [reglOne, listAux b h ρ]
    | ifElse a b =>
      rw [isNoGlobalInst, Bool.and_eq_true] at h
      rw [reglOne, listAux a h.1 ρ, listAux b h.2 ρ]
    | _ => simp [reglOne]

private theorem still_of_isNoGlobalList (k : Nat) (p : List Instruction)
    (h : isNoGlobalList k p = true) : Still p := by
  intro ρ
  induction p with
  | nil => rw [regl]
  | cons x xs ih =>
    rw [isNoGlobalList, List.all_cons, Bool.and_eq_true] at h
    rw [regl, still_of_isNoGlobalInst k x h.1 ρ, ih h.2]

private def floatBodyChecksOk (f : Fir.Wasm.Function) : Bool :=
  isSilentList 4 f.body &&
  isNoGlobalList 4 f.body &&
  !f.body.isEmpty &&
  (match f.body.getLast? with | some .ret => true | _ => false)

private theorem floatBodyChecksOk_of_pure {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    floatBodyChecksOk f = true := by
  refine pureFloatExt_cases (P := fun d => ∀ f, emittedFloatHelper d = some f →
      floatBodyChecksOk f = true) h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hf <;>
    (intro g hg; cases hg; decide +kernel)

/-- Every `PureFloatExt` helper makes zero function calls. -/
theorem emittedFloatHelper_calls_false {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    Calls (fun _ => False) f.body := by
  have hOk := floatBodyChecksOk_of_pure h hf
  simp only [floatBodyChecksOk, Bool.and_eq_true] at hOk
  exact calls_false_of_isSilentList 4 f.body hOk.1.1.1

/-- Every `PureFloatExt` helper touches zero Wasm globals (`Still`). -/
theorem emittedFloatHelper_still {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    Still f.body := by
  have hOk := floatBodyChecksOk_of_pure h hf
  simp only [floatBodyChecksOk, Bool.and_eq_true] at hOk
  exact still_of_isNoGlobalList 4 f.body hOk.1.1.2

theorem emittedFloatHelper_getLast_ret {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    f.body.getLast? = some .ret := by
  have hOk := floatBodyChecksOk_of_pure h hf
  simp only [floatBodyChecksOk, Bool.and_eq_true] at hOk
  have hLast := hOk.2
  cases hl : f.body.getLast? with
  | none => rw [hl] at hLast; cases hLast
  | some instr =>
    rw [hl] at hLast
    cases instr <;> first | rfl | cases hLast

private theorem hId_Float :
    (Lean.isIdFirst "Float".front && ("Float".toRawSubstring.drop 1).all Lean.isIdRest) = true :=
  isIdentStr_of "Float"

private theorem under_fir_ext_F_of_prefix (b : String) :
    Under "fir_ext_F" (Name.mkSimple s!"fir_ext_{(Lean.Name.str (.str .anonymous "Float") b).toString.replace "." "_"}") = true := by
  obtain ⟨tail, hEq⟩ := externalName_first_char "Float" b 'F' "loat" rfl hId_Float
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change Under "fir_ext_F" (.str .anonymous _) = true
  rw [hEq]
  unfold Under
  rw [List.isPrefixOf_iff_prefix, String.toList_append, String.toList_append]
  exact ⟨tail.toList, by
    change ['f', 'i', 'r', '_', 'e', 'x', 't', '_', 'F'] ++ tail.toList =
      ['f', 'i', 'r', '_', 'e', 'x', 't', '_'] ++ (['F'] ++ tail.toList)
    rfl⟩

private theorem not_under_fir_ext_F_of_prefix (a b aTail : String) (c : Char)
    (ha : a = String.singleton c ++ aTail) (hcNe : c ≠ 'F')
    (hId : (Lean.isIdFirst a.front && (a.toRawSubstring.drop 1).all Lean.isIdRest) = true)
    (hPos : a.utf8ByteSize > 0 := by decide +kernel)
    (hAscii : c.toNat ≤ 127 := by decide +kernel) (hNe : c ≠ '.' := by decide +kernel) :
    Under "fir_ext_F" (Name.mkSimple s!"fir_ext_{(Lean.Name.str (.str .anonymous a) b).toString.replace "." "_"}") = false := by
  obtain ⟨tail, hEq⟩ := externalName_first_char a b c aTail ha hId hPos hAscii hNe
  change Under "fir_ext_F" (.str .anonymous _) = false
  rw [hEq]
  unfold Under
  rw [String.toList_append, String.toList_append, String.toList_singleton]
  have hL : ("fir_ext_F" : String).toList = ['f', 'i', 'r', '_', 'e', 'x', 't', '_', 'F'] := rfl
  have hP : ("fir_ext_" : String).toList = ['f', 'i', 'r', '_', 'e', 'x', 't', '_'] := rfl
  rw [hL, hP]
  simp only [List.cons_append, List.nil_append, List.isPrefixOf]
  simp [Ne.symm hcNe]

private theorem residentNumeric_not_under_F :
    ((ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).all
      fun n => !Under "fir_ext_F" n) = true := by
  rw [Array.all_eq_true_iff_forall_mem]
  intro n hn
  rw [Array.mem_map] at hn
  obtain ⟨d, hd, rfl⟩ := hn
  rw [Bool.not_eq_true']
  obtain ⟨a, b, aTail, c, rfl, ha, _, hPos, hId, hAsc, hDot⟩ := residentNumeric_first_nonU hd
  have hcNe : c ≠ 'F' := by
    have hd' : Name.str (.str .anonymous a) b ∈ ResidentNumeric.externalDeclarations.toList :=
      Array.mem_toList_iff.mpr hd
    have hList : ResidentNumeric.externalDeclarations.toList =
        [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub,
         `Int.add, `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe] := by
      decide +kernel
    rw [hList] at hd'
    have hA : a = "Int" ∨ a = "Nat" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Name.str.injEq] at hd'
      rcases hd' with ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ |
        ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ |
        ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ <;>
        simp [h]
    intro hF; subst hF
    have hL := congrArg String.toList ha
    rcases hA with rfl | rfl <;> simp [String.toList_append] at hL
  unfold ResidentNumeric.externalName
  exact not_under_fir_ext_F_of_prefix a b aTail c ha hcNe hId hPos hAsc hDot

private theorem residentArray_bounds_not_under_F :
    (ResidentArray.boundsFunctions.all fun h => !Under "fir_ext_F" h.name) = true := by
  rw [Array.all_eq_true_iff_forall_mem]
  intro h hh
  rw [Bool.not_eq_true']
  have hn : h.name ∈ ResidentArray.boundsFunctions.toList.map (·.name) :=
    List.mem_map_of_mem (Array.mem_toList_iff.mpr hh)
  have hList : ResidentArray.boundsFunctions.toList.map (·.name) =
      [ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!,
       ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!] := rfl
  rw [hList] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with heq | heq | heq | heq | heq | heq
  all_goals rw [heq]; exact not_under_fir_ext_F_of_prefix "Array" _ "rray" 'A' rfl (by decide) hId_Array

private theorem emittedFloatHelper_under {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    Under "fir_ext_U" f.name = true ∨ Under "fir_ext_F" f.name = true := by
  have hNm := emittedFloatHelper_name h hf
  rw [hNm]
  unfold ResidentFloat.externalName
  refine pureFloatExt_cases (P := fun d =>
      Under "fir_ext_U" (Name.mkSimple s!"fir_ext_{d.toString.replace "." "_"}") = true ∨
      Under "fir_ext_F" (Name.mkSimple s!"fir_ext_{d.toString.replace "." "_"}") = true) h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact .inl (under_fir_ext_U_of_prefix "UInt64" "toFloat" "Int64" rfl hId_UInt64 (by decide +kernel))
  all_goals exact .inr (under_fir_ext_F_of_prefix _)

/-- Every `PureFloatExt` helper is a recognized `fir_ext_` helper name. -/
theorem emittedFloatHelper_isHelper {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    isHelper f.name = true := by
  rcases emittedFloatHelper_under h hf with hU | hF
  · exact Under.helper hU (by decide +kernel) residentNumeric_not_under_U
  · exact Under.helper hF (by decide +kernel) residentNumeric_not_under_F

/-- Every `PureFloatExt` helper name is `Free`. -/
theorem emittedFloatHelper_free {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    Free f.name := by
  rcases emittedFloatHelper_under h hf with hU | hF
  · exact Under.free hU (by decide +kernel) (by decide +kernel) residentArray_bounds_not_under_U
  · exact Under.free hF (by decide +kernel) (by decide +kernel) residentArray_bounds_not_under_F

theorem emittedFloatHelper_nonempty {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    f.body ≠ [] := by
  have hc := floatBodyChecksOk_of_pure h hf
  simp only [floatBodyChecksOk, Bool.and_eq_true] at hc
  intro hEmpty; simp [hEmpty] at hc

theorem emittedFloatHelper_noSelfTailCall {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    containsDirectSelfTailCall f f.body = false := by
  refine pureFloatExt_cases (P := fun d => ∀ f, emittedFloatHelper d = some f →
      containsDirectSelfTailCall f f.body = false) h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hf <;>
    (intro g hg; cases hg; decide +kernel)

/-- Every `PureFloatExt` helper is `HelperStays.Settled`. -/
theorem emittedFloatHelper_settled {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f) :
    Settled f where
  name := (emittedFloatHelper_free h hf).1
  calls := (emittedFloatHelper_calls_false h hf).imp (fun _ x => x.elim) _
  tail := silent_open (emittedFloatHelper_calls_false h hf)

/-- A direct call `[.call (.declaration name)]` falls through cleanly (`Falls`). -/
theorem emittedFloatHelper_falls (name : Name) :
    Falls [.call (.declaration name)] := by
  simp [Falls, flows, flowsOne]

/-- Every `PureFloatExt` helper present in `funcs` is `Rooted` in `funcs`. -/
theorem emittedFloatHelper_rooted {decl : Name} {f : Fir.Wasm.Function}
    {funcs : Array Fir.Wasm.Function}
    (h : PureFloatExt decl) (hf : emittedFloatHelper decl = some f)
    (hMem : f ∈ funcs) :
    Rooted funcs f where
  here := ⟨f, hMem, .refl f⟩
  settled := emittedFloatHelper_settled h hf
  calls := (emittedFloatHelper_calls_false h hf).imp (fun _ x => x.elim) _
  helper := emittedFloatHelper_isHelper h hf
  real := emittedFloatHelper_nonempty h hf

/-- Constant-depth `Endless.Settled` witness for zero-call `PureFloatExt` helpers. -/
theorem emittedFloatHelper_depth_settled (d : Nat) :
    FirTalos.Binary.Endless.Settled (fun _ => d) 0 :=
  fun _ _ => Nat.le_refl d

/-- Under `HelperStays.Kept`, any `PureFloatExt` helper retained by name stays
body-equivalent (`Same`). -/
theorem emittedFloatHelper_kept_same {a : Array Fir.Wasm.Function}
    {f : Fir.Wasm.Function}
    (hKept : Kept a [f]) (hPresent : ∃ g ∈ a, g.name = f.name) :
    ∃ g ∈ a, Same f g :=
  hKept f (by simp) hPresent

/-! ## 3. Exact IEEE-754 Specification & `Float.round` Boundary Theorems -/

/-- Exact IEEE-754 binary64 round-half-away-from-zero matching Lean 4 / C99
`round` and `ResidentFloat.roundFunction`:
`t := trunc(x)`; if `|x - t| ≥ 0.5` then `t + copysign(1.0, x)` else `t`. -/
def floatRoundBits (a : UInt64) : UInt64 :=
  let t := Wasm.f64Trunc a
  if Wasm.f64Ge (Wasm.f64Abs (Wasm.f64Sub a t)) 0x3fe0000000000000 then
    Wasm.f64Add t (Wasm.f64Copysign 0x3ff0000000000000 a)
  else
    t

/-- Exact IEEE-754 boundary witness (`FIR-BUG-wasm-none-float-round-ieee754-boundary`):
`2^52 + 1` stays exact (was rounded to `2^52 + 2` by `floor(x + 0.5)`). -/
theorem floatRoundBits_two_pow_52_plus_1 :
    floatRoundBits 0x4330000000000001 = 0x4330000000000001 := by decide

theorem floatRoundBits_neg_two_pow_52_plus_1 :
    floatRoundBits 0xc330000000000001 = 0xc330000000000001 := by decide

/-- Bit-exact physical Wasm-value specification for all 16 `PureFloatExt` declarations. -/
def floatSpec : Name → List Wasm.Value → Option Wasm.Value
  | `UInt64.toFloat, [.i64 u] => some (.f64 (Wasm.f64ConvertI64U u))
  | `Float.ofModel, [.i64 u] => some (.f64 u)
  | `Float.ofBits, [.i64 u] => some (.f64 u)
  | `Float.add, [.f64 a, .f64 b] => some (.f64 (Wasm.f64Add a b))
  | `Float.sub, [.f64 a, .f64 b] => some (.f64 (Wasm.f64Sub a b))
  | `Float.mul, [.f64 a, .f64 b] => some (.f64 (Wasm.f64Mul a b))
  | `Float.div, [.f64 a, .f64 b] => some (.f64 (Wasm.f64Div a b))
  | `Float.neg, [.f64 a] => some (.f64 (Wasm.f64Neg a))
  | `Float.beq, [.f64 a, .f64 b] => some (.i32 (if Wasm.f64Eq a b then 1 else 0))
  | `Float.decLt, [.f64 a, .f64 b] => some (.i32 (if Wasm.f64Lt a b then 1 else 0))
  | `Float.decLe, [.f64 a, .f64 b] => some (.i32 (if Wasm.f64Le a b then 1 else 0))
  | `Float.abs, [.f64 a] => some (.f64 (Wasm.f64Abs a))
  | `Float.sqrt, [.f64 a] => some (.f64 (Wasm.f64Sqrt a))
  | `Float.floor, [.f64 a] => some (.f64 (Wasm.f64Floor a))
  | `Float.round, [.f64 a] => some (.f64 (floatRoundBits a))
  | `Float.toUInt64, [.f64 a] => some (.i64 (Wasm.i64TruncSatF64U a))
  | _, _ => none

/-- Bit-exact `LaneValue` specification for `ConcreteExternalImpl` hosts. -/
def floatLaneSpec : Name → List LaneValue → Option LaneValue
  | `UInt64.toFloat, [.word64 u] => some (.float64Bits (Wasm.f64ConvertI64U u))
  | `Float.ofModel, [.word64 u] => some (.float64Bits u)
  | `Float.ofBits, [.word64 u] => some (.float64Bits u)
  | `Float.add, [.float64Bits a, .float64Bits b] => some (.float64Bits (Wasm.f64Add a b))
  | `Float.sub, [.float64Bits a, .float64Bits b] => some (.float64Bits (Wasm.f64Sub a b))
  | `Float.mul, [.float64Bits a, .float64Bits b] => some (.float64Bits (Wasm.f64Mul a b))
  | `Float.div, [.float64Bits a, .float64Bits b] => some (.float64Bits (Wasm.f64Div a b))
  | `Float.neg, [.float64Bits a] => some (.float64Bits (Wasm.f64Neg a))
  | `Float.beq, [.float64Bits a, .float64Bits b] =>
      some (.word32 (Word32.ofUInt32 (if Wasm.f64Eq a b then 1 else 0)))
  | `Float.decLt, [.float64Bits a, .float64Bits b] =>
      some (.word32 (Word32.ofUInt32 (if Wasm.f64Lt a b then 1 else 0)))
  | `Float.decLe, [.float64Bits a, .float64Bits b] =>
      some (.word32 (Word32.ofUInt32 (if Wasm.f64Le a b then 1 else 0)))
  | `Float.abs, [.float64Bits a] => some (.float64Bits (Wasm.f64Abs a))
  | `Float.sqrt, [.float64Bits a] => some (.float64Bits (Wasm.f64Sqrt a))
  | `Float.floor, [.float64Bits a] => some (.float64Bits (Wasm.f64Floor a))
  | `Float.round, [.float64Bits a] => some (.float64Bits (floatRoundBits a))
  | `Float.toUInt64, [.float64Bits a] => some (.word64 (Wasm.i64TruncSatF64U a))
  | _, _ => none

/-- Decoded physical lanes for any `PureFloatExt` declaration agree with
`floatSpec` via `physicalOfLane`. -/
theorem floatLaneSpec_agrees_floatSpec {decl : Name} {f : Fir.Wasm.Function}
    {args : List Wasm.Value} {lanes : List LaneValue} {res : LaneValue}
    (hPure : PureFloatExt decl) (hf : emittedFloatHelper decl = some f)
    (hLanes : decodePhysicalLanes 0 (f.params.map (·.2)).toList args = .ok lanes)
    (hSpec : floatLaneSpec decl lanes = some res) :
    floatSpec decl args = some (physicalOfLane res) := by
  have hU32 : ∀ b : Bool, UInt32.ofNat (Word32.ofUInt32 (if b then 1 else 0)).value =
      (if b then 1 else 0) := by
    intro b; cases b <;> decide
  have h1 : ∀ (k : AbiKind) (hvt : k.valueType = .i64),
      decodePhysicalLanes 0 [k] args = .ok lanes →
      ∃ u : UInt64, args = [.i64 u] ∧ lanes = [.word64 u] := by
    intro k hvt hd
    cases args with
    | nil => simp [decodePhysicalLanes] at hd
    | cons v0 rest =>
      cases rest with
      | cons _ _ =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, hvt, bind, Except.bind] at hd
      | nil =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, hvt, bind, Except.bind, pure, Except.pure] at hd
        exact ⟨_, rfl, hd.symm⟩
  have h1f : ∀ (k : AbiKind) (hvt : k.valueType = .f64),
      decodePhysicalLanes 0 [k] args = .ok lanes →
      ∃ a : UInt64, args = [.f64 a] ∧ lanes = [.float64Bits a] := by
    intro k hvt hd
    cases args with
    | nil => simp [decodePhysicalLanes] at hd
    | cons v0 rest =>
      cases rest with
      | cons _ _ =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, hvt, bind, Except.bind] at hd
      | nil =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, hvt, bind, Except.bind, pure, Except.pure] at hd
        exact ⟨_, rfl, hd.symm⟩
  have h2f : ∀ (k0 k1 : AbiKind) (h0 : k0.valueType = .f64) (h1' : k1.valueType = .f64),
      decodePhysicalLanes 0 [k0, k1] args = .ok lanes →
      ∃ a b : UInt64, args = [.f64 a, .f64 b] ∧ lanes = [.float64Bits a, .float64Bits b] := by
    intro k0 k1 h0 h1' hd
    cases args with
    | nil => simp [decodePhysicalLanes] at hd
    | cons v0 rest =>
      cases rest with
      | nil =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, h0, bind, Except.bind] at hd
      | cons v1 rest2 =>
        cases rest2 with
        | cons _ _ =>
          cases v0 <;> cases v1 <;>
            simp [decodePhysicalLanes, decodePhysicalLane, h0, h1', bind, Except.bind] at hd
        | nil =>
          cases v0 <;> cases v1 <;>
            simp [decodePhysicalLanes, decodePhysicalLane, h0, h1', bind, Except.bind, pure, Except.pure] at hd
          exact ⟨_, _, rfl, hd.symm⟩
  refine pureFloatExt_cases (P := fun d => ∀ f, emittedFloatHelper d = some f →
      decodePhysicalLanes 0 (f.params.map (·.2)).toList args = .ok lanes →
      floatLaneSpec d lanes = some res →
      floatSpec d args = some (physicalOfLane res)) hPure
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hf hLanes hSpec
  all_goals
    intro g hg hDec hSp
    cases hg
    first
    | (obtain ⟨u, rfl, rfl⟩ := h1 .uint64 rfl (by simpa [ResidentFloat.uint64ToFloatFunction,
          ResidentFloat.ofModelFunction, ResidentFloat.ofBitsFunction, bitsToFloatFunction] using hDec)
       simp [floatLaneSpec] at hSp; cases hSp; simp [floatSpec, physicalOfLane])
    | (obtain ⟨a, rfl, rfl⟩ := h1f .float rfl (by simpa [ResidentFloat.negFunction,
          ResidentFloat.absFunction, ResidentFloat.sqrtFunction, ResidentFloat.floorFunction,
          ResidentFloat.roundFunction, ResidentFloat.toUInt64Function, unaryFloatFunction] using hDec)
       simp [floatLaneSpec] at hSp; cases hSp; simp [floatSpec, physicalOfLane])
    | (obtain ⟨a, b, rfl, rfl⟩ := h2f .float .float rfl rfl (by simpa [ResidentFloat.addFunction,
          ResidentFloat.subFunction, ResidentFloat.mulFunction, ResidentFloat.divFunction,
          ResidentFloat.beqFunction, ResidentFloat.decLtFunction, ResidentFloat.decLeFunction,
          binaryFloatFunction, decisionFloatFunction] using hDec)
       simp [floatLaneSpec] at hSp; cases hSp
       first | simp [floatSpec, physicalOfLane] | simp [floatSpec, physicalOfLane, hU32])

/-! ## 4. Wasm Execution Refinement (`Wasm.wp` and `Wasm.TerminatesWith`) -/

private theorem read8_write32_zero_bool (mem : Wasm.Mem) (b : Bool) :
    ((mem.write32 0 (if b then 1 else 0)).read8 0).toUInt32 = (if b then 1 else 0) := by
  cases b <;> simp [Wasm.Mem.write32, Wasm.Mem.read8] <;> decide

/-- Scratch-memory `retypeUInt8` proof for 2-param decision functions:
on any store with `0 < st.mem.pages` and `raw32 = if cond then 1 else 0`,
`retypeUInt8` returns `[.i32 (if cond then 1 else 0)]` with **exact unchanged
store `st`**. -/
private theorem wp_retypeUInt8_bool {host : Type} {env : Wasm.HostEnv host} {n : Wasm.Module}
    {st : Wasm.Store host} {p0 p1 : Wasm.Value} {cond : Bool}
    (hPages : 0 < st.mem.pages)
    {Q : Wasm.Assertion host}
    (hPost : Q (.Return st [.i32 (if cond then 1 else 0)])) :
    Wasm.wp n [
      .const 0, .load32 0, .localSet 3,
      .const 0, .localGet 2, .store32 0,
      .const 0, .load8U 0, .localSet 4,
      .const 0, .localGet 3, .store32 0,
      .localGet 4, .ret]
      Q st
      { params := [p0, p1]
        locals := [.i32 (if cond then 1 else 0), .i32 0, .i32 0]
        values := [] }
      env := by
  have hLen : ¬ (4 > st.mem.pages * 65536) := by omega
  have hLen1W : ¬ (1 > (st.mem.write32 0 (if cond then 1 else 0)).pages * 65536) := by
    simp [Wasm.Mem.write32]; omega
  have hLen4W : ¬ (4 > (st.mem.write32 0 (if cond then 1 else 0)).pages * 65536) := by
    simp [Wasm.Mem.write32]; omega
  have hRestore :
      { st with mem := (st.mem.write32 0 (if cond then 1 else 0)).write32 0 (st.mem.read32 0) } = st := by
    cases st
    simp [FirTalos.Concrete.ResidentMemoryRel.write32_restore]
  simp only [
    Wasm.wp_const_cons, Wasm.wp_load32_cons, Wasm.wp_localSet_cons,
    Wasm.wp_localGet_cons, Wasm.wp_store32_cons, Wasm.wp_load8U_cons,
    Wasm.wp_ret_cons, Wasm.Locals.get, Wasm.Locals.set?,
    UInt32.toNat_zero, zero_add, show (0 : UInt32) + 0 = 0 by decide,
    hLen, hLen1W, hLen4W, ↓reduceIte,
    List.length_cons, List.length_nil,
    show ¬ (3 < 1 + 1) by decide, show ¬ (2 < 1 + 1) by decide, show ¬ (4 < 1 + 1) by decide,
    show (3 : Nat) < 1 + 1 + (1 + 1 + 1) by decide,
    show (2 : Nat) < 1 + 1 + (1 + 1 + 1) by decide,
    show (4 : Nat) < 1 + 1 + (1 + 1 + 1) by decide,
    show 3 - (1 + 1) = 1 by decide, show 2 - (1 + 1) = 0 by decide, show 4 - (1 + 1) = 2 by decide,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    read8_write32_zero_bool, hRestore]
  exact hPost

/-- `Wasm.wp` proof for `ResidentFloat.roundFunction` on arbitrary `a : UInt64`:
computes exact `floatRoundBits a` with **exact unchanged store `st`**. -/
theorem wp_roundFunction_body {host : Type} {env : Wasm.HostEnv host} {n : Wasm.Module}
    {st : Wasm.Store host} {a : UInt64}
    {Q : Wasm.Assertion host}
    (hPost : Q (.Return st [.f64 (floatRoundBits a)])) :
    Wasm.wp n [
      .localGet 0, .f64Trunc, .localSet 1,
      .localGet 0, .localGet 1, .f64Sub, .f64Abs,
      .f64Const 0x3fe0000000000000, .f64Ge,
      .iff 0 0
        [.localGet 1, .f64Const 0x3ff0000000000000, .localGet 0,
         .f64Copysign, .f64Add, .localSet 1]
        [] [] [],
      .localGet 1, .ret]
      Q st
      { params := [.f64 a], locals := [.f64 0], values := [] }
      env := by
  simp only [
    Wasm.wp_localGet_cons, Wasm.wp_f64Trunc_cons, Wasm.wp_localSet_cons,
    Wasm.wp_f64Sub_cons, Wasm.wp_f64Abs_cons, Wasm.wp_f64Const_cons,
    Wasm.wp_f64Ge_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show (0 : Nat) < 1 by decide, show ¬ (1 < 1) by decide, show 1 - 1 = 0 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.set_cons_zero]
  apply Wasm.wp_iff_cons rfl
  cases hGe : Wasm.f64Ge (Wasm.f64Abs (Wasm.f64Sub a (Wasm.f64Trunc a))) 0x3fe0000000000000
  · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
      Wasm.wp_nil, Wasm.wp_localGet_cons, Wasm.wp_ret_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ (1 < 1) by decide, show 1 - 1 = 0 by decide, List.getElem?_cons_zero]
    simpa [floatRoundBits, hGe] using hPost
  · simp only [↓reduceIte, ne_eq, show (1 : UInt32) ≠ 0 by decide, not_false_eq_true,
      Wasm.wp_localGet_cons, Wasm.wp_f64Const_cons, Wasm.wp_f64Copysign_cons,
      Wasm.wp_f64Add_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.wp_ret_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      show (0 : Nat) < 1 by decide, show ¬ (1 < 1) by decide, show 1 - 1 = 0 by decide,
      List.getElem?_cons_zero, List.set_cons_zero]
    simpa [floatRoundBits, hGe] using hPost

/-- General runner for a 1-arg float function with 0 locals. -/
private theorem terminatesWith_float1 {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {f h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {b : Store Unit} {arg res : Wasm.Value} {tail : List Wasm.Value}
    {prog : Wasm.Program}
    (hSame : Same f h) (hSilent : Calls (fun _ => False) f.body)
    (hRet : f.body.getLast? = some .ret)
    (hAdapted : FirTalos.function sm h = .ok g)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some g)
    (hParams : f.params.size = 1) (hResults : f.results.size = 1) (hLocals : f.locals = #[])
    (hProg : FirTalos.instructions sm f [] f.body = .ok prog)
    (hWp : Wasm.wp n prog
      (fun c => c = .Return b [res]) b ⟨[arg], [], []⟩ {}) :
    TerminatesWith {} n idx b (arg :: tail)
      (fun final values => final = b ∧ values = res :: tail) := by
  rw [function_same_eq hSame hSilent hRet] at hAdapted
  unfold FirTalos.function at hAdapted
  rw [hProg, functionTerminal_of_endsRet sm f hRet] at hAdapted
  simp only [bind, Except.bind, pure, Except.pure, List.append_nil, Except.ok.injEq] at hAdapted
  subst g
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hFound
  have hNumP : (f.params.toList.map fun e => FirTalos.abiKind e.2).length = 1 := by simp [hParams]
  have hNumR : (f.results.toList.map FirTalos.abiKind).length = 1 := by simp [hResults]
  have hLocNil : (f.locals.toList.map fun e => FirTalos.abiKind e.2) = [] := by simp [hLocals]
  refine Wasm.wp.conseq (Q := fun c => c = .Return b [res]) ?_ ?_
  · intro c hc; subst hc
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hNumP, hNumR]
  · simpa [Wasm.Function.toLocals, Wasm.Function.numParams, hNumP, hLocNil] using hWp

/-- General runner for a 2-arg float function with 0 locals. -/
private theorem terminatesWith_float2 {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {f h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {b : Store Unit} {arg0 arg1 res : Wasm.Value} {tail : List Wasm.Value}
    {prog : Wasm.Program}
    (hSame : Same f h) (hSilent : Calls (fun _ => False) f.body)
    (hRet : f.body.getLast? = some .ret)
    (hAdapted : FirTalos.function sm h = .ok g)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some g)
    (hParams : f.params.size = 2) (hResults : f.results.size = 1) (hLocals : f.locals = #[])
    (hProg : FirTalos.instructions sm f [] f.body = .ok prog)
    (hWp : Wasm.wp n prog
      (fun c => c = .Return b [res]) b ⟨[arg0, arg1], [], []⟩ {}) :
    TerminatesWith {} n idx b (arg1 :: arg0 :: tail)
      (fun final values => final = b ∧ values = res :: tail) := by
  rw [function_same_eq hSame hSilent hRet] at hAdapted
  unfold FirTalos.function at hAdapted
  rw [hProg, functionTerminal_of_endsRet sm f hRet] at hAdapted
  simp only [bind, Except.bind, pure, Except.pure, List.append_nil, Except.ok.injEq] at hAdapted
  subst g
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hFound
  have hNumP : (f.params.toList.map fun e => FirTalos.abiKind e.2).length = 2 := by simp [hParams]
  have hNumR : (f.results.toList.map FirTalos.abiKind).length = 1 := by simp [hResults]
  have hLocNil : (f.locals.toList.map fun e => FirTalos.abiKind e.2) = [] := by simp [hLocals]
  refine Wasm.wp.conseq (Q := fun c => c = .Return b [res]) ?_ ?_
  · intro c hc; subst hc
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hNumP, hNumR]
  · simpa [Wasm.Function.toLocals, Wasm.Function.numParams, hNumP, hLocNil] using hWp

/-- Exact `TerminatesWith` proof for `ResidentFloat.roundFunction`. -/
theorem terminatesWith_roundFunction {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {b : Store Unit} {a : UInt64} {tail : List Wasm.Value}
    (hSame : Same ResidentFloat.roundFunction h)
    (hAdapted : FirTalos.function sm h = .ok g)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some g) :
    TerminatesWith {} n idx b (.f64 a :: tail)
      (fun final values => final = b ∧ values = .f64 (floatRoundBits a) :: tail) := by
  have hSilent : Calls (fun _ => False) ResidentFloat.roundFunction.body :=
    emittedFloatHelper_calls_false (decl := `Float.round) (by unfold PureFloatExt; decide +kernel) rfl
  have hRet : ResidentFloat.roundFunction.body.getLast? = some .ret := rfl
  rw [function_same_eq hSame hSilent hRet] at hAdapted
  unfold FirTalos.function at hAdapted
  have hProg : FirTalos.instructions sm ResidentFloat.roundFunction []
      ResidentFloat.roundFunction.body = .ok [
      .localGet 0, .f64Trunc, .localSet 1,
      .localGet 0, .localGet 1, .f64Sub, .f64Abs,
      .f64Const 0x3fe0000000000000, .f64Ge,
      .iff 0 0
        [.localGet 1, .f64Const 0x3ff0000000000000, .localGet 0,
         .f64Copysign, .f64Add, .localSet 1]
        [] [] [],
      .localGet 1, .ret] := by
    simp [ResidentFloat.roundFunction, FirTalos.instructions, FirTalos.instruction,
      FirTalos.findFVar?, valueParam, floatLocal,
      bind, Except.bind, pure, Except.pure]
  rw [hProg, functionTerminal_of_endsRet sm ResidentFloat.roundFunction hRet] at hAdapted
  simp only [bind, Except.bind, pure, Except.pure, List.append_nil, Except.ok.injEq] at hAdapted
  subst g
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hFound
  refine Wasm.wp.conseq (Q := fun c => c = .Return b [.f64 (floatRoundBits a)]) ?_ ?_
  · intro c hc; subst hc
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
      ResidentFloat.roundFunction, FirTalos.abiKind]
  · simp only [Wasm.Function.toLocals, Wasm.Function.numParams, ResidentFloat.roundFunction,
      FirTalos.abiKind, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, Wasm.ValueType.zero]
    exact wp_roundFunction_body (n := n) (st := b) (a := a) rfl

/-- Helper for the 3 scratch-retyped decision helpers (`Float.beq`, `Float.decLt`,
`Float.decLe`). -/
private theorem terminatesWith_floatDecision {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {f h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {b : Store Unit} {a0 a1 : UInt64} {cond : Bool} {tail : List Wasm.Value}
    {cmpInstr : Wasm.Instruction}
    (hSame : Same f h) (hSilent : Calls (fun _ => False) f.body)
    (hRet : f.body.getLast? = some .ret)
    (hAdapted : FirTalos.function sm h = .ok g)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some g)
    (hPages : 0 < b.mem.pages)
    (hParams : f.params.size = 2)
    (hResults : f.results.size = 1)
    (hLocals : f.locals.toList.map (fun e => FirTalos.abiKind e.2) = [.i32, .i32, .i32])
    (hProg : FirTalos.instructions sm f [] f.body = .ok ([
      .localGet 0, .localGet 1, cmpInstr, .localSet 2,
      .const 0, .load32 0, .localSet 3,
      .const 0, .localGet 2, .store32 0,
      .const 0, .load8U 0, .localSet 4,
      .const 0, .localGet 3, .store32 0,
      .localGet 4, .ret]))
    (hCmp : ∀ rest (Q : Wasm.Assertion Unit) (st : Store Unit) (s : Wasm.Locals) (env : Wasm.HostEnv Unit),
      Wasm.wp n (cmpInstr :: rest) Q st { s with values := .f64 a1 :: .f64 a0 :: [] } env ↔
      Wasm.wp n rest Q st { s with values := [.i32 (if cond then 1 else 0)] } env) :
    TerminatesWith {} n idx b (.f64 a1 :: .f64 a0 :: tail)
      (fun final values => final = b ∧ values = .i32 (if cond then 1 else 0) :: tail) := by
  rw [function_same_eq hSame hSilent hRet] at hAdapted
  unfold FirTalos.function at hAdapted
  rw [hProg, functionTerminal_of_endsRet sm f hRet] at hAdapted
  simp only [bind, Except.bind, pure, Except.pure, List.append_nil, Except.ok.injEq] at hAdapted
  subst g
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hFound
  have hPLen : (f.params.toList.map fun e => FirTalos.abiKind e.2).length = 2 := by simp [hParams]
  have hRLen : (f.results.toList.map FirTalos.abiKind).length = 1 := by simp [hResults]
  refine Wasm.wp.conseq (Q := fun c => c = .Return b [.i32 (if cond then 1 else 0)]) ?_ ?_
  · intro c hc; subst hc
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hPLen, hRLen]
  · simp only [Wasm.Function.toLocals, Wasm.Function.numParams, hPLen, hLocals,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, Wasm.ValueType.zero]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show (0 : Nat) < 1 + 1 by decide, show (1 : Nat) < 1 + 1 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [hCmp (s := { params := [.f64 a0, .f64 a1], locals := [.i32 0, .i32 0, .i32 0], values := [] })]
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      show ¬ (2 < 1 + 1) by decide, show 2 - (1 + 1) = 0 by decide,
      show (2 : Nat) < 1 + 1 + (1 + 1 + 1) by decide,
      ↓reduceIte, List.set_cons_zero]
    exact wp_retypeUInt8_bool hPages rfl

set_option maxHeartbeats 600000 in
/-- **Unified Wasm Execution Theorem for All 16 `PureFloatExt` Helpers:**
Every `PureFloatExt` helper (up to `HelperStays.Same`) terminates deterministically
on any store `b` with `0 < b.mem.pages`, returning `[res]` matching `floatSpec`
with **exact unchanged store `b`** (zero heap allocation, zero memory mutation,
zero global mutation). -/
theorem terminatesWith_pureFloat {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {decl : Name} {f h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {b : Store Unit} {args : List Wasm.Value} {res : Wasm.Value} {tail : List Wasm.Value}
    (hPure : PureFloatExt decl) (hf : emittedFloatHelper decl = some f)
    (hSame : Same f h) (hAdapted : FirTalos.function sm h = .ok g)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some g)
    (hPages : 0 < b.mem.pages)
    (hSpec : floatSpec decl args = some res) :
    TerminatesWith {} n idx b (args.reverse ++ tail)
      (fun final values => final = b ∧ values = res :: tail) := by
  have hSilent := emittedFloatHelper_calls_false hPure hf
  have hRet := emittedFloatHelper_getLast_ret hPure hf
  refine pureFloatExt_cases (P := fun d => ∀ f, emittedFloatHelper d = some f →
      Same f h → Calls (fun _ => False) f.body → f.body.getLast? = some .ret →
      floatSpec d args = some res →
      TerminatesWith {} n idx b (args.reverse ++ tail)
        (fun final values => final = b ∧ values = res :: tail)) hPure
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hf hSame hSilent hRet hSpec
  · -- 1. UInt64.toFloat
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.i64 u] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float1 (prog := [.localGet 0, .f64ConvertI64U, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.uint64ToFloatFunction, FirTalos.instructions, FirTalos.instruction,
              FirTalos.findFVar?, valueParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [.i32 _] | [.f32 _] | [.f64 _] | _ :: _ :: _ => simp [floatSpec] at hSp
  · -- 2. Float.ofModel
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.i64 u] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float1 (prog := [.localGet 0, .f64ReinterpretI64, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.ofModelFunction, bitsToFloatFunction, FirTalos.instructions,
              FirTalos.instruction, FirTalos.findFVar?, valueParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [.i32 _] | [.f32 _] | [.f64 _] | _ :: _ :: _ => simp [floatSpec] at hSp
  · -- 3. Float.ofBits
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.i64 u] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float1 (prog := [.localGet 0, .f64ReinterpretI64, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.ofBitsFunction, bitsToFloatFunction, FirTalos.instructions,
              FirTalos.instruction, FirTalos.findFVar?, valueParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [.i32 _] | [.f32 _] | [.f64 _] | _ :: _ :: _ => simp [floatSpec] at hSp
  · -- 4. Float.add
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x, .f64 y] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float2 (prog := [.localGet 0, .localGet 1, .f64Add, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.addFunction, binaryFloatFunction, FirTalos.instructions,
              FirTalos.instruction, FirTalos.findFVar?, leftParam, rightParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [_] | [.i32 _, _] | [.i64 _, _] | [.f32 _, _]
    | [.f64 _, .i32 _] | [.f64 _, .i64 _] | [.f64 _, .f32 _] | _ :: _ :: _ :: _ =>
      simp [floatSpec] at hSp
  · -- 5. Float.sub
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x, .f64 y] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float2 (prog := [.localGet 0, .localGet 1, .f64Sub, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.subFunction, binaryFloatFunction, FirTalos.instructions,
              FirTalos.instruction, FirTalos.findFVar?, leftParam, rightParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [_] | [.i32 _, _] | [.i64 _, _] | [.f32 _, _]
    | [.f64 _, .i32 _] | [.f64 _, .i64 _] | [.f64 _, .f32 _] | _ :: _ :: _ :: _ =>
      simp [floatSpec] at hSp
  · -- 6. Float.mul
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x, .f64 y] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float2 (prog := [.localGet 0, .localGet 1, .f64Mul, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.mulFunction, binaryFloatFunction, FirTalos.instructions,
              FirTalos.instruction, FirTalos.findFVar?, leftParam, rightParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [_] | [.i32 _, _] | [.i64 _, _] | [.f32 _, _]
    | [.f64 _, .i32 _] | [.f64 _, .i64 _] | [.f64 _, .f32 _] | _ :: _ :: _ :: _ =>
      simp [floatSpec] at hSp
  · -- 7. Float.div
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x, .f64 y] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float2 (prog := [.localGet 0, .localGet 1, .f64Div, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.divFunction, binaryFloatFunction, FirTalos.instructions,
              FirTalos.instruction, FirTalos.findFVar?, leftParam, rightParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [_] | [.i32 _, _] | [.i64 _, _] | [.f32 _, _]
    | [.f64 _, .i32 _] | [.f64 _, .i64 _] | [.f64 _, .f32 _] | _ :: _ :: _ :: _ =>
      simp [floatSpec] at hSp
  · -- 8. Float.neg
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float1 (prog := [.localGet 0, .f64Neg, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.negFunction, unaryFloatFunction, FirTalos.instructions,
              FirTalos.instruction, FirTalos.findFVar?, valueParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [.i32 _] | [.i64 _] | [.f32 _] | _ :: _ :: _ => simp [floatSpec] at hSp
  · -- 9. Float.beq
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x, .f64 y] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_floatDecision hS hC hR hAdapted hNotImp hFound hPages
        rfl rfl rfl
        (by simp [ResidentFloat.beqFunction, decisionFloatFunction, retypeUInt8,
              FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
              leftParam, rightParam, raw32Local, savedScratchLocal, uint8ResultLocal,
              bind, Except.bind, pure, Except.pure])
        (fun _ _ _ _ _ => Wasm.wp_f64Eq_cons)
    | [] | [_] | [.i32 _, _] | [.i64 _, _] | [.f32 _, _]
    | [.f64 _, .i32 _] | [.f64 _, .i64 _] | [.f64 _, .f32 _] | _ :: _ :: _ :: _ =>
      simp [floatSpec] at hSp
  · -- 10. Float.decLt
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x, .f64 y] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_floatDecision hS hC hR hAdapted hNotImp hFound hPages
        rfl rfl rfl
        (by simp [ResidentFloat.decLtFunction, decisionFloatFunction, retypeUInt8,
              FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
              leftParam, rightParam, raw32Local, savedScratchLocal, uint8ResultLocal,
              bind, Except.bind, pure, Except.pure])
        (fun _ _ _ _ _ => Wasm.wp_f64Lt_cons)
    | [] | [_] | [.i32 _, _] | [.i64 _, _] | [.f32 _, _]
    | [.f64 _, .i32 _] | [.f64 _, .i64 _] | [.f64 _, .f32 _] | _ :: _ :: _ :: _ =>
      simp [floatSpec] at hSp
  · -- 11. Float.decLe
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x, .f64 y] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_floatDecision hS hC hR hAdapted hNotImp hFound hPages
        rfl rfl rfl
        (by simp [ResidentFloat.decLeFunction, decisionFloatFunction, retypeUInt8,
              FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
              leftParam, rightParam, raw32Local, savedScratchLocal, uint8ResultLocal,
              bind, Except.bind, pure, Except.pure])
        (fun _ _ _ _ _ => Wasm.wp_f64Le_cons)
    | [] | [_] | [.i32 _, _] | [.i64 _, _] | [.f32 _, _]
    | [.f64 _, .i32 _] | [.f64 _, .i64 _] | [.f64 _, .f32 _] | _ :: _ :: _ :: _ =>
      simp [floatSpec] at hSp
  · -- 12. Float.abs
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float1 (prog := [.localGet 0, .f64Abs, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.absFunction, unaryFloatFunction, FirTalos.instructions,
              FirTalos.instruction, FirTalos.findFVar?, valueParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [.i32 _] | [.i64 _] | [.f32 _] | _ :: _ :: _ => simp [floatSpec] at hSp
  · -- 13. Float.sqrt
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float1 (prog := [.localGet 0, .f64Sqrt, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.sqrtFunction, unaryFloatFunction, FirTalos.instructions,
              FirTalos.instruction, FirTalos.findFVar?, valueParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [.i32 _] | [.i64 _] | [.f32 _] | _ :: _ :: _ => simp [floatSpec] at hSp
  · -- 14. Float.floor
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float1 (prog := [.localGet 0, .f64Floor, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.floorFunction, unaryFloatFunction, FirTalos.instructions,
              FirTalos.instruction, FirTalos.findFVar?, valueParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [.i32 _] | [.i64 _] | [.f32 _] | _ :: _ :: _ => simp [floatSpec] at hSp
  · -- 15. Float.round
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_roundFunction hS hAdapted hNotImp hFound
    | [] | [.i32 _] | [.i64 _] | [.f32 _] | _ :: _ :: _ => simp [floatSpec] at hSp
  · -- 16. Float.toUInt64
    intro f hf hS hC hR hSp; cases hf
    match args with
    | [.f64 x] =>
      simp [floatSpec] at hSp; subst res
      exact terminatesWith_float1 (prog := [.localGet 0, .i64TruncSatF64U, .ret])
        hS hC hR hAdapted hNotImp hFound rfl rfl rfl
        (by simp [ResidentFloat.toUInt64Function, FirTalos.instructions, FirTalos.instruction,
              FirTalos.findFVar?, valueParam, bind, Except.bind, pure, Except.pure])
        (by simp [Wasm.Locals.get])
    | [] | [.i32 _] | [.i64 _] | [.f32 _] | _ :: _ :: _ => simp [floatSpec] at hSp

/-- Zero-allocation frame corollary: every `PureFloatExt` call leaves the Wasm
store (`mem`, `pages`, `globals`, frontier) identically unchanged (`final = b`),
hence consumes 0 new bytes. -/
theorem pureFloat_zero_allocation_frame {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {decl : Name} {f h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {b : Store Unit} {args : List Wasm.Value} {res : Wasm.Value} {tail : List Wasm.Value}
    (hPure : PureFloatExt decl) (hf : emittedFloatHelper decl = some f)
    (hSame : Same f h) (hAdapted : FirTalos.function sm h = .ok g)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some g)
    (hPages : 0 < b.mem.pages)
    (hSpec : floatSpec decl args = some res) :
    TerminatesWith {} n idx b (args.reverse ++ tail)
      (fun final values => final.mem = b.mem ∧ final.globals = b.globals ∧ values = res :: tail) := by
  obtain ⟨N, hRun⟩ := terminatesWith_pureFloat hPure hf hSame hAdapted hNotImp hFound hPages hSpec
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st, hExec, hEq, hOut⟩ := hRun fuel hle
  cases hEq
  exact ⟨out, b, hExec, ⟨rfl, rfl, hOut⟩⟩

/-! ## 5. `Linking.Operation` Discharge (`FloatFollows`, `operation_float`, `HostedStoreRel`) -/

/-- Pure IEEE-754 external-call specification: successful non-panicCore calls
to `name` apply `floatLaneSpec name` to the decoded argument lanes with
unchanged heap and unchanged world. -/
def FloatFollows (E : ConcreteExternalImpl) (name : Name) : Prop :=
  ∀ {q : ConcreteExternalRequest} {rt : ConcreteRuntimeState} {a : ConcreteExternalResponse},
    q.name = name → q.isPanicCore = false → E.call q rt = .ok a →
    floatLaneSpec name q.args.toList = some a.value ∧
      a.heap = rt.heap ∧ a.world = rt.world

/-- Every `HostedStoreRel`-related store has `0 < b.mem.pages` (since
`heapBase = 1024 ≤ start ≤ heapCursor ≤ memory.size ≤ t.memory.size = b.mem.pages * 65536`). -/
theorem hostedStoreRel_pages_pos {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b) :
    0 < b.mem.pages := by
  obtain ⟨t, hMemRel, hMir⟩ := rel.store.memory
  have hBase : 0 < heapBase := by decide
  have hPos : 0 < a.host.runtime.heap.heapCursor :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hBase rel.startBase) rel.startLe
  have hIn : a.host.runtime.heap.heapCursor ≤ a.host.runtime.heap.memory.size :=
    rel.frontier.cursorInBounds
  have hLe : a.host.runtime.heap.memory.size ≤ t.memory.size := hMir.size
  have hSz : t.memory.size = b.mem.pages * wasmPageBytes := hMemRel.size_eq
  have hPage : wasmPageBytes = 65536 := rfl
  rw [hPage] at hSz
  omega

/-- **Unified `Linking.Operation` Theorem for All 16 `PureFloatExt` Declarations:**
Packages every `PureFloatExt` helper (up to `HelperStays.Same`) as a
`Linking.Operation` over any store relation `R` with `0 < b.mem.pages` that
is invariant under silent zero-heap/zero-world external responses. -/
theorem operation_float {V : Type} {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i : Nat} {imp : Wasm.ImportDecl}
    {op : ExternalOperation} {kind : AbiKind}
    {sm : Fir.Wasm.Module} {f h : Fir.Wasm.Function} {g : Wasm.Function}
    (hPure : PureFloatExt op.name)
    (hNotPanic : op.isPanicCore = false)
    (hf : emittedFloatHelper op.name = some f)
    (hSame : Same f h)
    (hSigParams : op.signature.params = f.params.map (·.2))
    (pagesPos : ∀ {a b}, R a b → 0 < b.mem.pages)
    (silentExternal : ∀ {a b q resp},
      q.name = op.name → q.isPanicCore = false →
      resp.heap = a.host.runtime.heap → resp.world = a.host.runtime.world →
      R a b → R (replaceRuntime a (a.host.runtime.applyExternalResponse q resp)) b)
    (follows : ∀ {a b}, R a b → FloatFollows a.host.externals op.name)
    (fault : ReadFault R ends (externalFn op kind))
    (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm h = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op kind)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  simp only [externalFn, externalStep] at ran
  cases hLanes : decodePhysicalLanes 0 op.signature.params.toList args with
  | error e => rw [hLanes] at ran; simp [trap] at ran
  | ok lanes =>
    rw [hLanes] at ran
    dsimp only at ran
    unfold ConcreteExternalImpl.invoke at ran
    cases hCall : a.host.externals.call (concreteExternalRequest op kind lanes.toArray) a.host.runtime with
    | error e => rw [hCall] at ran; simp [trap] at ran
    | ok resp =>
      rw [hCall] at ran
      simp only [bind, Except.bind, pure, Except.pure] at ran
      split at ran
      · cases ran
        obtain ⟨hLaneSpec, hHeapEq, hWorldEq⟩ :=
          follows rel rfl hNotPanic hCall
        have hLanes' : decodePhysicalLanes 0 (f.params.map (·.2)).toList args = .ok lanes := by
          rwa [← hSigParams]
        have hLaneSpec' : floatLaneSpec op.name lanes = some resp.value := by
          simpa [concreteExternalRequest] using hLaneSpec
        have hSpec := floatLaneSpec_agrees_floatSpec hPure hf hLanes' hLaneSpec'
        obtain ⟨N, hTerm⟩ := terminatesWith_pureFloat (b := b) (tail := tail)
          hPure hf hSame adapted (by rw [closed]; rfl) (by rw [closed]; exact found)
          (pagesPos rel) hSpec
        refine ⟨N, fun fuel hle => ?_⟩
        obtain ⟨out, st, hExec, hEq, hOut⟩ := hTerm fuel hle
        cases hEq
        refine ⟨out, b, hExec, ?_, ?_⟩
        · rw [hOut, resultsLen]; rfl
        · exact silentExternal rfl hNotPanic hHeapEq hWorldEq rel
      · simp [trap] at ran

/-- Specialized `Linking.Operation` over `HostedStoreRel` with `ReportImage`:
discharges `0 < b.mem.pages` and `silentExternal` directly from `HostedStoreRel`
whenever `obs` assigns no observation to the pure Float external event. -/
theorem operation_float_hosted {V : Type} {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {T : Table} {start gSlot world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {obs : ConcreteExternalEvent → Option Observed}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {imp : Wasm.ImportDecl}
    {op : ExternalOperation} {kind : AbiKind}
    {sm : Fir.Wasm.Module} {f h : Fir.Wasm.Function} {g : Wasm.Function}
    (hPure : PureFloatExt op.name)
    (hNotPanic : op.isPanicCore = false)
    (hf : emittedFloatHelper op.name = some f)
    (hSame : Same f h)
    (hSigParams : op.signature.params = f.params.map (·.2))
    (hSilentObs : ∀ {q : ConcreteExternalRequest} {hp : MemoryState} {w w' : Nat} {val : LaneValue},
      q.name = op.name → q.isPanicCore = false → obs (q.event hp w val w') = none)
    (follows : ∀ {a b},
      HostedStoreRel n T start gSlot world0 dispatch descriptors (ReportImage n obs) a b →
      FloatFollows a.host.externals op.name)
    (fault : ReadFault
      (HostedStoreRel n T start gSlot world0 dispatch descriptors (ReportImage n obs))
      HostedExhausted (externalFn op kind))
    (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm h = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op kind)) :
    Operation m n env
      (HostedStoreRel n T start gSlot world0 dispatch descriptors (ReportImage n obs))
      view full HostedExhausted z k [.call i] := by
  refine operation_float hPure hNotPanic hf hSame hSigParams
    (fun rel => hostedStoreRel_pages_pos rel) ?_ follows fault
    closed emitted adapted found imported resultsLen host
  intro a b q resp hName hNP hHeap hWorld rel
  have hEventObs : obs (q.event a.host.runtime.heap a.host.runtime.world resp.value resp.world) = none :=
    hSilentObs hName hNP
  refine {
    store := {
      memory := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using rel.store.memory
      lists := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using rel.store.lists
      frontier := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using rel.store.frontier
    }
    startBase := rel.startBase
    startLe := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using rel.startLe
    releasedAbove := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using rel.releasedAbove
    frontier := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using rel.frontier
    pageAlign := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using rel.pageAlign
    zeroTail := rel.zeroTail
    cap := rel.cap
    separate := rel.separate
    distinct := rel.distinct
    globals := rel.globals
    world := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hWorld] using rel.world
    low := by
      simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse] using
        rel.low.silent hEventObs
    dispatchEq := rel.dispatchEq
    descriptorsEq := rel.descriptorsEq
    noFailure := rfl
  }

/-! ## 6. Complete 42-Step Linker Placement (`FloatMaker`, `ExtDoes`, `ExtKnown`, `ExternalSlots.Installs`) -/

section ExternalPlacement

/-- `FloatMaker` maps each `PureFloatExt` declaration to its emitted helper and
direct call `[.call (.declaration f.name)]`. -/
def FloatMaker : ExtMaker := fun decl p f =>
  PureFloatExt decl ∧ emittedFloatHelper decl = some f ∧ p = [.call (.declaration f.name)]

/-- `ExternalSlots.Installs` predicate for `PureFloatExt`. -/
def FloatInstallMaker (decl : Name) (f : Fir.Wasm.Function) : Prop :=
  PureFloatExt decl ∧ emittedFloatHelper decl = some f

/-- Every `ExternalSlots.Installs FloatInstallMaker decl step` yields
`ExtDoes FloatMaker decl step`. -/
theorem extDoes_of_installs {decl : Name} {step : ResidentLinker.Step}
    (hInst : Installs FloatInstallMaker decl step) :
    ExtDoes FloatMaker decl step := by
  intro m out ok
  rcases hInst m out ok with hSlots | ⟨f, ⟨hPure, hf⟩, hRooted, _, hSlots⟩
  · refine ⟨[.call (.declaration decl)], .inl rfl, fun i fn at_ cf => ?_⟩
    obtain ⟨g, atg, hSlot⟩ := hSlots i fn at_
    exact ⟨g, atg, (hSlot cf).2⟩
  · refine ⟨[.call (.declaration f.name)],
      .inr ⟨f, ⟨hPure, hf, rfl⟩, hRooted, by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩⟩,
      fun i fn at_ cf => ?_⟩
    obtain ⟨g, atg, hSlot⟩ := hSlots i fn at_
    exact ⟨g, atg, (hSlot cf).2⟩

private theorem extBeside_refl {P : Name → Prop} {f : Fir.Wasm.Function} (c : Cells f) :
    ExtBeside P f f := ⟨rfl, c, fun _ _ _ at_ _ => at_⟩

private theorem extBeside_trans {P : Name → Prop} {f g h : Fir.Wasm.Function}
    (x : ExtBeside P f g) (y : ExtBeside P g h) : ExtBeside P f h :=
  ⟨y.name.trans x.name, y.cells, fun j l b at_ c => y.stays j l b (x.stays j l b at_ c) c⟩

private def ExtTrack (P : Name → Prop) (a b : Array Fir.Wasm.Function) : Prop :=
  ∀ (i : Nat) f, a[i]? = some f → ∃ g, b[i]? = some g ∧ (Cells f → ExtBeside P f g)

private theorem extTrack_refl {P : Name → Prop} (a : Array Fir.Wasm.Function) : ExtTrack P a a :=
  fun _ f at_ => ⟨f, at_, fun c => extBeside_refl c⟩

private theorem extTrack_trans {P : Name → Prop} {a b c : Array Fir.Wasm.Function}
    (x : ExtTrack P a b) (y : ExtTrack P b c) : ExtTrack P a c := by
  intro i f at_
  obtain ⟨g, atg, first⟩ := x i f at_
  obtain ⟨h, ath, second⟩ := y i g atg
  exact ⟨h, ath, fun cf => extBeside_trans (first cf) (second (first cf).cells)⟩

private theorem extTrack_append {P : Name → Prop} {a b : Array Fir.Wasm.Function}
    (x : ExtTrack P a b) (extra : Array Fir.Wasm.Function) : ExtTrack P a (b ++ extra) := by
  intro i f at_
  obtain ⟨g, atg, bes⟩ := x i f at_
  exact ⟨g, by rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp atg).1, atg], bes⟩

private theorem extTrack_push {P : Name → Prop} {a b : Array Fir.Wasm.Function}
    (x : ExtTrack P a b) (extra : Fir.Wasm.Function) : ExtTrack P a (b.push extra) := by
  rw [← Array.append_singleton]; exact extTrack_append x #[extra]

private theorem extTrack_map {P : Name → Prop} {a : Array Fir.Wasm.Function}
    {φ : Fir.Wasm.Function → Fir.Wasm.Function}
    (each : ∀ f, Cells f → ExtBeside P f (φ f)) : ExtTrack P a (a.map φ) := by
  intro i f at_
  exact ⟨φ f, by rw [Array.getElem?_map, at_]; rfl, fun cf => each f cf⟩

private theorem extTrack_mapM {P : Name → Prop} {ε : Type} {a b : Array Fir.Wasm.Function}
    {φ : Fir.Wasm.Function → Except ε Fir.Wasm.Function}
    (each : ∀ f g, Cells f → φ f = .ok g → ExtBeside P f g)
    (ok : a.mapM φ = .ok b) : ExtTrack P a b := by
  have key : ∀ (xs ys : List Fir.Wasm.Function), xs.mapM φ = .ok ys →
      ∀ (i : Nat) f, xs[i]? = some f → ∃ g, ys[i]? = some g ∧ (Cells f → ExtBeside P f g) := by
    intro xs
    induction xs with
    | nil => intro ys ok i f at_; cases at_
    | cons x xs ih =>
      intro ys ok i f at_
      rw [List.mapM_cons] at ok
      obtain ⟨y, first, ok⟩ := bind_ok ok
      obtain ⟨ys', rest, ok⟩ := bind_ok ok
      cases ok
      cases i with
      | zero => cases at_; exact ⟨y, rfl, fun cf => each x y cf first⟩
      | succ j => exact ih ys' rest j f at_
  rw [Array.mapM_eq_mapM_toList] at ok
  obtain ⟨ys, hMap, hPure⟩ := bind_ok ok
  cases hPure
  intro i f at_
  simpa using key a.toList ys hMap i f (by simpa using at_)

private theorem extTrack_foldlM {P : Name → Prop} {ε α : Type}
    {step : Array Fir.Wasm.Function → α → Except ε (Array Fir.Wasm.Function)}
    (each : ∀ a x b, step a x = .ok b → ExtTrack P a b)
    {xs : Array α} {a b : Array Fir.Wasm.Function}
    (ok : xs.foldlM step a = .ok b) : ExtTrack P a b := by
  have key : ∀ (ys : List α) a b, ys.foldlM step a = .ok b → ExtTrack P a b := by
    intro ys
    induction ys with
    | nil => intro a b ok; cases ok; exact extTrack_refl _
    | cons x ys ih =>
      intro a b ok
      rw [List.foldlM_cons] at ok
      obtain ⟨mid, first, ok⟩ := bind_ok ok
      exact extTrack_trans (each a x mid first) (ih mid b ok)
  rw [← Array.foldlM_toList] at ok
  exact key xs.toList a b ok

private theorem extTrack_forInOf {P : Name → Prop} {ε α σ : Type}
    (view : σ → Array Fir.Wasm.Function)
    {body : α → σ → Except ε (ForInStep σ)}
    (each : ∀ x s r, body x s = .ok r → ExtTrack P (view s) (view r.value))
    {xs : Array α} {s t : σ}
    (ok : forIn xs s body = .ok t) : ExtTrack P (view s) (view t) := by
  have key : ∀ (ys : List α) s t, forIn ys s body = .ok t → ExtTrack P (view s) (view t) := by
    intro ys
    induction ys with
    | nil => intro s t ok; cases ok; exact extTrack_refl _
    | cons x ys ih =>
      intro s t ok
      rw [List.forIn_cons] at ok
      obtain ⟨r, first, ok⟩ := bind_ok ok
      cases r with
      | done u => cases ok; exact each x s (.done t) first
      | yield u => exact extTrack_trans (each x s (.yield u) first) (ih u t ok)
  rw [← Array.forIn_toList] at ok
  exact key xs.toList s t ok

private theorem extTrack_forIn {P : Name → Prop} {ε α : Type}
    {body : α → Array Fir.Wasm.Function → Except ε (ForInStep (Array Fir.Wasm.Function))}
    (each : ∀ x a r, body x a = .ok r → ExtTrack P a r.value)
    {xs : Array α} {a b : Array Fir.Wasm.Function}
    (ok : forIn xs a body = .ok b) : ExtTrack P a b :=
  extTrack_forInOf id each ok

private theorem extBeside_of_rewriter {P : Name → Prop} {φ : Instruction → Instruction}
    (w : Rewriter φ)
    (calls : ∀ n, P n → φ (.call (.declaration n)) = .call (.declaration n))
    (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside P f { f with body := f.body.map φ } where
  name := rfl
  cells := ⟨cf.name, fun i mem => by
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, b, rfl⟩ := cf.blocks j inside
    exact ⟨l, b.map φ, w.block l b⟩⟩
  stays j l b at_ c := by
    rw [List.getElem?_map, at_]
    exact congrArg some ((w.block l b).trans (congrArg (Fir.Wasm.Instruction.block l)
      (w.fixed calls (W := fun _ => False) (fun _ h => h.elim) b c)))

private theorem extBeside_of_rewriterMany {P : Name → Prop}
    {ψ : List Instruction → List Instruction} {φ : Instruction → List Instruction}
    (w : RewriterMany ψ φ)
    (calls : ∀ n, P n → φ (.call (.declaration n)) = [.call (.declaration n)])
    (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside P f { f with body := ψ f.body } := by
  have shape : ψ f.body = f.body.map fun i => (φ i).headD i := by
    rw [w.list]
    have key : ∀ p : List Instruction, (∀ i ∈ p, ∃ l b, i = .block l b) →
        p.flatMap φ = p.map fun i => (φ i).headD i := by
      intro p
      induction p with
      | nil => intro _; rfl
      | cons i p ih =>
        intro all
        obtain ⟨l, b, rfl⟩ := all i (by simp)
        rw [List.flatMap_cons, List.map_cons, ih fun j mem => all j (by simp [mem]), w.block]
        rfl
    exact key _ cf.blocks
  refine ⟨rfl, ⟨cf.name, ?_⟩, ?_⟩
  · rw [shape]
    intro i mem
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, b, rfl⟩ := cf.blocks j inside
    exact ⟨l, ψ b, by simp [w.block]⟩
  · intro j l b at_ c
    rw [shape, List.getElem?_map, at_]
    simp [w.block, w.fixed calls (W := fun _ => False) (fun _ h => h.elim) b c]

private def FloatExtOutside (r : Array ResidentCallSite.Rewrite) : Prop :=
  ∀ x ∈ r, ∀ n, PureFloatExt n → x.target ≠ .declaration n

private theorem FloatExtOutside.filter {r : Array ResidentCallSite.Rewrite}
    (h : FloatExtOutside r) (p : ResidentCallSite.Rewrite → Bool) : FloatExtOutside (r.filter p) :=
  fun x mem => h x (Array.mem_filter.mp mem).1

private theorem FloatExtOutside.ite {r : Array ResidentCallSite.Rewrite}
    (h : FloatExtOutside r) (c : Bool) : FloatExtOutside (if c then r else #[]) := by
  cases c
  · intro x mem; simp at mem
  · exact h

section CallSiteExtTrack
open private rewriteInstructions rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentCallSite

private theorem extTrack_callSites {r : Array ResidentCallSite.Rewrite}
    (out : FloatExtOutside r) {m : Fir.Wasm.Module} {b : Array Fir.Wasm.Function}
    (ok : ResidentCallSite.rewriteModuleFunctions r m = .ok b) :
    ExtTrack PureFloatExt m.functions b := by
  unfold ResidentCallSite.rewriteModuleFunctions at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  refine extTrack_mapM (fun f g cf hg => ?_) ok
  unfold rewriteFunction at hg
  obtain ⟨x, reserved, hg⟩ := bind_ok hg
  cases hg
  have hRef := refine_same r f
  have hRefBeside : ExtBeside PureFloatExt f (ResidentCallSite.refineFunctionLocals r f) :=
    ⟨hRef.name, ⟨by rw [hRef.name]; exact cf.name, by rw [hRef.body]; exact cf.blocks⟩,
      fun j l p at_ _ => by rw [hRef.body]; exact at_⟩
  have hResKeep := FirTalos.Linker.reserveLocals_keeps reserved
  have hResBody : x.body = (ResidentCallSite.refineFunctionLocals r f).body := by
    rw [hResKeep.body, FirTalos.Linker.subst_keep]
  have hResBeside : ExtBeside PureFloatExt (ResidentCallSite.refineFunctionLocals r f) x :=
    ⟨hResKeep.name,
      ⟨by rw [hResKeep.name]; exact hRefBeside.cells.name,
        by rw [hResBody]; exact hRefBeside.cells.blocks⟩,
      fun j l p at_ _ => by rw [hResBody]; exact at_⟩
  have hRewrite : ExtBeside PureFloatExt x { x with body := rewriteInstructions r x.body } := by
    refine extBeside_of_rewriterMany (φ := rewriteInstruction r)
      (by rewriterMany rewriteInstructions rewriteInstruction) (fun n hn => ?_) x hResBeside.cells
    rw [rewriteInstruction]
    have hNone : r.find? (·.target == .declaration n) = none := by
      rw [Array.find?_eq_none]
      exact fun y mem eq => out y mem n hn (beq_iff_eq.mp eq)
    rw [hNone]
  exact extBeside_trans (extBeside_trans hRefBeside hResBeside) hRewrite
end CallSiteExtTrack

private theorem extTrack_imp {P Q : Name → Prop} {a b : Array Fir.Wasm.Function}
    (imp : ∀ n, Q n → P n) (h : ExtTrack P a b) : ExtTrack Q a b := by
  intro i f at_
  obtain ⟨g, atg, bes⟩ := h i f at_
  exact ⟨g, atg, fun cf =>
    let b := bes cf
    ⟨b.name, b.cells, fun j l body hb hc => b.stays j l body hb (hc.imp imp _)⟩⟩

private theorem installs_of_extTrack {decl : Name} {step : ResidentLinker.Step}
    (hPure : PureFloatExt decl)
    (h : ∀ m, Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (applyStep false step m)) :
    Installs FloatInstallMaker decl step := by
  intro m out ok
  left
  intro i fn at_
  obtain ⟨g, atg, bes⟩ := extTrack_imp (fun n (hn : n = decl) => hn ▸ hPure) (h m out ok) i fn at_
  exact ⟨g, atg, fun cf =>
    ⟨(bes cf).cells, fun j l block =>
      (bes cf).stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩)⟩⟩

private theorem extAbsent {ds : Array Name}
    (none : ds.all (fun n => !pureFloatDecls.contains n) = true)
    {n : Name} (h : PureFloatExt n) : ds.contains n = false := by
  rw [Bool.eq_false_iff]
  intro mem
  have := Array.all_eq_true_iff_forall_mem.mp none n (Array.contains_iff_mem.mp mem)
  simp [PureFloatExt] at h
  simp [h] at this

private theorem extAbsent_filter {ds : Array Name}
    (none : ds.all (fun n => !pureFloatDecls.contains n) = true) (p : Name → Bool) :
    (ds.filter p).all (fun n => !pureFloatDecls.contains n) = true := by
  rw [Array.all_eq_true_iff_forall_mem] at none ⊢
  exact fun n mem => none n (Array.mem_filter.mp mem).1

private theorem floatExtOutside_of {r : Array ResidentCallSite.Rewrite}
    (h : (r.all fun x => match x.target with
      | .declaration n => !pureFloatDecls.contains n
      | _ => true) = true) :
    FloatExtOutside r := by
  intro x mem n hn eq
  have hX := Array.all_eq_true_iff_forall_mem.mp h x mem
  rw [eq] at hX
  simp [PureFloatExt] at hn
  simp [hn] at hX

private theorem pure_ne_named {n target : Name} (h : PureFloatExt n)
    (hOut : pureFloatDecls.contains target = false) : n ≠ target := by
  rintro rfl; unfold PureFloatExt at h; rw [hOut] at h; cases h

/-! ### Disjointness of all non-Float emitter registries from `PureFloatExt` -/

private theorem numeric_disjoint_fl :
    (ResidentNumeric.externalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem numeric_extNames_disjoint_fl :
    ((ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).all fun n =>
      !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem hash_disjoint_fl :
    (ResidentHash.externalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem string_disjoint_fl :
    (ResidentString.externalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem string_avail_disjoint_fl :
    (ResidentString.availableExternalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem natArith_disjoint_fl :
    (ResidentNatArithmetic.externalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem fixedWidth_disjoint_fl :
    (ResidentFixedWidth.externalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem usize_disjoint_fl :
    (ResidentUSize.externalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem array_disjoint_fl :
    (ResidentArray.externalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem array_avail_disjoint_fl :
    (ResidentArray.availableExternalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem byteArray_disjoint_fl :
    (ResidentByteArray.externalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem fallback_disjoint_fl :
    (ResidentFallback.externalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel
private theorem scalarBox_disjoint_fl :
    (ResidentScalarBox.externalDeclarations.all fun n => !pureFloatDecls.contains n) = true := by
  decide +kernel

private theorem runtime_flOutside : FloatExtOutside ResidentRuntime.callSiteRewrites :=
  floatExtOutside_of (by decide +kernel)
private theorem natArith_flOutside : FloatExtOutside ResidentNatArithmetic.callSiteRewrites :=
  floatExtOutside_of (by decide +kernel)
private theorem natShift_flOutside : FloatExtOutside ResidentNatShift.callSiteRewrites :=
  floatExtOutside_of (by decide +kernel)
private theorem usize_flOutside : FloatExtOutside ResidentUSize.callSiteRewrites :=
  floatExtOutside_of (by decide +kernel)
private theorem array_flOutside : FloatExtOutside ResidentArray.trustedCallSiteRewrites :=
  floatExtOutside_of (by decide +kernel)
open private internalCallSiteRewrites from Fir.Wasm.Emit.ResidentBigNumeric in
private theorem big_flOutside : FloatExtOutside internalCallSiteRewrites :=
  floatExtOutside_of (by decide +kernel)

local macro "fl_added" : tactic => `(tactic| repeat' first
  | with_reducible exact extTrack_refl _
  | refine extTrack_append ?_ _
  | refine extTrack_push ?_ _
  | split)

/-! ### `ExtTrack PureFloatExt` for every non-Float, non-tail-call, non-`cacheSets` step -/

section NonTargetSteps

private theorem extTrack_allocator (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentAllocator.install m false) := by
  unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added

section
open private rewriteInstruction installBinding from Fir.Wasm.Emit.ResidentConstructor
private theorem ctor_flRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFloatExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun _ _ => by rw [rewriteInstruction] <;> simp) f cf

private theorem ctor_flInstalls {a b : Array Fir.Wasm.Function} {x : _}
    (ok : installBinding a x = .ok b) : ExtTrack PureFloatExt a b := by
  have : Post (fun b => ExtTrack PureFloatExt a b) (installBinding a x) := by
    unfold installBinding; post; all_goals fl_added
  exact this _ ok

private theorem extTrack_constructors (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentConstructor.internalizeConstructors m false) := by
  unfold ResidentConstructor.internalizeConstructors; simp only [Bool.false_eq_true, ite_false]
  post; all_goals
    exact extTrack_trans (extTrack_map (ctor_flRewrites _))
      (extTrack_foldlM (fun _ _ _ => ctor_flInstalls) (by assumption))
end

section
open private rewriteInstruction installBinding internalizeMatching from Fir.Wasm.Emit.ResidentLiteral
private theorem lit_flRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFloatExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun _ _ => by rw [rewriteInstruction] <;> simp) f cf

private theorem lit_flInstalls {a b : Array Fir.Wasm.Function} {x : _}
    (ok : installBinding a x = .ok b) : ExtTrack PureFloatExt a b := by
  have : Post (fun b => ExtTrack PureFloatExt a b) (installBinding a x) := by
    unfold installBinding; post; all_goals fl_added
  exact this _ ok

private theorem extTrack_literals (p : RuntimeOp → Bool) (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (internalizeMatching p m false) := by
  unfold internalizeMatching; simp only [Bool.false_eq_true, ite_false]
  post; all_goals
    exact extTrack_trans (extTrack_map (lit_flRewrites _))
      (extTrack_foldlM (fun _ _ _ => lit_flInstalls) (by assumption))
end

section
open private rewriteInstruction installBinding from Fir.Wasm.Emit.ResidentScalarBox
private theorem box_flRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFloatExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun n hn => by rw [rewriteInstruction, extAbsent scalarBox_disjoint_fl hn]; rfl) f cf

private theorem box_flInstalls {a b : Array Fir.Wasm.Function} {x : _}
    (ok : installBinding a x = .ok b) : ExtTrack PureFloatExt a b := by
  have : Post (fun b => ExtTrack PureFloatExt a b) (installBinding a x) := by
    unfold installBinding; post; all_goals fl_added
  exact this _ ok

private theorem extTrack_scalarBoxes_ops (m : Fir.Wasm.Module) (ops : Array RuntimeOp) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentScalarBox.internalizeOperations m ops false) := by
  unfold ResidentScalarBox.internalizeOperations; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_trans (extTrack_map (box_flRewrites _))
      (extTrack_foldlM (fun _ _ _ => box_flInstalls) (by assumption))

private theorem extTrack_scalarBoxes (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentScalarBox.internalizeAvailable m false) :=
  extTrack_scalarBoxes_ops m _
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentReferenceCount
private theorem inc_flRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFloatExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun _ _ => by rw [rewriteInstruction] <;> simp) f cf

private theorem extTrack_increments (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentReferenceCount.internalizeIncrements m false) := by
  unfold ResidentReferenceCount.internalizeIncrements; simp only [Bool.false_eq_true, ite_false]
  post; all_goals
    refine extTrack_trans (extTrack_push (extTrack_refl _) _)
      (extTrack_trans (extTrack_map (inc_flRewrites _))
        (extTrack_forIn (fun x a r ok => ?_) (by assumption)))
    revert r
    change Post (fun r : ForInStep (Array Fir.Wasm.Function) => ExtTrack PureFloatExt a r.value) _
    post; all_goals fl_added
end

section
open private rewriteInstruction specializeCheckedDecrementInstructions
  from Fir.Wasm.Emit.ResidentRelease
private theorem specialize_flFixed (ls : LocalKinds) :
    ∀ p, Calls PureFloatExt p → specializeCheckedDecrementInstructions ls p = p
  | [], _ => by rw [specializeCheckedDecrementInstructions]
  | i :: is, ok => by
    rw [Calls] at ok
    have rest := specialize_flFixed ls is ok.2
    have away : ∀ a o q, is ≠ .call (.runtime (.dec a true o)) :: q := by
      intro a o q e; rw [e, Calls, CallsOne] at ok; exact ok.2.1
    cases i
    case block l b =>
      rw [CallsOne] at ok
      rw [specializeCheckedDecrementInstructions, rest, specialize_flFixed ls b ok.1]
    case loop l b =>
      rw [CallsOne] at ok
      rw [specializeCheckedDecrementInstructions, rest, specialize_flFixed ls b ok.1]
    case ifElse a b =>
      rw [CallsOne] at ok
      rw [specializeCheckedDecrementInstructions, rest,
        specialize_flFixed ls a ok.1.1, specialize_flFixed ls b ok.1.2]
    all_goals
      rw [specializeCheckedDecrementInstructions, rest] <;>
        first | (intros; contradiction) | (intros; exact away _ _ _ (by assumption))
termination_by p => sizeOf p

private theorem rel_flRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFloatExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun _ _ => by rw [rewriteInstruction] <;> simp) f cf

private theorem extTrack_releases (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentRelease.internalizeReleases m false) := by
  unfold ResidentRelease.internalizeReleases; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    refine extTrack_trans (extTrack_map fun f cf => ?_)
      (extTrack_map (rel_flRewrites _))
    have hBlk := specialize_blocks (f.params.toList ++ f.locals.toList) f.body cf.blocks
    refine ⟨rfl, ⟨cf.name, ?_⟩, ?_⟩
    · intro i mem
      rw [show (ResidentRelease.specializeCheckedDecrementFunction f).body =
        specializeCheckedDecrementInstructions (f.params.toList ++ f.locals.toList) f.body from rfl,
        hBlk] at mem
      obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
      obtain ⟨l, b, rfl⟩ := cf.blocks j inside
      exact ⟨l, _, rfl⟩
    · intro j l b at_ c
      change (specializeCheckedDecrementInstructions (f.params.toList ++ f.locals.toList) f.body)[j]? = _
      rw [hBlk, List.getElem?_map, at_, Option.map_some]
      dsimp only
      rw [specialize_flFixed _ b c]
end

section
open private rewriteInstruction internalizeBindings from Fir.Wasm.Emit.ResidentMutation
private theorem mut_flRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFloatExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun _ _ => by rw [rewriteInstruction] <;> simp) f cf

private theorem extTrack_mutation_bindings (bs : _) (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (internalizeBindings bs m) := by
  unfold internalizeBindings; post; all_goals
    refine extTrack_trans (extTrack_map (mut_flRewrites _))
      (extTrack_forIn (fun x a r ok => ?_) (by assumption))
    revert r
    change Post (fun r : ForInStep (Array Fir.Wasm.Function) => ExtTrack PureFloatExt a r.value) _
    post; all_goals fl_added

private theorem extTrack_setters (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentMutation.internalizeSetters m false) := by
  unfold ResidentMutation.internalizeSetters; simp only [Bool.false_eq_true, ite_false]
  post; all_goals exact extTrack_mutation_bindings _ _ _ ‹_›

private theorem extTrack_tagSetters (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentMutation.internalizeTagSetters m false) := by
  unfold ResidentMutation.internalizeTagSetters; simp only [Bool.false_eq_true, ite_false]
  post; all_goals exact extTrack_mutation_bindings _ _ _ ‹_›
end

section
open private rewriteInstructions rewriteInstruction from Fir.Wasm.Emit.ResidentClosureAllocation
private theorem extTrack_partialApplications (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentClosureAllocation.internalizePartialApplications m false) := by
  unfold ResidentClosureAllocation.internalizePartialApplications
  simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_map (extBeside_of_rewriterMany (φ := rewriteInstruction _)
      (by rewriterMany rewriteInstructions rewriteInstruction)
      (fun n _ => by rw [rewriteInstruction] <;> simp))
end

section
open private internalizeOperation internalizeOperationWithCallSiteRewrites
  internalizeOperationUnchecked internalizeOperationsUnchecked validateOutput
  installClosureApplicationGlobals rewriteRuntimeInstruction rewriteRuntimeInstructionBatch
  from Fir.Wasm.Emit.ResidentRuntime

private theorem extTrack_runtime_output {a : Array Fir.Wasm.Function} (m : Fir.Wasm.Module)
    (h : ExtTrack PureFloatExt a m.functions) :
    Post (fun out => ExtTrack PureFloatExt a out.functions) (validateOutput false m) := by
  unfold validateOutput; simp only [Bool.false_eq_true, ite_false]; exact .pure h

private theorem extTrack_runtime_op (op : RuntimeOp) (n : Name) (f : Fir.Wasm.Function) (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (internalizeOperationUnchecked op n f m) := by
  unfold internalizeOperationUnchecked; post; all_goals fl_added; all_goals
    exact extTrack_map (extBeside_of_rewriter (φ := rewriteRuntimeInstruction _ _)
      (by rewriter rewriteRuntimeInstruction)
      (fun d _ => by rw [rewriteRuntimeInstruction] <;> simp))

private theorem extTrack_runtime_batch (bs : _) (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure (extTrack_refl _)) (fun _ => ?_)
  post; all_goals
    refine extTrack_trans
      (extTrack_map (extBeside_of_rewriter (φ := rewriteRuntimeInstructionBatch _)
        (by rewriter rewriteRuntimeInstructionBatch)
        (fun d _ => by rw [rewriteRuntimeInstructionBatch] <;> simp)))
      (extTrack_forInOf Prod.fst (fun x a r ok => ?_) (by assumption))
    revert r
    change Post (fun r : ForInStep _ => ExtTrack PureFloatExt _ _) _
    post; all_goals first | exact extTrack_refl _ | exact extTrack_push (extTrack_refl _) _

private theorem extTrack_getTag (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentRuntime.internalizeGetTag m false) := by
  unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
  post
  rename_i first _ e
  have kept := extTrack_runtime_op .getTag _ _ _ _ e
  exact extTrack_runtime_output _
    (extTrack_trans (Post.mapError (P := fun b => ExtTrack PureFloatExt m.functions b)
      (fun _ => extTrack_callSites runtime_flOutside) _ (by assumption)) kept)

private theorem extTrack_isShared (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentRuntime.internalizeIsShared m false) := by
  unfold ResidentRuntime.internalizeIsShared internalizeOperation; post
  exact extTrack_runtime_output _ (extTrack_runtime_op .isShared _ _ _ _ ‹_›)

private theorem extTrack_getObjTagNat (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentRuntime.internalizeGetObjTagNat m false) := by
  unfold ResidentRuntime.internalizeGetObjTagNat; post
  all_goals first | exact extTrack_runtime_output _ (extTrack_push (extTrack_refl _) _) | fl_added

private theorem extTrack_readProjections (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentRuntime.internalizeReadProjections m false) := by
  unfold ResidentRuntime.internalizeReadProjections; post
  exact extTrack_runtime_output _ (extTrack_runtime_batch _ _ _ ‹_›)

private theorem extTrack_closureProjections (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentRuntime.internalizeClosureProjections m false) := by
  unfold ResidentRuntime.internalizeClosureProjections
  have same : ∀ (c : Bool) g, (if c then installClosureApplicationGlobals m else (m, g)).1.functions = m.functions := by
    intro c g; cases c <;> rfl
  post; all_goals
    have kept := extTrack_runtime_batch _ _ _ ‹_›
    rw [same] at kept
    exact extTrack_runtime_output _ kept

private theorem extTrack_closureMatches (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentRuntime.internalizeClosureMatches m false) := by
  unfold ResidentRuntime.internalizeClosureMatches; post
  all_goals first
    | with_reducible exact extTrack_refl _
    | rename_i e
      have kept := extTrack_runtime_batch _ _ _ e
      first | exact extTrack_runtime_output _ kept
            | exact extTrack_runtime_output _ (extTrack_trans (extTrack_push (extTrack_refl _) _) kept)
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNumeric
private theorem extTrack_numeric (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentNumeric.internalize m false) := by
  unfold ResidentNumeric.internalize; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun n hn => by rw [rewriteInstruction, extAbsent (extAbsent_filter numeric_disjoint_fl _) hn]; rfl))

private theorem extTrack_numericAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentNumeric.internalizeAvailable m false) := by
  unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun n hn => by rw [rewriteInstruction, extAbsent (extAbsent_filter numeric_disjoint_fl _) hn]; rfl))
end

section
open private rewriteInstruction rewriteFunction replacementNames from Fir.Wasm.Emit.ResidentBigNumeric
private theorem big_fl_replaced (n : Name) (h : PureFloatExt n) :
    replacementNames.get? n = none := by
  have out : ∀ d ∈ ResidentNumeric.externalDeclarations, ResidentNumeric.externalName d ≠ n := by
    intro d mem e
    have hD := Array.all_eq_true_iff_forall_mem.mp numeric_extNames_disjoint_fl
      (ResidentNumeric.externalName d) (Array.mem_map_of_mem mem)
    rw [e] at hD; simp [PureFloatExt] at h; simp [h] at hD
  unfold replacementNames
  rw [← Array.foldl_toList]
  have key : ∀ (xs : List Name) (a : Std.HashMap Name Name),
      (∀ d ∈ xs, ResidentNumeric.externalName d ≠ n) → a.get? n = none →
      (xs.foldl (fun names d => names.insert (ResidentNumeric.externalName d) (ResidentBigNumeric.externalName d)) a).get? n = none := by
    intro xs
    induction xs with
    | nil => intro a _ h; exact h
    | cons x xs ih =>
      intro a out h
      refine ih _ (fun d mem => out d (by simp [mem])) ?_
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      have := out x (by simp); simpa [this] using h
  exact key _ _ (fun d mem => out d (by simpa using mem)) (by simp)

private theorem extTrack_bigNumeric (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentBigNumeric.internalize m false) := by
  unfold ResidentBigNumeric.internalize; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_trans (Post.mapError (P := fun b => ExtTrack PureFloatExt m.functions b)
      (fun _ => extTrack_callSites big_flOutside) _ (by assumption))
      (extTrack_map (extBeside_of_rewriter (φ := rewriteInstruction replacementNames)
        (by rewriter rewriteInstruction) (fun n hn => by rw [rewriteInstruction, big_fl_replaced n hn])))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic
private theorem extTrack_natArith (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentNatArithmetic.internalizeAvailable m false) := by
  unfold ResidentNatArithmetic.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_trans (Post.mapError (P := fun b => ExtTrack PureFloatExt m.functions b)
      (fun _ => extTrack_callSites (natArith_flOutside.filter _)) _ (by assumption))
      (extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
        (fun n hn => by rw [rewriteInstruction, extAbsent (extAbsent_filter natArith_disjoint_fl _) hn]; rfl)))
end

section
open private rewriteInstruction internalizeSelected from Fir.Wasm.Emit.ResidentFixedWidth
private theorem extTrack_fixedWidth (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentFixedWidth.internalizeAvailable m false) := by
  unfold ResidentFixedWidth.internalizeAvailable
  post; all_goals first
    | with_reducible exact extTrack_refl _
    | (unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
       post; all_goals fl_added; all_goals
         exact extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
           (fun n hn => by rw [rewriteInstruction, extAbsent (extAbsent_filter fixedWidth_disjoint_fl _) hn]; rfl)))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentUSize
private theorem extTrack_usize (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentUSize.internalizeAvailable m false) := by
  unfold ResidentUSize.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_trans (Post.mapError (P := fun b => ExtTrack PureFloatExt m.functions b)
      (fun _ => extTrack_callSites (usize_flOutside.filter _)) _ (by assumption))
      (extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
        (fun n hn => by rw [rewriteInstruction, extAbsent (extAbsent_filter usize_disjoint_fl _) hn]; rfl)))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatMod
private theorem extTrack_natMod (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentNatMod.internalize m false) := by
  unfold ResidentNatMod.internalize; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun n hn => by
        rw [rewriteInstruction, ite_eq_right]
        intro e; exact pure_ne_named hn (by decide +kernel) (beq_iff_eq.mp e)))

private theorem extTrack_natModAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentNatMod.internalizeAvailable m false) := by
  unfold ResidentNatMod.internalizeAvailable; post
  all_goals first | exact extTrack_natMod _ | fl_added
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatShift
private theorem extTrack_natShift (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentNatShift.internalizeAvailable m false) := by
  unfold ResidentNatShift.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_trans (Post.mapError (P := fun b => ExtTrack PureFloatExt m.functions b)
      (fun _ => extTrack_callSites (natShift_flOutside.ite _)) _ (by assumption))
      (extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
        (fun n hn => by
          rw [rewriteInstruction, ite_eq_right, ite_eq_right] <;>
            intro e <;>
            exact pure_ne_named hn (by decide +kernel) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).2))))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentPlatform
private theorem extTrack_platform (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentPlatform.internalizeAvailable m false) := by
  unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
  simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun n hn => by
        rw [rewriteInstruction, ite_eq_right]
        intro e; exact pure_ne_named hn (by decide +kernel) (beq_iff_eq.mp e)))
end

private theorem extTrack_ensureString (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentString.ensureHelpers m ds) := by
  unfold ResidentString.ensureHelpers; post; all_goals fl_added

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentName
private theorem extTrack_name (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentName.internalizeAvailable m false) := by
  unfold ResidentName.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_trans (Post.mapError (extTrack_ensureString _ _) _ (by assumption))
      (extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
        (fun n hn => by
          rw [rewriteInstruction, ite_eq_right]
          intro e; exact pure_ne_named hn (by decide +kernel) (beq_iff_eq.mp e))))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentHash
private theorem extTrack_hash (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentHash.internalizeAvailable m false) := by
  unfold ResidentHash.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals first
    | exact extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
        (fun n hn => by rw [rewriteInstruction, extAbsent (extAbsent_filter hash_disjoint_fl _) hn]; rfl))
    | exact extTrack_trans (Post.mapError (extTrack_ensureString _ _) _ (by assumption))
        (extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
          (fun n hn => by rw [rewriteInstruction, extAbsent (extAbsent_filter hash_disjoint_fl _) hn]; rfl)))
end

section
open private rewriteInstruction internalizeSelected from Fir.Wasm.Emit.ResidentString
private theorem str_flRewrites (ds : Array Name)
    (hDisj : ds.all (fun n => !pureFloatDecls.contains n) = true)
    (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFloatExt f { f with body := f.body.map (rewriteInstruction ds) } :=
  extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun n hn => by rw [rewriteInstruction, extAbsent hDisj hn]; rfl) f cf

private theorem extTrack_stringSelected (m : Fir.Wasm.Module) (ds : Array Name)
    (hDisj : ds.all (fun n => !pureFloatDecls.contains n) = true) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (internalizeSelected m ds false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals first
    | exact extTrack_map (str_flRewrites ds hDisj)
    | exact extTrack_trans (extTrack_trans (Post.mapError (extTrack_increments _) _ (by assumption))
        (Post.mapError (extTrack_scalarBoxes_ops _ _) _ (by assumption)))
        (extTrack_map (str_flRewrites ds hDisj))
    | exact extTrack_trans (Post.mapError (extTrack_increments _) _ (by assumption))
        (extTrack_map (str_flRewrites ds hDisj))
    | exact extTrack_trans (Post.mapError (extTrack_scalarBoxes_ops _ _) _ (by assumption))
        (extTrack_map (str_flRewrites ds hDisj))

private theorem extTrack_stringStrict (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentString.internalize m false) :=
  extTrack_stringSelected m _ string_disjoint_fl

private theorem extTrack_stringAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentString.internalizeAvailable m false) := by
  unfold ResidentString.internalizeAvailable; post
  all_goals first
    | exact extTrack_stringSelected _ _ (extAbsent_filter string_avail_disjoint_fl _)
    | fl_added
end

section
open private rewriteInstruction internalizeSelected from Fir.Wasm.Emit.ResidentFallback
private theorem extTrack_fallbackSelected (m : Fir.Wasm.Module) (ds : Array Name)
    (hDisj : ds.all (fun n => !pureFloatDecls.contains n) = true) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (internalizeSelected m ds false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun n hn => by rw [rewriteInstruction, extAbsent hDisj hn]; rfl))

private theorem extTrack_fallbacks (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentFallback.internalize m false) := by
  unfold ResidentFallback.internalize; post
  all_goals first | exact extTrack_fallbackSelected _ _ fallback_disjoint_fl | fl_added

private theorem extTrack_fallbacksAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentFallback.internalizeAvailable m false) := by
  unfold ResidentFallback.internalizeAvailable; post
  all_goals first | exact extTrack_fallbackSelected _ _ (extAbsent_filter fallback_disjoint_fl _) | fl_added
end

section
open private rewriteInstruction internalizeSelected from Fir.Wasm.Emit.ResidentArray
private theorem arr_flRewrites (ds : Array Name)
    (hDisj : ds.all (fun n => !pureFloatDecls.contains n) = true)
    (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFloatExt f { f with body := f.body.map (rewriteInstruction ds) } :=
  extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun n hn => by rw [rewriteInstruction, extAbsent hDisj hn]; rfl) f cf

private theorem extTrack_arraySelected (m : Fir.Wasm.Module) (ds : Array Name)
    (hDisj : ds.all (fun n => !pureFloatDecls.contains n) = true) (c : _) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (internalizeSelected m ds c false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    refine extTrack_trans (Post.mapError (P := fun b => ExtTrack PureFloatExt m.functions b)
      (fun _ => extTrack_callSites ?_) _ (by assumption))
      (extTrack_map (arr_flRewrites ds hDisj))
    all_goals
      intro x mem
      first
        | exact array_flOutside.filter _ x mem
        | (simp at mem; done)
        | (split at mem <;> first | exact array_flOutside.filter _ x mem | (simp at mem; done))

private theorem extTrack_arraysStrict (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentArray.internalize m false) := by
  unfold ResidentArray.internalize; post; all_goals exact extTrack_arraySelected _ _ array_disjoint_fl _

private theorem extTrack_arraysTrusted (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentArray.internalizeTrusted m false) := by
  unfold ResidentArray.internalizeTrusted; post; all_goals exact extTrack_arraySelected _ _ array_disjoint_fl _

private theorem extTrack_arraysAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentArray.internalizeAvailable m false) := by
  unfold ResidentArray.internalizeAvailable; post
  all_goals first
    | with_reducible exact extTrack_refl _
    | exact extTrack_arraySelected _ _ (extAbsent_filter array_avail_disjoint_fl _) _

private theorem extTrack_arraysAvailTrusted (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentArray.internalizeAvailableTrusted m false) := by
  unfold ResidentArray.internalizeAvailableTrusted; post
  all_goals first
    | with_reducible exact extTrack_refl _
    | exact extTrack_arraySelected _ _ (extAbsent_filter array_avail_disjoint_fl _) _
end

section
open private rewriteInstruction internalizeSelected from Fir.Wasm.Emit.ResidentByteArray
private theorem extTrack_byteArraySelected (m : Fir.Wasm.Module) (ds : Array Name)
    (hDisj : ds.all (fun n => !pureFloatDecls.contains n) = true) (c : _) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (internalizeSelected m ds c false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post; all_goals fl_added; all_goals
    exact extTrack_map (extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun n hn => by rw [rewriteInstruction, extAbsent hDisj hn]; rfl))

private theorem extTrack_byteArraysAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentByteArray.internalizeAvailable m false) := by
  unfold ResidentByteArray.internalizeAvailable; post
  all_goals first
    | with_reducible exact extTrack_refl _
    | exact extTrack_byteArraySelected _ _ (extAbsent_filter byteArray_disjoint_fl _) _
    | exact Post.imp (extTrack_byteArraySelected _ _ (extAbsent_filter byteArray_disjoint_fl _) _)
        fun h => extTrack_trans (Post.mapError (extTrack_scalarBoxes_ops _ _) _ (by assumption)) h

private theorem extTrack_byteArraysTrusted (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (ResidentByteArray.internalizeAvailableTrusted m false) := by
  unfold ResidentByteArray.internalizeAvailableTrusted; post
  all_goals first
    | with_reducible exact extTrack_refl _
    | exact extTrack_byteArraySelected _ _ (extAbsent_filter byteArray_disjoint_fl _) _
    | exact Post.imp (extTrack_byteArraySelected _ _ (extAbsent_filter byteArray_disjoint_fl _) _)
        fun h => extTrack_trans (Post.mapError (extTrack_scalarBoxes_ops _ _) _ (by assumption)) h
end

end NonTargetSteps

/-! ### Active Placement Steps: `.floatStrict` and `.floatAvailable` -/

section ActiveSteps
open private runtimeName? rewriteRuntimeInstruction rewriteExternalInstruction
  internalizeRuntimeOne internalizeRuntime from Fir.Wasm.Emit.ResidentFloat

private theorem extTrack_floatOne (m : Fir.Wasm.Module) (op : RuntimeOp) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (internalizeRuntimeOne m op) := by
  unfold internalizeRuntimeOne; post; all_goals fl_added; all_goals
    exact extTrack_map (extBeside_of_rewriter (by rewriter rewriteRuntimeInstruction)
      (fun n _ => by rw [rewriteRuntimeInstruction] <;> simp))

private theorem extTrack_floatRuntime (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
      (internalizeRuntime m) := by
  unfold internalizeRuntime
  intro out ok
  dsimp only at ok
  rw [← Array.foldlM_toList] at ok
  revert ok
  generalize (Array.toList _) = xs
  intro ok
  induction xs generalizing m with
  | nil => cases ok; exact extTrack_refl _
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨c, first, ok⟩ := bind_ok ok
    exact extTrack_trans (extTrack_floatOne _ _ _ first) (ih _ ok)

private theorem floatRewrite_cells (ds : Array Name) (fn : Fir.Wasm.Function) (cf : Cells fn) :
    Cells { fn with body := fn.body.map (rewriteExternalInstruction ds) } := by
  refine ⟨cf.name, fun i mem => ?_⟩
  obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨l, b, rfl⟩ := cf.blocks j inside
  exact ⟨l, b.map (rewriteExternalInstruction ds), by rw [rewriteExternalInstruction]⟩

/-- Placement theorem for `ResidentLinker.Step.floatStrict`:
every `PureFloatExt` declaration is internalized to its rooted, self-contained
helper in `ResidentFloat.externalFunctions`. -/
theorem float_installs_floatStrict {decl : Name} (hPure : PureFloatExt decl) :
    Installs FloatInstallMaker decl .floatStrict := by
  intro m out ok
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold ResidentFloat.internalize at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  have hShape : ∃ mid : Fir.Wasm.Module,
      internalizeRuntime m = .ok mid ∧
      out.functions =
        (mid.functions.map fun fn =>
          { fn with body := fn.body.map (rewriteExternalInstruction ResidentFloat.externalDeclarations) }) ++
        ResidentFloat.externalFunctions := by
    revert out
    change Post (fun o : Fir.Wasm.Module => ∃ mid, internalizeRuntime m = .ok mid ∧
      o.functions = (mid.functions.map fun fn =>
        { fn with body := fn.body.map (rewriteExternalInstruction ResidentFloat.externalDeclarations) }) ++
        ResidentFloat.externalFunctions) _
    post
    all_goals exact ⟨_, by assumption, rfl⟩
  obtain ⟨mid, hRun, hOutFns⟩ := hShape
  have hTrack := extTrack_floatRuntime m mid hRun
  cases hF : emittedFloatHelper decl with
  | none => have hS := emittedFloatHelper_isSome hPure; rw [hF] at hS; cases hS
  | some helper =>
    have hName := emittedFloatHelper_name hPure hF
    have hInExt : ResidentFloat.externalDeclarations.contains decl = true :=
      Array.contains_iff_mem.mpr (pureFloatExt_mem_externalDeclarations hPure)
    have hHelperMem : helper ∈ out.functions := by
      rw [hOutFns]
      exact Array.mem_append_right _ (emittedFloatHelper_mem_externalFunctions hPure hF)
    right
    refine ⟨helper, ⟨hPure, hF⟩, emittedFloatHelper_rooted hPure hF hHelperMem,
      emittedFloatHelper_calls_false hPure hF, ?_⟩
    intro i fn at_
    obtain ⟨midFn, atMid, bes⟩ := hTrack i fn at_
    have hLt : i < mid.functions.size := (Array.getElem?_eq_some_iff.mp atMid).1
    refine ⟨{ midFn with body := midFn.body.map (rewriteExternalInstruction ResidentFloat.externalDeclarations) },
      ?_, fun cf => ⟨floatRewrite_cells _ midFn (bes cf).cells, ?_⟩⟩
    · rw [hOutFns, Array.getElem?_append_left (by simp only [Array.size_map]; exact hLt),
        Array.getElem?_map, atMid]; rfl
    · intro j l block
      have hMidBlk := (bes cf).stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨hPure, trivial⟩)
      simp only [List.getElem?_map, hMidBlk, Option.map_some, rewriteExternalInstruction,
        List.map_cons, List.map_nil, hInExt, ite_true, hName]

/-- Placement theorem for `ResidentLinker.Step.floatAvailable`:
either `decl` is not imported (its probe block stays untouched) or `decl` is
internalized to its rooted, self-contained helper in `out.functions`. -/
theorem float_installs_floatAvailable {decl : Name} (hPure : PureFloatExt decl) :
    Installs FloatInstallMaker decl .floatAvailable := by
  intro m out ok
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold ResidentFloat.internalizeAvailable at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  set present := ResidentFloat.externalDeclarations.filter fun d =>
    m.imports.any (·.declaration? == some d)
  set runtimePresent := m.runtimeOperations.any fun op => (runtimeName? op).isSome
  by_cases hSkip : (present.isEmpty && !runtimePresent) = true
  · simp only [hSkip, ite_true] at ok
    cases ok
    exact .inl (Slots.refl decl m.functions)
  · simp only [hSkip] at ok
    have hShape : ∃ mid : Fir.Wasm.Module,
        internalizeRuntime m = .ok mid ∧
        out.functions =
          (mid.functions.map fun fn =>
            { fn with body := fn.body.map (rewriteExternalInstruction present) }) ++
          (ResidentFloat.externalFunctions.filter fun fn =>
            (present.map ResidentFloat.externalName).contains fn.name) := by
      revert out
      change Post (fun o : Fir.Wasm.Module => ∃ mid, internalizeRuntime m = .ok mid ∧
        o.functions = (mid.functions.map fun fn =>
          { fn with body := fn.body.map (rewriteExternalInstruction present) }) ++
          (ResidentFloat.externalFunctions.filter fun fn =>
            (present.map ResidentFloat.externalName).contains fn.name)) _
      post
      all_goals first | contradiction | exact ⟨_, by assumption, rfl⟩
    obtain ⟨mid, hRun, hOutFns⟩ := hShape
    have hTrack := extTrack_floatRuntime m mid hRun
    by_cases hIn : present.contains decl = true
    · have hMemP : decl ∈ present := Array.contains_iff_mem.mp hIn
      cases hF : emittedFloatHelper decl with
      | none => have hS := emittedFloatHelper_isSome hPure; rw [hF] at hS; cases hS
      | some helper =>
        have hName := emittedFloatHelper_name hPure hF
        have hInFns := emittedFloatHelper_mem_externalFunctions hPure hF
        have hNameIn : (present.map ResidentFloat.externalName).contains helper.name = true := by
          rw [hName, Array.contains_iff_mem]
          exact Array.mem_map_of_mem hMemP
        have hHelperMem : helper ∈ out.functions := by
          rw [hOutFns]
          exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hInFns, hNameIn⟩)
        right
        refine ⟨helper, ⟨hPure, hF⟩, emittedFloatHelper_rooted hPure hF hHelperMem,
          emittedFloatHelper_calls_false hPure hF, ?_⟩
        intro i fn at_
        obtain ⟨midFn, atMid, bes⟩ := hTrack i fn at_
        have hLt : i < mid.functions.size := (Array.getElem?_eq_some_iff.mp atMid).1
        refine ⟨{ midFn with body := midFn.body.map (rewriteExternalInstruction present) },
          ?_, fun cf => ⟨floatRewrite_cells _ midFn (bes cf).cells, ?_⟩⟩
        · rw [hOutFns, Array.getElem?_append_left (by simp only [Array.size_map]; exact hLt),
            Array.getElem?_map, atMid]; rfl
        · intro j l block
          have hMidBlk := (bes cf).stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨hPure, trivial⟩)
          simp only [List.getElem?_map, hMidBlk, Option.map_some, rewriteExternalInstruction,
            List.map_cons, List.map_nil, hIn, ite_true, hName]
    · have hNotIn : present.contains decl = false := Bool.eq_false_iff.mpr hIn
      left
      intro i fn at_
      obtain ⟨midFn, atMid, bes⟩ := hTrack i fn at_
      have hLt : i < mid.functions.size := (Array.getElem?_eq_some_iff.mp atMid).1
      refine ⟨{ midFn with body := midFn.body.map (rewriteExternalInstruction present) },
        ?_, fun cf => ⟨floatRewrite_cells _ midFn (bes cf).cells, ?_⟩⟩
      · rw [hOutFns, Array.getElem?_append_left (by simp only [Array.size_map]; exact hLt),
          Array.getElem?_map, atMid]; rfl
      · intro j l block
        have hMidBlk := (bes cf).stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨hPure, trivial⟩)
        simp only [List.getElem?_map, hMidBlk, Option.map_some, rewriteExternalInstruction,
          List.map_cons, List.map_nil, hNotIn, Bool.false_eq_true, ite_false]

theorem float_does_floatStrict {decl : Name} (hPure : PureFloatExt decl) :
    ExtDoes FloatMaker decl .floatStrict :=
  extDoes_of_installs (float_installs_floatStrict hPure)

theorem float_does_floatAvailable {decl : Name} (hPure : PureFloatExt decl) :
    ExtDoes FloatMaker decl .floatAvailable :=
  extDoes_of_installs (float_installs_floatAvailable hPure)

/-- **Complete 42-Step `ExternalSlots.Installs` Coverage:**
Every non-`cacheSets`, non-tail-call step in `ResidentLinker.Step` either
installs the rooted self-contained `PureFloatExt` helper (`.floatStrict` /
`.floatAvailable`) or preserves every `PureFloatExt` probe slot untouched. -/
theorem float_installs_all (s : ResidentLinker.Step) (hNotCache : s ≠ .cacheSets)
    (hPlain : isTailCallStep s = false) {decl : Name} (hPure : PureFloatExt decl) :
    Installs FloatInstallMaker decl s := by
  have ofPost : ∀ {step : ResidentLinker.Step},
      (∀ m, Post (fun out => ExtTrack PureFloatExt m.functions out.functions)
        (applyStep false step m)) → Installs FloatInstallMaker decl step :=
    fun h => installs_of_extTrack hPure h
  cases s with
  | floatStrict => exact float_installs_floatStrict hPure
  | floatAvailable => exact float_installs_floatAvailable hPure
  | cacheSets => exact absurd rfl hNotCache
  | directSelfTailCallsRequired | directSelfTailCallsAvailable =>
    simp [isTailCallStep] at hPlain
  | getTag => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_getTag m))
  | isShared => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_isShared m))
  | getObjTagNatAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_getObjTagNat m))
  | readProjections => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_readProjections m))
  | closureProjections => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_closureProjections m))
  | closureMatches => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_closureMatches m))
  | allocator => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_allocator m))
  | constructors => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_constructors m))
  | immediateNaturals => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_literals _ m))
  | partialApplications => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_partialApplications m))
  | setters => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_setters m))
  | increments => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_increments m))
  | releases => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_releases m))
  | tagSetters => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_tagSetters m))
  | scalarBoxesAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_scalarBoxes m))
  | numericStrict => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_numeric m))
  | numericAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_numericAvail m))
  | bigNumeric => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_bigNumeric m))
  | natArithmeticAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_natArith m))
  | fixedWidthAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_fixedWidth m))
  | usizeAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_usize m))
  | stringOperations => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_stringStrict m))
  | stringOperationsAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_stringAvail m))
  | hashAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_hash m))
  | nameAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_name m))
  | stringLiterals => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_literals _ m))
  | fallbacks => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_fallbacks m))
  | fallbacksAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_fallbacksAvail m))
  | arraysStrict => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_arraysStrict m))
  | arraysAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_arraysAvail m))
  | arraysTrustedStrict => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_arraysTrusted m))
  | arraysTrustedAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_arraysAvailTrusted m))
  | byteArraysAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_byteArraysAvail m))
  | byteArraysTrustedAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_byteArraysTrusted m))
  | natModStrict => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_natMod m))
  | natModAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_natModAvail m))
  | natShiftAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_natShift m))
  | platformAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_platform m))

/-- **Complete 42-Step `ExtKnown` Coverage** (plug-compatible with `LinkerFixedWidth.fixedWidth_known`). -/
theorem float_known (s : ResidentLinker.Step) (hNotCache : s ≠ .cacheSets) :
    ExtKnown FloatMaker PureFloatExt s :=
  fun hPlain _ hPure => extDoes_of_installs (float_installs_all s hNotCache hPlain hPure)

end ActiveSteps

end ExternalPlacement

end FirTalos.Binary.LinkerFloat
