import FirTalos.Binary.CacheFloor
import FirTalos.Binary.BinaryNamesPass
import FirTalos.Binary.BinaryModel

/-!
# The cache slots of a compiled binary

The linker keeps the constants of the source in their order and drops those that nothing reaches. So the constants of the
binary are its slots (`binarySlots`) with the prepared names, and the place that the linker gives to the two globals of a
constant of the source is the slot of that constant in the binary, or no global of the binary when the constant is dropped.
-/

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (Code HeapStart reserveRange_reserved)
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open FirTalos.Binary.BinaryModel (binarySlots binarySlots_range)
open FirTalos.Concrete (cacheDeclarations)
open private BinaryNames.table_reference BinaryNames.rewrite BinaryNames.table from Fir.Wasm.Emit.BinaryNames

/-! ## The constants of a compiled binary -/

/-- Preparing the names renames the constants in place. -/
theorem prepare_initializers (m : Fir.Wasm.Module) :
    (BinaryNames.prepare m).initializers.toList = m.initializers.toList.map (BinaryNames.reference m) := by
  unfold BinaryNames.prepare
  dsimp only
  split
  · rename_i fast
    have empty := (Bool.and_eq_true _ _ |>.mp fast).1
    symm
    refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
    intro n _
    have h := BinaryNames.table_reference m n
    rw [Std.HashMap.getElem?_of_isEmpty empty] at h
    exact h.symm
  · simp only [BinaryNames.rewrite, Array.toList_map]
    exact List.map_congr_left fun n _ => BinaryNames.table_reference m n

theorem valid_initializers {m : Fir.Wasm.Module} (valid : validateModule m = .ok ()) : m.initializers.toList.Nodup := by
  have summary := Fir.Wasm.lazyCacheInitializersValid_of_validateModule valid
  simp only [Fir.Wasm.Module.lazyCacheInitializersValid, Bool.and_eq_true] at summary
  exact (FirTalos.Renaming.allUnique_iff _).mp summary.1

/-- Every constant of a valid module has a cache declaration. -/
theorem valid_declarations {m : Fir.Wasm.Module} (valid : validateModule m = .ok ()) :
    (cacheDeclarations m).map Prod.fst = m.initializers.toList := by
  have summary := Fir.Wasm.lazyCacheInitializersValid_of_validateModule valid
  simp only [Fir.Wasm.Module.lazyCacheInitializersValid, Bool.and_eq_true] at summary
  have each : ∀ name ∈ m.initializers.toList, ∃ kind, (do
      let signature ← m.callSignature? (.declaration name)
      let kind ← signature.results[0]?
      return (name, kind) : Option (Name × AbiKind)) = some (name, kind) := by
    intro name mem
    have ok := (Array.all_eq_true'.mp summary.2) name (by simpa using mem)
    cases found : m.callSignature? (.declaration name) with
    | none => simp [found] at ok
    | some signature =>
      simp only [found, Bool.and_eq_true, beq_iff_eq] at ok
      exact ⟨signature.results[0]'(by omega), by simp [Array.getElem?_eq_getElem (show 0 < signature.results.size by omega)]⟩
  unfold cacheDeclarations
  generalize m.initializers.toList = xs at each
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨kind, eq⟩ := each x (by simp)
    rw [List.filterMap_cons, eq, List.map_cons, ih fun name mem => each name (by simp [mem])]

/-- What the linker's end leaves of the constants: the module `x` behind the steps has those of the source, pruning gives `l`,
and the output has the constants and as many globals as `l`. -/
theorem FloorLinked.constants {source out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor} {c : Code} {ρ : Nat → Nat}
    (linked : FloorLinked source out d c ρ) : ∃ x l, x.initializers = source.initializers ∧ FirTalos.Linker.Places x l ρ ∧
      validateModule l = .ok () ∧ validateModule out = .ok () ∧ out.initializers = l.initializers ∧
      out.globals.size = l.globals.size := by
  obtain ⟨_, x, at_, l, last, validL, _, places⟩ := linked
  obtain ⟨k, reserved⟩ := reserveRange_reserved last
  exact ⟨x, l, at_.1, places, validL, reserved.valid.2,
    (congrArg Fir.Wasm.Module.initializers reserved.rest).trans (bounds_rest d l).1,
    reserved.globals.trans (congrArg Array.size (bounds_rest d l).2)⟩

/-- The source of a compiled binary is valid, and so is the module with the prepared names. -/
theorem compiled_valid {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) :
    validateModule art.source = .ok () ∧ validateModule (BinaryNames.prepare art.source) = .ok () := by
  have lowered := Fir.Compiler.Contract.compileBinaryArtifact_source success
  obtain ⟨m, low, valid, _⟩ := FirTalos.Renaming.compiled_separate success
  cases low.symm.trans lowered
  exact ⟨Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success lowered, valid⟩

/-- The slots are the constants of the source whose renamed constant the binary has, in the order of the source. -/
theorem binarySlots_eq {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) : binarySlots art =
      art.source.initializers.toList.filter fun name => art.linked.initializers.contains (BinaryNames.reference art.source name) := by
  unfold binarySlots
  rw [valid_declarations (compiled_valid success).1]

/-- The linker keeps the constants of the source in their order and drops some. -/
theorem linked_constants {art : BinaryArtifact}
    {d : ResidentPanicReport.Descriptor} {c : Code} {ρ : Nat → Nat}
    (linked : FloorLinked (BinaryNames.prepare art.source) art.linked d c ρ) : ∃ live : Name → Bool,
      art.linked.initializers.toList = (art.source.initializers.toList.map (BinaryNames.reference art.source)).filter live := by
  obtain ⟨x, l, same, places, _, _, inits, _⟩ := linked.constants
  obtain ⟨live, kept⟩ := places.kept
  exact ⟨live, by rw [inits, kept, same, Array.toList_filter, prepare_initializers]⟩

/-- **The constants of every compiled binary are its slots with the prepared names, in order.** -/
theorem binarySlots_kept {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) :
    art.linked.initializers.toList = (binarySlots art).map (BinaryNames.reference art.source) := by
  obtain ⟨c, ρ, d, _, _, linked⟩ := compiled_floor success
  obtain ⟨live, eq⟩ := linked_constants linked
  rw [binarySlots_eq success, eq, List.filter_map]
  refine congrArg _ (List.filter_congr fun name mem => ?_)
  rw [Bool.eq_iff_iff, Function.comp_apply, Array.contains_iff_mem, ← Array.mem_toList_iff, eq, List.mem_filter]
  exact ⟨fun alive => ⟨List.mem_map_of_mem mem, alive⟩, fun h => h.2⟩

/-- **The slots of every compiled binary are globals of the decoded module.** -/
theorem compiled_slots_range {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rows decoded) :
    2 * (binarySlots art).length ≤ decoded.globals.length :=
  binarySlots_range d (binarySlots_kept success)

/-- **Where the slots of the source are in a compiled binary**, for the code and the places of `compiled_floor`. Constant
number `i` of the source has the globals `2 * i` and `2 * i + 1` there. It is a slot of the binary exactly when the place of
either global is a global of the binary, which is what `live` of the linking table says. Then it is slot `j` of
`binarySlots`, and its two globals are at `2 * j` and `2 * j + 1`. -/
theorem compiled_slot_places {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {d : ResidentPanicReport.Descriptor} {c : Code} {ρ : Nat → Nat}
    (success : compileBinaryArtifact program entries = .ok art)
    (linked : FloorLinked (BinaryNames.prepare art.source) art.linked d c ρ)
    {i : Nat} {name : Name} (at_ : art.source.initializers[i]? = some name) :
    (name ∈ binarySlots art ↔ ρ (2 * i) < art.linked.cacheGlobalKinds.size + art.linked.globals.size) ∧
    (name ∈ binarySlots art ↔ ρ (2 * i + 1) < art.linked.cacheGlobalKinds.size + art.linked.globals.size) ∧
    (name ∈ binarySlots art → ∃ j, (binarySlots art)[j]? = some name ∧ ρ (2 * i) = 2 * j ∧ ρ (2 * i + 1) = 2 * j + 1) := by
  obtain ⟨validS, validP⟩ := compiled_valid success
  obtain ⟨x, l, same, places, validL, valid, inits, globals⟩ := linked.constants
  have slots := binarySlots_kept success
  have small : i < art.source.initializers.size := (Array.getElem?_eq_some_iff.mp at_).1
  have mem : name ∈ art.source.initializers.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_)
  -- the renamed constant, in the module behind the steps
  have renamed : x.initializers[i]? = some (BinaryNames.reference art.source name) := by
    rw [same, ← Array.getElem?_toList, prepare_initializers, List.getElem?_map, Array.getElem?_toList, at_]; rfl
  have count : x.cacheGlobalCount = 2 * art.source.initializers.size := by
    unfold Fir.Wasm.Module.cacheGlobalCount
    rw [same, ← Array.length_toList, prepare_initializers, List.length_map, Array.length_toList]
  have kinds : art.linked.cacheGlobalKinds.size = 2 * l.initializers.size := by
    rw [Fir.Wasm.Module.cacheGlobalKinds_size_of_validateModule valid]
    unfold Fir.Wasm.Module.cacheGlobalCount; rw [inits]
  have kindsL : l.cacheGlobalKinds.size = 2 * l.initializers.size :=
    Fir.Wasm.Module.cacheGlobalKinds_size_of_validateModule validL
  -- renaming is one to one on the constants of the source
  have one : ∀ a ∈ art.source.initializers.toList, ∀ b ∈ art.source.initializers.toList,
      BinaryNames.reference art.source a = BinaryNames.reference art.source b → a = b := fun a ha b hb eq =>
    FirTalos.Renaming.inj_of_nodup (by rw [← prepare_initializers]; exact valid_initializers validP) ha hb eq
  have slot_mem : ∀ n, n ∈ binarySlots art ↔ n ∈ art.source.initializers.toList ∧
      BinaryNames.reference art.source n ∈ l.initializers := by
    intro n
    rw [binarySlots_eq success, List.mem_filter, Array.contains_iff_mem, inits]
  -- one lane
  have lane : ∀ b, b < 2 → (name ∈ binarySlots art ↔ ρ (2 * i + b) < art.linked.cacheGlobalKinds.size + art.linked.globals.size) ∧
      ∀ k, l.initializers[k]? = some (BinaryNames.reference art.source name) → ρ (2 * i + b) = 2 * k + b := by
    intro b lt
    have half : (2 * i + b) / 2 = i := by omega
    have there : x.initializers[(2 * i + b) / 2]? = some (BinaryNames.reference art.source name) := by rw [half]; exact renamed
    refine ⟨⟨fun slot => ?_, fun alive => ?_⟩, fun k at_k => ?_⟩
    · obtain ⟨k, at_k, eq⟩ := places.found (2 * i + b) _ (by omega) there ((slot_mem name).mp slot).2
      have := (Array.getElem?_eq_some_iff.mp at_k).1
      omega
    · obtain ⟨k, n, at_x, at_l, _⟩ := places.slot (2 * i + b) (by omega) (by omega)
      rw [there] at at_x
      cases at_x
      exact (slot_mem name).mpr ⟨mem, Array.mem_of_getElem? at_l⟩
    · obtain ⟨k', at_k', eq⟩ := places.found (2 * i + b) _ (by omega) there (Array.mem_of_getElem? at_k)
      have same_k : k' = k := by
        have nodup := valid_initializers validL
        have a := (Array.getElem?_eq_some_iff.mp at_k')
        have b' := (Array.getElem?_eq_some_iff.mp at_k)
        exact (List.Nodup.getElem_inj_iff nodup (hi := by simpa using a.1) (hj := by simpa using b'.1)).mp
          (by simpa using a.2.trans b'.2.symm)
      omega
  refine ⟨by simpa using (lane 0 (by omega)).1, (lane 1 (by omega)).1, fun slot => ?_⟩
  obtain ⟨k, at_k⟩ := Array.getElem?_of_mem ((slot_mem name).mp slot).2
  have at_list : (binarySlots art)[k]?.map (BinaryNames.reference art.source) = some (BinaryNames.reference art.source name) := by
    rw [← List.getElem?_map, ← slots, Array.getElem?_toList, inits]; exact at_k
  obtain ⟨n, at_n, eq⟩ := Option.map_eq_some_iff.mp at_list
  have n_mem := ((slot_mem n).mp (List.mem_of_getElem? at_n)).1
  rw [one n n_mem name mem eq] at at_n
  exact ⟨k, at_n, by simpa using (lane 0 (by omega)).2 k at_k, (lane 1 (by omega)).2 k at_k⟩

/-- `compiled_slot_places` in the words of the linking table. -/
theorem compiled_slot_live {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {d : ResidentPanicReport.Descriptor} {c : Code} {ρ : Nat → Nat}
    (success : compileBinaryArtifact program entries = .ok art)
    (linked : FloorLinked (BinaryNames.prepare art.source) art.linked d c ρ) (s : Fir.Wasm.Module)
    {i : Nat} {name : Name} (at_ : art.source.initializers[i]? = some name) :
    (name ∈ binarySlots art ↔ (FirTalos.Linker.table s art.linked c ρ).live (2 * i)) ∧
    (name ∈ binarySlots art ↔ (FirTalos.Linker.table s art.linked c ρ).live (2 * i + 1)) ∧
    (name ∈ binarySlots art → ∃ j, (binarySlots art)[j]? = some name ∧
      (FirTalos.Linker.table s art.linked c ρ).global (2 * i) = 2 * j ∧
      (FirTalos.Linker.table s art.linked c ρ).global (2 * i + 1) = 2 * j + 1) :=
  compiled_slot_places success linked at_

end FirTalos.Binary.HelperStays
