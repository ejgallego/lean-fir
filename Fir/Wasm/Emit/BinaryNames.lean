import Fir.Wasm.Symbol
import Fir.Wasm.Lower

/-!
# Separate source names from resident helpers

The closed binary pipeline owns the `memory` export and the `fir_` helper
namespace. Rename definitions before installing helpers. Keep all references
to a definition in sync, including the cache key, closure target and dispatch
table. The ordering of functions, import slots and closure descriptors stays
fixed. Local variable and label names are scoped to a function.
-/

namespace Fir.Wasm.Emit.BinaryNames

open Lean Fir.Wasm.Symbol

private def operation (rename : Name → Name) : RuntimeOp → RuntimeOp
  | .cacheSet n k => .cacheSet (rename n) k
  | .partialApply n arity fixed fields result => .partialApply (rename n) arity fixed fields result
  | .closureMatches n arity fixed => .closureMatches (rename n) arity fixed
  | .closureProj n arity fixed i k => .closureProj (rename n) arity fixed i k
  | op => op

private def instructions (rename : Name → Name) : List Instruction → List Instruction
  | [] => []
  | .call (.declaration n) :: rest =>
      .call (.declaration (rename n)) :: instructions rename rest
  | .call (.runtime op) :: rest =>
      .call (.runtime (operation rename op)) :: instructions rename rest
  | .block label body :: rest =>
      .block label (instructions rename body) :: instructions rename rest
  | .loop label body :: rest =>
      .loop label (instructions rename body) :: instructions rename rest
  | .ifElse t e :: rest =>
      .ifElse (instructions rename t) (instructions rename e) :: instructions rename rest
  | i :: rest => i :: instructions rename rest
termination_by code => sizeOf code
decreasing_by all_goals simp_wf <;> omega

private def rewrite (m : Module) (rename : Name → Name) : Module :=
  { m with
    functions := m.functions.map fun f =>
      { f with name := rename f.name, body := instructions rename f.body }
    exports := m.exports.map rename
    initializers := m.initializers.map rename
    closureDispatch := m.closureDispatch.map rename
    runtimeOperations := m.runtimeOperations.map (operation rename)
    imports := m.imports.map fun i =>
      match i.key with
      | .runtime op => { i with key := .runtime (operation rename op) }
      | .external _ => i }

private def register (out : Std.HashMap Name Name) (f : Function) :=
  if binaryPlain f.name then out else out.insert f.name (binaryName f.name)

private def table (m : Module) : Std.HashMap Name Name :=
  m.functions.foldl register {}

/-- Only source definitions get new names. In particular, external names
still identify the primitive whose semantics the linker must implement. -/
def prepare (m : Module) : Module :=
  let replacements := table m
  if replacements.isEmpty then m
  else rewrite m fun n => (replacements[n]?).getD n

private theorem register_spec (fs : List Function) (n : Name)
    (out : Std.HashMap Name Name) :
    (fs.foldl register out)[n]? =
      if n ∈ fs.map Function.name ∧ binaryPlain n = false
      then some (binaryName n) else out[n]? := by
  induction fs generalizing out with
  | nil => simp
  | cons f fs ih =>
    rw [List.foldl_cons, ih]
    by_cases eq : f.name = n
    · cases h : binaryPlain n <;> simp [register, eq, h]
    · cases h : binaryPlain f.name <;>
        simp [register, h, Std.HashMap.getElem?_insert, eq, Ne.symm eq]

private theorem table_def (m : Module) {n : Name}
    (mem : n ∈ m.functions.toList.map Function.name) :
    ((table m)[n]?).getD n = binaryName n := by
  unfold table
  rw [← Array.foldl_toList, register_spec]
  cases h : binaryPlain n <;> simp [h, mem, binaryName]

/-- Definition references use the binary name. Other references retain
their semantic keys for the resident linker. -/
def reference (m : Module) (n : Name) : Name :=
  if n ∈ m.functions.toList.map Function.name then binaryName n else n

private theorem table_reference (m : Module) (n : Name) :
    ((table m)[n]?).getD n = reference m n := by
  unfold reference
  split
  · exact table_def m ‹_›
  · rename_i absent
    unfold table
    rw [← Array.foldl_toList, register_spec]
    simp [absent]

/-- The dispatch table keeps the original order, including any external
closure targets. A descriptor index still selects the same logical target. -/
theorem prepare_closureDispatch (m : Module) :
    (prepare m).closureDispatch.toList = m.closureDispatch.toList.map (reference m) := by
  unfold prepare
  dsimp only
  split
  · rename_i empty
    symm
    refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
    intro n _
    have h := table_reference m n
    rw [Std.HashMap.getElem?_of_isEmpty empty] at h
    exact h.symm
  · simp only [rewrite, Array.toList_map]
    exact List.map_congr_left fun n _ => table_reference m n

/-- The exact names installed on definitions by the prelinking pass. -/
theorem prepare_definitions (m : Module) :
    (prepare m).functions.toList.map Function.name =
      (m.functions.toList.map Function.name).map binaryName := by
  unfold prepare
  dsimp only
  split
  · rename_i empty
    symm
    refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
    intro n mem
    have h := table_def m mem
    rw [Std.HashMap.getElem?_of_isEmpty empty] at h
    exact h.symm
  · simp only [rewrite, Array.toList_map, List.map_map]
    apply List.map_congr_left
    intro f mem
    exact table_def m (List.mem_map.mpr ⟨f, mem, rfl⟩)

/-- Export lookup uses the same names as the compiler's requested entries.
This is the export condition of a validated symbolic module. -/
theorem prepare_exports (m : Module)
    (defined : ∀ n ∈ m.exports.toList, n ∈ m.functions.toList.map Function.name) :
    (prepare m).exports.toList = m.exports.toList.map binaryName := by
  unfold prepare
  dsimp only
  split
  · rename_i empty
    symm
    refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
    intro n mem
    have h := table_def m (defined n mem)
    rw [Std.HashMap.getElem?_of_isEmpty empty] at h
    exact h.symm
  · simp only [rewrite, Array.toList_map]
    apply List.map_congr_left
    intro n mem
    exact table_def m (defined n mem)

/-- The wire table seen by Wasm validation cannot lose a distinct export
or collide with a reserved name. This also holds when the fast path skips
rewriting the module. -/
theorem prepare_wire_names (m : Module)
    (defined : ∀ n ∈ m.exports.toList, n ∈ m.functions.toList.map Function.name)
    (unique : m.exports.toList.Nodup) :
    let wire := (prepare m).exports.toList.map Name.toString
    wire.Nodup ∧ ∀ s ∈ wire, s ≠ "memory" ∧ s.startsWith "fir_" = false := by
  dsimp only
  rw [prepare_exports m defined, List.map_map]
  constructor
  · rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp (fun ne h => ne (binaryName_inj h)) unique
  · intro s mem
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp mem
    exact binaryName_separate n

end Fir.Wasm.Emit.BinaryNames
