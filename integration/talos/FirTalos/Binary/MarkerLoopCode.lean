module

public import FirTalos.Binary.MarkerLoop
public import FirTalos.TailCallRefinementStatic
import all Fir.Wasm.Emit.ResidentCache
import all Fir.Wasm.Emit.TailCall

/-!
# The code of the marker after the linker

`TailCall.rewriteFunction` puts the body of the marker in a loop and replaces the call for the last capture of each closure
shape. The adapted function has the body that `loop_runs` is about, so the marker of a binary marks in both forms.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.MarkerLoop
open Lean (FVarId Name)
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.ResidentArrayReads
open Fir.Wasm.Concrete.SpecHeap
open FirTalos.ResidentMark
open Fir.Wasm.Emit (TailCall.rewriteFunction)
open FirTalos.TailCallRefinement (instructions_restartInstructions wasmParamSets wasmLocalInits wasmZeroValue LabelFreshIn
  instructions_eq_of_same_tables)

open private opaqueBody constructorLoop arrayLoop from Fir.Wasm.Emit.ResidentCache
open Fir.Wasm.Emit.ResidentCache (markPersistentName markPersistentFunction descriptorBody
  ownedBody liveBody alignedBody canonicalFreedBody descriptorOwnedFields markCaptureChild
  markSlots equalsConst trapWhenTrue requireTrue u32 objectParam addressLocal flagsLocal kindLocal
  countLocal captureCountLocal descriptorLocal allocationBytesLocal allocationEndLocal cursorLocal
  indexLocal)
open Fir.Wasm.Emit.TailCall (localsNeedingInitialization containsFVar)
open Fir.Wasm.Emit.TailCall (rewriteInstructions rewriteInstruction freshLoopLabel
  containsDirectSelfTailCall functionBodyFallsThrough)
open Fir.Wasm.Emit.TailCall (restartInstructions)

/-! ## The rewriting, one instruction at a time -/

section
variable {f : Function} {l : FVarId} {r : List Instruction}

/-- A call of a declaration. -/
def isCall : Instruction → Bool
  | .call (.declaration _) => true
  | _ => false

/-- An instruction with code inside. -/
def isNest : Instruction → Bool
  | .block .. | .loop .. | .ifElse .. => true
  | _ => false

theorem rw_nil : (rewriteInstructions f l r []).1 = [] := by rw [rewriteInstructions.eq_def]

theorem rw_cons {i : Instruction} (p : List Instruction) (plain : isCall i = false) :
    (rewriteInstructions f l r (i :: p)).1 = (rewriteInstruction f l r i).1 :: (rewriteInstructions f l r p).1 := by
  rw [rewriteInstructions.eq_def]
  split
  · next e => cases e; cases plain
  · next e => cases e; cases plain
  · next e => cases e; rfl
  · next e => cases e

theorem rw_call_get (n : Name) (x : FVarId) (p : List Instruction) :
    (rewriteInstructions f l r (.call (.declaration n) :: .localGet x :: p)).1 =
      .call (.declaration n) :: (rewriteInstructions f l r (.localGet x :: p)).1 := by
  rw [rewriteInstructions.eq_def]
  split
  · next e => cases e
  · next e => cases e
  · next e =>
    cases e
    show (rewriteInstruction f l r _).1 :: _ = _
    rw [rewriteInstruction.eq_def]
  · next e => cases e

theorem rw_self {n : Name} (self : n = f.name) : (rewriteInstructions f l r [.call (.declaration n), .ret]).1 = r := by
  rw [rewriteInstructions.eq_def]
  simp [self]

theorem rw1_plain {i : Instruction} (plain : isNest i = false) : (rewriteInstruction f l r i).1 = i := by
  rw [rewriteInstruction.eq_def]
  split
  · cases plain
  · cases plain
  · cases plain
  · rfl

theorem rw1_ifElse (a b : List Instruction) :
    (rewriteInstruction f l r (.ifElse a b)).1 = .ifElse (rewriteInstructions f l r a).1 (rewriteInstructions f l r b).1 := by
  rw [rewriteInstruction.eq_def]

theorem rw1_loop (x : FVarId) (b : List Instruction) :
    (rewriteInstruction f l r (.loop x b)).1 = .loop x (rewriteInstructions f l r b).1 := by
  rw [rewriteInstruction.eq_def]

/-- Code before which nothing changes. -/
theorem rw_append {pre : List Instruction} (q : List Instruction)
    (plain : ∀ i ∈ pre, isCall i = false ∧ (rewriteInstruction f l r i).1 = i) :
    (rewriteInstructions f l r (pre ++ q)).1 = pre ++ (rewriteInstructions f l r q).1 := by
  induction pre with
  | nil => rfl
  | cons i pre ih =>
    obtain ⟨one, two⟩ := plain i (by simp)
    rw [List.cons_append, rw_cons _ one, two, ih fun j mem => plain j (List.mem_cons_of_mem _ mem), List.cons_append]

/-- The function after the rewriting, when there is something to rewrite. -/
theorem rewritten_body (tail : containsDirectSelfTailCall f f.body = true) :
    ∃ extra, (TailCall.rewriteFunction f).1 = { f with body := [.loop (freshLoopLabel f)
      ((rewriteInstructions f (freshLoopLabel f) (restartInstructions f (freshLoopLabel f)) f.body).1 ++ extra)] } := by
  unfold TailCall.rewriteFunction
  simp only [tail, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨[.ret], rfl⟩
  · exact ⟨[], by rw [List.append_nil]⟩

theorem rewritten_same (still : containsDirectSelfTailCall f f.body = false) : (TailCall.rewriteFunction f).1 = f := by
  unfold TailCall.rewriteFunction
  simp [still]
end

/-! ## The captures -/

/-- The rewriting of `f` with its own label and restart. -/
abbrev rwr (f : Function) (p : List Instruction) : List Instruction :=
  (rewriteInstructions f (freshLoopLabel f) (restartInstructions f (freshLoopLabel f)) p).1

/-- The labels at depth `d` under the loop. -/
def ctx (f : Function) (d : Nat) : FirTalos.LabelContext := List.replicate d none ++ [some (freshLoopLabel f)]

/-- The code that marks the captures of a closure shape. -/
def fields (xs : List (AbiKind × Nat)) : List Instruction :=
  xs.flatMap fun (kind, index) => if kind.isObjectField then markCaptureChild index else []

theorem fields_nil : ∀ (ks : List AbiKind) (i : Nat), ks.any (·.isObjectField) = false → fields (ks.zipIdx i) = []
  | [], _, _ => rfl
  | k :: ks, i, absent => by
    rw [List.any_cons, Bool.or_eq_false_iff] at absent
    rw [List.zipIdx_cons, fields, List.flatMap_cons]
    simp only [absent.1, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact fields_nil ks (i + 1) absent.2

theorem fields_head : ∀ (ks : List AbiKind) (i : Nat), ks.any (·.isObjectField) = true →
    ∃ tail, fields (ks.zipIdx i) = .localGet addressLocal :: tail
  | [], _, present => by cases present
  | k :: ks, i, present => by
    rw [List.zipIdx_cons, fields, List.flatMap_cons]
    by_cases object : k.isObjectField = true
    · exact ⟨_, by simp only [object, ↓reduceIte, markCaptureChild, List.cons_append]; rfl⟩
    · rw [List.any_cons, Bool.or_eq_true] at present
      simp only [object, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact fields_head ks (i + 1) (present.resolve_left object)

section
variable {sm : Fir.Wasm.Module} {f g : Function} {self : Nat} {shapes : Array (Array AbiKind)} {inits : Wasm.Program}

theorem captures_loop (name : f.name = markPersistentName)
    (address : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) addressLocal = some 1)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self)
    (again : ∀ d, FirTalos.instructions sm g (ctx f d) (restartInstructions f (freshLoopLabel f)) = .ok (restart inits d))
    (d : Nat) (ks : List AbiKind) (i : Nat) :
    FirTalos.instructions sm g (ctx f d) (rwr f (fields (ks.zipIdx i) ++ [.ret])) = .ok (captureTail self inits d i ks) := by
  induction ks generalizing i with
  | nil =>
    show FirTalos.instructions sm g _ (rwr f [.ret]) = _
    rw [rwr, rw_cons _ rfl, rw1_plain rfl, rw_nil]
    simp [captureTail, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  | cons k ks ih =>
    rw [List.zipIdx_cons, fields, List.flatMap_cons, captureTail]
    by_cases object : k.isObjectField = true
    · simp only [object, ↓reduceIte, markCaptureChild, List.cons_append, List.nil_append]
      rw [rwr, rw_cons _ rfl, rw_cons _ rfl, rw1_plain rfl, rw1_plain rfl]
      have two : FirTalos.instructions sm g (ctx f d) [.localGet addressLocal,
          .i32Load .tobject (u32 (headerBytes + captureSlotBytes * i))] =
          .ok [.localGet 1, .load32 (UInt32.ofNat (headerBytes + captureSlotBytes * i))] := by
        simp [u32, FirTalos.instructions, FirTalos.instruction, address, Bind.bind, Except.bind, pure, Except.pure]
      by_cases more : ks.any (·.isObjectField) = true
      · obtain ⟨tail, eq⟩ := fields_head ks (i + 1) more
        have next := ih (i + 1)
        rw [rwr] at next
        rw [ite_eq_left more]
        change FirTalos.instructions sm g _ (_ :: _ :: (rewriteInstructions f _ _ (_ :: (fields (ks.zipIdx (i + 1)) ++ [.ret]))).1) = _
        rw [eq, List.cons_append, rw_call_get, ← List.cons_append, ← eq]
        refine instructions_append (xs := [_, _]) two (instructions_append (xs := [_]) (a := [.call self]) ?_ next)
        simp [FirTalos.instructions, FirTalos.instruction, call, Bind.bind, Except.bind, pure, Except.pure]
      · have absent := fields_nil ks (i + 1) (by simpa using more)
        rw [ite_eq_right more]
        change FirTalos.instructions sm g _ (_ :: _ :: (rewriteInstructions f _ _ (_ :: (fields (ks.zipIdx (i + 1)) ++ [.ret]))).1) = _
        rw [absent, List.nil_append, rw_self name.symm]
        exact instructions_append (xs := [_, _]) two (again d)
    · simp only [object, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih (i + 1)
end

/-! ## The restart -/

/-- The restart sets locals to zero when each of them is a word, whatever its kind. -/
theorem resets_of_words (f : Function) (params : f.params.size = 1) (ten : f.locals.size = 10)
    (kinds : ∀ (j : Nat) (fvar : FVarId) (kind : AbiKind), f.locals[j]? = some (fvar, kind) → wasmZeroValue kind = [.const 0]) :
    Resets (wasmLocalInits f) := by
  unfold wasmLocalInits
  rw [params]
  have all : ∀ js : List Nat, (∀ j ∈ js, j < 10) → Resets (js.flatMap fun j =>
      match f.locals[j]? with
      | some (fvarId, kind) =>
        if containsFVar (localsNeedingInitialization f) fvarId then wasmZeroValue kind ++ [.localSet (1 + j)] else []
      | none => []) := by
    intro js small
    induction js with
    | nil => exact .nil
    | cons j js ih =>
      rw [List.flatMap_cons]
      have rest := ih fun k mem => small k (List.mem_cons_of_mem _ mem)
      split
      · next fvar kind look =>
        split
        · rw [kinds j fvar kind look]
          exact .cons j (small j (List.mem_cons_self ..)) rest
        · exact rest
      · exact rest
  exact all _ fun j mem => by rw [← ten]; exact List.mem_range.mp mem

/-- The function has the variables of the marker at their places. Their kinds do not matter. -/
abbrev Vars (g : Function) : Prop :=
  ∀ x, FirTalos.findFVar? (g.params.toList ++ g.locals.toList) x = FirTalos.findFVar? names x

theorem Vars.of_eq {g : Function} (vars : g.params.toList ++ g.locals.toList = names) : Vars g := fun _ => by rw [vars]

theorem findFVar_congr {α β : Type} : ∀ (xs : List (FVarId × α)) (ys : List (FVarId × β)), xs.map (·.1) = ys.map (·.1) →
    ∀ x, FirTalos.findFVar? xs x = FirTalos.findFVar? ys x
  | [], [], _, _ => rfl
  | [], _ :: _, eq, _ => by cases eq
  | _ :: _, [], eq, _ => by cases eq
  | (a, _) :: xs, (b, _) :: ys, eq, x => by
    simp only [List.map_cons, List.cons.injEq] at eq
    obtain ⟨rfl, rest⟩ := eq
    simp only [FirTalos.findFVar?, findFVar_congr xs ys rest x]

/-- The reading of the code that the marker's locals have a part in, for any kinds. -/
theorem update_vars {sm : Fir.Wasm.Module} {g : Function} (vars : Vars g) (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm g labels (requireTrue ([.localGet flagsLocal] ++ equalsConst .uint32 liveFlag) ++
      [.localGet addressLocal, .i32Load .uint32 (u32 headerKindOffset), .localSet kindLocal,
        .localGet addressLocal, .i32Load .uint32 (u32 headerAux1Offset), .localSet countLocal,
        .localGet addressLocal, .i32Load .uint32 (u32 headerAux2Offset), .localSet captureCountLocal,
        .localGet addressLocal, .i32Load .uint32 (u32 headerAux3Offset), .localSet descriptorLocal,
        .localGet addressLocal, .i32Const .uint32 (liveFlag + persistentFlag),
        .i32Store .uint32 (u32 headerFlagsOffset),
        .localGet addressLocal, .i32Const .uint32 0, .i32Store .uint32 (u32 headerRefCountOffset)]) =
      .ok updateProgram := by
  simp only [requireTrue, equalsConst, List.cons_append, List.nil_append, FirTalos.instructions,
    FirTalos.instruction, vars, flags_at, address_at, kind_at, count_at, captures_at, shape_at, Bind.bind,
    Except.bind, pure, Except.pure]
  rfl

theorem names_nodup : (names.map (·.1.name)).Nodup := by
  simp [names, objectParam, addressLocal, flagsLocal, kindLocal, countLocal, captureCountLocal,
    descriptorLocal, allocationBytesLocal, allocationEndLocal, cursorLocal, indexLocal]

section
variable {sm : Fir.Wasm.Module} {f g : Function} {self : Nat} {shapes : Array (Array AbiKind)}

/-- The restart, read in the labels at depth `d`. -/
theorem restart_adapted (nodup : ((f.params ++ f.locals).toList.map (·.1.name)).Nodup) (params : f.params.size = 1)
    (sameParams : g.params = f.params) (sameLocals : g.locals = f.locals) (d : Nat) :
    FirTalos.instructions sm g (ctx f d) (restartInstructions f (freshLoopLabel f)) = .ok (restart (wasmLocalInits f) d) := by
  have fresh : LabelFreshIn (freshLoopLabel f) (List.replicate d none) := fun c mem => by
    cases (List.eq_of_mem_replicate mem)
  have main := instructions_restartInstructions sm f (List.replicate d none) (freshLoopLabel f) nodup fresh
  rw [instructions_eq_of_same_tables (m₂ := sm) (f₂ := f) (fun _ => rfl) sameParams sameLocals, ctx, main, params]
  simp [restart, wasmParamSets, List.range_succ]

/-! ## The code around the captures -/

theorem shapes_loop (name : f.name = markPersistentName) (vars : Vars g)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self) {inits : Wasm.Program}
    (again : ∀ d, FirTalos.instructions sm g (ctx f d) (restartInstructions f (freshLoopLabel f)) = .ok (restart inits d))
    (n i : Nat) (left : shapes.size - i = n) {body : List Instruction}
    (emitted : descriptorBody shapes i = .ok body) (d : Nat) :
    FirTalos.instructions sm g (ctx f d) (rwr f body) = .ok (shapeLoop self inits d i (shapes.toList.drop i)) := by
  induction n generalizing i body d with
  | zero =>
    rw [descriptorBody] at emitted
    split at emitted
    · omega
    · cases emitted
      rw [List.drop_eq_nil_of_le (by simp; omega), rwr, rw_cons _ rfl, rw1_plain rfl, rw_nil]
      simp [shapeLoop, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  | succ n ih =>
    rw [descriptorBody] at emitted
    split at emitted
    · next lt =>
      simp only [Bind.bind, Except.bind] at emitted
      split at emitted
      · cases emitted
      · cases more : descriptorBody shapes (i + 1) with
        | error e => simp [more] at emitted
        | ok body' =>
          simp only [more, pure, Except.pure, Except.ok.injEq] at emitted
          subst emitted
          have tail := ih (i + 1) (by omega) more (d + 1)
          have fieldsOk := captures_loop (sm := sm) (g := g) (self := self) name ((vars _).trans address_at) call again (d + 2)
            shapes[i].toList 0
          rw [List.drop_eq_getElem_cons (by simpa using lt), shapeLoop]
          have code : rwr f ([.localGet descriptorLocal] ++ equalsConst .uint32 (u32 i) ++
              [.ifElse ([.localGet captureCountLocal] ++ equalsConst .uint32 (u32 shapes[i].size) ++
                [.ifElse (descriptorOwnedFields shapes[i] ++ [.ret]) [.unreachable]]) body']) =
              [.localGet descriptorLocal, .i32Const .uint32 (u32 i), .i32Eq,
                .ifElse [.localGet captureCountLocal, .i32Const .uint32 (u32 shapes[i].size), .i32Eq,
                  .ifElse (rwr f (fields (shapes[i].toList.zipIdx 0) ++ [.ret])) [.unreachable]] (rwr f body')] := by
            simp only [rwr, equalsConst, List.cons_append, List.nil_append]
            repeat (first | rw [rw_cons _ rfl] | rw [rw1_plain rfl] | rw [rw1_ifElse] | rw [rw_nil])
            rfl
          rw [code]
          simp only [ctx] at tail fieldsOk ⊢
          simp only [u32, FirTalos.instructions, FirTalos.instruction, vars, captures_at, shape_at, Bind.bind, Except.bind,
            pure, Except.pure, ← List.cons_append, ← List.replicate_succ, tail, fieldsOk, Array.getElem_toList]
    · omega
end

section
variable {sm : Fir.Wasm.Module} {f g : Function} {self : Nat} {shapes : Array (Array AbiKind)} {inits : Wasm.Program}

/-- The loops over slots have no call at their end. -/
theorem slotBody_same {l : FVarId} {r : List Instruction} (loop : FVarId) : (rewriteInstructions f l r [
      .localGet cursorLocal, .i32Load .tobject 0, .call (.declaration markPersistentName), .localGet cursorLocal,
      .i32Const .uint32 (u32 objectSlotBytes), .i32Add, .localSet cursorLocal, .localGet indexLocal, .i32Const .uint32 1,
      .i32Add, .localSet indexLocal, .br loop]).1 = [
      .localGet cursorLocal, .i32Load .tobject 0, .call (.declaration markPersistentName), .localGet cursorLocal,
      .i32Const .uint32 (u32 objectSlotBytes), .i32Add, .localSet cursorLocal, .localGet indexLocal, .i32Const .uint32 1,
      .i32Add, .localSet indexLocal, .br loop] := by
  rw [rw_cons _ rfl, rw_cons _ rfl, rw_call_get]
  repeat (first | rw [rw_cons _ rfl] | rw [rw_nil])
  repeat rw [rw1_plain rfl]

theorem slotLoop_same {l : FVarId} {r : List Instruction} (loop : FVarId) (body : List Instruction)
    (same : (rewriteInstructions f l r body).1 = body) :
    (rewriteInstruction f l r (.loop loop [.localGet indexLocal, .localGet countLocal, .i32LtU, .ifElse body []])).1 =
      .loop loop [.localGet indexLocal, .localGet countLocal, .i32LtU, .ifElse body []] := by
  rw [rw1_loop, rw_cons _ rfl, rw_cons _ rfl, rw_cons _ rfl, rw_cons _ rfl, rw_nil, rw1_ifElse, same, rw_nil]
  repeat rw [rw1_plain rfl]

theorem slots_same' {l : FVarId} {r : List Instruction} (x : Instruction) (plain : isCall x = false)
    (same : (rewriteInstruction f l r x).1 = x) :
    (rewriteInstructions f l r [.localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add, .localSet cursorLocal,
      .i32Const .uint32 0, .localSet indexLocal, x, .ret]).1 =
    [.localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add, .localSet cursorLocal,
      .i32Const .uint32 0, .localSet indexLocal, x, .ret] := by
  rw [rw_cons _ rfl, rw_cons _ rfl, rw_cons _ rfl, rw_cons _ rfl, rw_cons _ rfl, rw_cons _ rfl, rw_cons _ plain, rw_cons _ rfl, rw_nil,
    same]
  repeat rw [rw1_plain rfl]

theorem slots_same (loop : FVarId) : rwr f (markSlots loop) = markSlots loop :=
  slots_same' _ rfl (slotLoop_same loop _ (slotBody_same loop))
end

/-! ## Code that the rewriting leaves alone -/

section
variable {sm : Fir.Wasm.Module} {f g : Function} {labels : FirTalos.LabelContext}

/-- An instruction before which and in which nothing changes. -/
def Plain (f : Function) (i : Instruction) : Prop :=
  isCall i = false ∧ (rewriteInstruction f (freshLoopLabel f) (restartInstructions f (freshLoopLabel f)) i).1 = i

theorem plain_of {i : Instruction} (call : isCall i = false) (nest : isNest i = false) : Plain f i := ⟨call, rw1_plain nest⟩

theorem plain_trap : Plain f (.ifElse [.unreachable] []) :=
  ⟨rfl, by rw [rw1_ifElse, rw_cons _ rfl, rw_nil, rw1_plain rfl]⟩

theorem plain_require : Plain f (.ifElse [] [.unreachable]) :=
  ⟨rfl, by rw [rw1_ifElse, rw_cons _ rfl, rw_nil, rw1_plain rfl]⟩

theorem rwr_append {pre : List Instruction} (q : List Instruction) (plain : ∀ i ∈ pre, Plain f i) :
    rwr f (pre ++ q) = pre ++ rwr f q := rw_append q plain

theorem rwr_branch {pre : List Instruction} (yes no : List Instruction) (plain : ∀ i ∈ pre, Plain f i) :
    rwr f (pre ++ [.ifElse yes no]) = pre ++ [.ifElse (rwr f yes) (rwr f no)] := by
  rw [rwr_append _ plain]
  unfold rwr
  rw [rw_cons _ rfl, rw_nil, rw1_ifElse]

theorem rwr_ret : rwr f [.ret] = [.ret] := by
  unfold rwr
  rw [rw_cons _ rfl, rw_nil, rw1_plain rfl]

theorem ret_adapted : FirTalos.instructions sm g labels (rwr f [.ret]) = .ok [.ret] := by
  rw [rwr_ret]
  simp only [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]

/-- Adapt code that ends in a branch. -/
theorem adapt_branch {pre yes no : List Instruction} {a y n : Wasm.Program} (plain : ∀ i ∈ pre, Plain f i)
    (first : FirTalos.instructions sm g labels pre = .ok a)
    (left : FirTalos.instructions sm g (none :: labels) (rwr f yes) = .ok y)
    (right : FirTalos.instructions sm g (none :: labels) (rwr f no) = .ok n) :
    FirTalos.instructions sm g labels (rwr f (pre ++ [.ifElse yes no])) = .ok (a ++ [.iff 0 0 y n]) := by
  rw [rwr_branch _ _ plain]
  exact instructions_append first (branch_adapted left right)

theorem adapt_append {pre q : List Instruction} {a b : Wasm.Program} (plain : ∀ i ∈ pre, Plain f i)
    (first : FirTalos.instructions sm g labels pre = .ok a) (rest : FirTalos.instructions sm g labels (rwr f q) = .ok b) :
    FirTalos.instructions sm g labels (rwr f (pre ++ q)) = .ok (a ++ b) := by
  rw [rwr_append _ plain]
  exact instructions_append first rest

theorem inv_branch {pre yes no : List Instruction} {r : Wasm.Program} (plain : ∀ i ∈ pre, Plain f i)
    (ok : FirTalos.instructions sm g labels (rwr f (pre ++ [.ifElse yes no])) = .ok r) :
    ∃ a y n, FirTalos.instructions sm g labels pre = .ok a ∧ FirTalos.instructions sm g (none :: labels) (rwr f yes) = .ok y ∧
      FirTalos.instructions sm g (none :: labels) (rwr f no) = .ok n ∧ r = a ++ [.iff 0 0 y n] := by
  rw [rwr_branch _ _ plain] at ok
  obtain ⟨a, _, first, branch, rfl⟩ := append_inv ok
  obtain ⟨y, n, left, right, rfl⟩ := branch_inv branch
  exact ⟨a, y, n, first, left, right, rfl⟩

theorem inv_append {pre q : List Instruction} {r : Wasm.Program} (plain : ∀ i ∈ pre, Plain f i)
    (ok : FirTalos.instructions sm g labels (rwr f (pre ++ q)) = .ok r) :
    ∃ a b, FirTalos.instructions sm g labels pre = .ok a ∧ FirTalos.instructions sm g labels (rwr f q) = .ok b ∧ r = a ++ b := by
  rw [rwr_append _ plain] at ok
  exact append_inv ok

theorem plain_nil : ∀ i ∈ ([] : List Instruction), Plain f i := fun _ mem => nomatch mem

theorem plain_cons {i : Instruction} {rest : List Instruction} (head : Plain f i) (tail : ∀ j ∈ rest, Plain f j) :
    ∀ j ∈ i :: rest, Plain f j := List.forall_mem_cons.mpr ⟨head, tail⟩

/-- Every instruction of a list that is written out is plain. -/
macro "plain_list" : tactic => `(tactic|
  repeat' (first | exact plain_nil | exact plain_of rfl rfl | exact plain_trap | exact plain_require | refine plain_cons ?_ ?_))

theorem emitted_name {shapes : Array (Array AbiKind)} (emitted : markPersistentFunction shapes = .ok f) : f.name = markPersistentName := by
  unfold markPersistentFunction at emitted
  simp only [Bind.bind, Except.bind] at emitted
  split at emitted
  · cases emitted
  split at emitted
  · cases emitted
  cases emitted
  rfl

theorem loop_inv {labels : FirTalos.LabelContext} {x : FVarId} {p : List Instruction} {r : Wasm.Program}
    (ok : FirTalos.instructions sm g labels [.loop x p] = .ok r) :
    ∃ a, FirTalos.instructions sm g (some x :: labels) p = .ok a ∧ r = [.loop 0 0 a] := by
  simp only [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure] at ok
  cases ha : FirTalos.instructions sm g (some x :: labels) p with
  | error e => simp [ha] at ok
  | ok a =>
    simp only [ha, Except.ok.injEq] at ok
    exact ⟨a, rfl, ok.symm⟩
end

end FirTalos.MarkerLoop
