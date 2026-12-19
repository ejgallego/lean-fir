import FirBlueprint.Targets.PapNumericPrefix

/-!
# Immediate assignments around the receiver's box

Constants and small nullary constructors can be interleaved with an
allocating operand. Check the actual instructions and preserve the two
live locals on each side of the box. A promoted tag can grow the heap.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open private papResume_localSet_step from FirBlueprint.Targets.PapResumeCall

private def immediate (sm : Fir.Wasm.Module) : Wasm.Instruction → Bool
  | .const _ | .constI64 _ | .f32Const _ | .f64Const _ => true
  | .call id =>
    match sm.imports[id]?.bind (·.operation?) with
    | some (.allocCtor info fields kind) =>
      fields.isEmpty && info.size == 0 && info.usize == 0 && info.ssize == 0 &&
      info.cidx ≤ maxImmediatePayload &&
      callIndex? sm (.runtime (.allocCtor info #[] kind)) == some id
    | _ => false
  | _ => false

/-- Check the complete prefix of assignments using the module's own
imports. Each destination must exist and leave both live slots alone. -/
def immediateWrites (sm : Fir.Wasm.Module) (bound i j : Nat) : Wasm.Program → Bool
  | [] => true
  | op :: .localSet k :: tail =>
    immediate sm op && k < bound && k != i && k != j && immediateWrites sm bound i j tail
  | _ => false

variable {sm : Fir.Wasm.Module} {m : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {st : Wasm.Store Host}
  {ls : Wasm.Locals} {rest : Wasm.Program} {frames : List StructuredWasmFrame}

private theorem smallTag {info : LCNF.CtorInfo} {kind : AbiKind}
    (clean : clearFailure st = st)
    (objs : info.size = 0) (us : info.usize = 0) (ss : info.ssize = 0)
    (tag : info.cidx ≤ maxImmediatePayload) :
    ∃ v, allocCtorStep info #[] kind st [] = .Return [v] st := by
  have fits : info.cidx < UInt32.size := tag.trans_lt (by decide)
  have small : (UInt64.ofNat info.cidx).toNat ≤ maxImmediatePayload := by
    rwa [UInt64.toNat_ofNat_of_lt' (tag.trans_lt (by decide))]
  have alloc : allocateConstructor st.host.runtime.heap info #[] =
      .ok (st.host.runtime.heap, Word32.encodeImmediate _ small) := by
    simp [allocateConstructor, objs, us, ss, uint32Field_eq_ok _ _ fits,
      Bind.bind, Except.bind, UInt32.toNat_ofNat_of_lt' fits, encodeTagged_immediate _ _ small]
  have unchanged : replaceHeap st st.host.runtime.heap = st := clean
  simp [allocCtorStep, clean, decodeConstructorWords, alloc, unchanged]

private theorem immediate_set {op : Wasm.Instruction} {k : Nat}
    (adapted : FirTalos.adapt sm = .ok m)
    (resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts)
    (clean : clearFailure st = st) (ok : immediate sm op = true) :
    ∃ v, ∀ next, ls.set? k v = some next →
      FinitePath (StructuredWasmStep m.wasmModule hosts.env) 2
        ⟨st, .running ls (op :: .localSet k :: rest), frames⟩
        ⟨st, .running {next with values := ls.values} rest, frames⟩ := by
  unfold immediate at ok
  split at ok
  case h_5 =>
    split at ok <;> try contradiction
    rename_i info fields kind _
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨_, objs⟩, us⟩, ss⟩, tag⟩, index⟩ := ok
    obtain ⟨v, ran⟩ := smallTag (kind := kind) clean objs us ss tag
    exact ⟨v, fun _ write => importSet (step := allocCtorStep info #[] kind)
      .nil adapted resolved index rfl rfl rfl ran write⟩
  case h_6 => contradiction
  all_goals rename_i n
  case' h_1 => refine ⟨.i32 n, ?_⟩
  case' h_2 => refine ⟨.i64 n, ?_⟩
  case' h_3 => refine ⟨.f32 n, ?_⟩
  case' h_4 => refine ⟨.f64 n, ?_⟩
  all_goals
    intro next write
    refine .cons ?_ (.single (papResume_localSet_step write))
    exact .atomic (fuel := 1) trivial (by simp only [Wasm.execOne.eq_def])

/-- Exact cost and unchanged store for a checked row of writes. Preserve
the shape and stack of the frame and the two protected reads, even when
a write shadows a previous assignment to an unprotected slot. -/
theorem immediateWrites_path {i j bound : Nat} {code : Wasm.Program}
    (adapted : FirTalos.adapt sm = .ok m)
    (resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts)
    (clean : clearFailure st = st)
    (size : ls.params.length + ls.locals.length = bound)
    (ok : immediateWrites sm bound i j code = true) :
    ∃ next : Wasm.Locals,
      next.params.length + next.locals.length = bound ∧
      next.get i = ls.get i ∧ next.get j = ls.get j ∧ next.values = ls.values ∧
      FinitePath (StructuredWasmStep m.wasmModule hosts.env) code.length
        ⟨st, .running ls (code ++ rest), frames⟩ ⟨st, .running next rest, frames⟩ := by
  induction code using immediateWrites.induct generalizing ls with
  | case1 => exact ⟨ls, size, rfl, rfl, rfl, .refl _⟩
  | case2 op k tail ih =>
    simp only [immediateWrites, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨value, lt⟩, left⟩, right⟩, more⟩ := ok
    obtain ⟨v, path⟩ := immediate_set (ls := ls) (k := k) (rest := tail ++ rest)
      (frames := frames) adapted resolved clean value
    obtain ⟨mid, write⟩ := locals_set?_exists (value := v) (size.symm ▸ lt)
    obtain ⟨pm, lm⟩ := locals_lengths_of_set? write
    obtain ⟨next, count, a, b, stack, ran⟩ := ih (ls := {mid with values := ls.values})
      ((congrArg₂ Nat.add pm lm).trans size) more
    have keep := localUpdate_of_set? write
    exact ⟨next, count, a.trans (keep.2 left.symm), b.trans (keep.2 right.symm), stack,
      by simpa only [List.cons_append, List.length_cons, Nat.add_assoc, Nat.reduceAdd, Nat.add_comm 2] using (path mid write).trans ran⟩
  | case3 => simp [immediateWrites, *] at ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
