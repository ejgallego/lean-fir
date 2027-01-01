module

public import FirTalos.Binary.LinkerSameMemory
public import FirTalos.ResidentUnbox
import all Fir.Wasm.Emit.ResidentScalarBox

/-!
# `unbox` as an operation of the linking theorem (+ emitted trap witnesses)

Proves `Linking.Operation` for all 7 emitted resident unboxing helpers
(`ResidentUnbox.emittedFunction kind`) over every store relation `R` with
`memory`, `clear`, `ReadFault`, and the per-call representation validity
predicate `UnboxValid` (plus `0 < b.mem.pages` for `.uint16`'s scratch retyping),
with ZERO global `Header.ExactWords` assumption.

Also proves the **emitted resident trap witnesses** paired with the concrete
host success witnesses in `FirTalos.ResidentUnbox`:
- `unboxUInt8_traps_outOfRange`: `ResidentScalarBox.unboxUInt8Function` traps on `513`
  while `unboxStep .uint8` returns `[.i32 0]`.
- `unboxUInt16_traps_outOfRange`: `ResidentScalarBox.unboxUInt16Function` traps on `131073`
  while `unboxStep .uint16` returns `[.i32 0]`.
- `unboxUInt32_traps_heapKind_mismatch`: `ResidentScalarBox.unboxUInt32Function` traps
  on any live `.uint64` heap box at `a` (`heapBase ≤ a.value`) while `unboxStep .uint32`
  returns `[.i64 v]`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
  FirTalos.ExecSteps FirTalos.ResidentUnbox

/-- `ResidentUnbox.emittedFunction kind` implements `.unbox kind.abiKind` as a
`Linking.Operation` across all 7 `BoxedScalarKind`s over every store relation
`R` with `memory`, `clear`, `ReadFault`, and per-call `UnboxValid` (ZERO global
`Header.ExactWords` assumption). -/
theorem operation_unbox {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i : Nat} {kind : BoxedScalarKind} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (clear : ∀ {a b}, R a b → R (clearFailure a) b)
    (fault : ReadFault R ends (unboxFn kind))
    (valid : ∀ {a b bits scalar}, R a b →
      readBoxedScalar a.host.runtime.heap kind (Word32.ofUInt32 bits) = .ok scalar →
      UnboxValid kind (Word32.ofUInt32 bits) scalar ∧ (kind = .uint16 → 0 < b.mem.pages))
    (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm (emittedFunction kind) = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (unboxFn kind)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change unboxStep kind a args = .Return vs a' at ran
  unfold unboxStep at ran
  dsimp only at ran
  split at ran
  · next bits =>
      split at ran
      · next scalar hRead =>
          cases ran
          obtain ⟨hValid, hPages⟩ := valid rel hRead
          have hBitsEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
            simp [Word32.ofUInt32]
          have hRuns := unbox_runs (env := ({} : HostEnv Unit)) (module := n) (st := b)
            (idx := i) (tail := tail) adapted
            (by rw [closed]; rfl) (by rw [closed]; exact found)
            (memory rel) hPages hRead hValid
          rw [hBitsEq] at hRuns
          obtain ⟨N, hRuns⟩ := hRuns
          refine ⟨N, fun fuel hle => ?_⟩
          obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
          subst st
          refine ⟨out, b, hRun, ?_, clear rel⟩
          simp [hOut, resultsLen]
      · simp [trap] at ran
  all_goals simp [trap] at ran

/-! ## Emitted resident trap witnesses paired with host success witnesses -/

private theorem traps_of_wp_body_at
    {host : Type} {env : Wasm.HostEnv host} {module : Wasm.Module}
    {idx : Nat} {tf : Wasm.Function} {st : Wasm.Store host} {args : List Wasm.Value}
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (bodyWP :
      Wasm.wp module tf.body (fun c => c = .Trap st "unreachable")
        st (tf.toLocals (args.take tf.numParams).reverse) env) :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel module idx st args env = .Trap st "unreachable" := by
  unfold Wasm.wp at bodyWP
  obtain ⟨N, hWp⟩ := bodyWP
  refine ⟨N, fun fuel hle => ?_⟩
  have hBody := hWp fuel hle
  rw [Wasm.run_eq notImport]
  simp only [found]
  cases hExec : Wasm.exec fuel module st
      (tf.toLocals (args.take tf.numParams).reverse) tf.body env with
  | Trap st' msg =>
      rw [hExec] at hBody
      cases hBody
      rfl
  | _ =>
      rw [hExec] at hBody
      cases hBody

private theorem wp_trap_if_zero {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {locals : Wasm.Locals} {rest : Wasm.Program} {vs : List Wasm.Value} :
    Wasm.wp module (.iff 0 0 [] [.unreachable] :: rest) (fun c => c = .Trap st "unreachable")
      st { locals with values := .i32 0 :: vs } env := by
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_unreachable_cons]

private theorem wp_pass_if_one {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {st : Wasm.Store host} {locals : Wasm.Locals}
    {rest : Wasm.Program} {vs : List Wasm.Value}
    (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module (.iff 0 0 [] [.unreachable] :: rest) Q
      st { locals with values := .i32 1 :: vs } env := by
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  exact Wasm.wp_nil.mpr next

/-- **Emitted Mismatch Witness 1a (`uint8` out-of-range immediate `513`):**
The emitted `ResidentScalarBox.unboxUInt8Function` traps with `"unreachable"` on `513`,
whereas the concrete host `unboxStep .uint8` returns `.Return [.i32 0] (clearFailure a)`. -/
theorem unboxUInt8_traps_outOfRange {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {tf : Wasm.Function} {idx : Nat} {a : Store Host} {b : Store Unit} {tail : List Value}
    (adapted : FirTalos.function sm Fir.Wasm.Emit.ResidentScalarBox.unboxUInt8Function = .ok tf)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf) :
    unboxStep .uint8 a [.i32 513] = .Return [.i32 0] (clearFailure a) ∧
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n idx b (.i32 513 :: tail) {} = .Trap b "unreachable" := by
  constructor
  · simp [unboxStep, mismatch_witness_uint8_outOfRange, BoxedScalar.lane, physicalOfLane,
      Word32.ofUInt8]
  · obtain ⟨paramsEq, localsEq, _⟩ := FirTalos.Correctness.function_preserves_signature adapted
    apply traps_of_wp_body_at notImport found
    rw [unboxUInt8_adapted adapted]
    have params : tf.params.length = 1 := by rw [paramsEq]; rfl
    have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
    simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
      unboxUInt8Program, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_and_cons, show (1 : UInt32) &&& 513 = 1 from rfl,
      Wasm.wp_eq_cons]
    refine wp_pass_if_one (locals := ⟨[.i32 513], [.i32 0], []⟩) (vs := []) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
      show (513 : UInt32) >>> ((1 : UInt32) % 32) = 256 from rfl,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, Nat.lt_irrefl, ite_false, Nat.sub_self,
      List.set_cons_zero,
      show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
      Wasm.wp_and_cons, show (0xffffff00 : UInt32) &&& 256 = 256 from rfl,
      Wasm.wp_eq_cons, show ((256 : UInt32) = 0) = False from by decide]
    exact wp_trap_if_zero (locals := ⟨[.i32 513], [.i32 256], []⟩) (vs := [])

/-- **Emitted Mismatch Witness 1b (`uint16` out-of-range immediate `131073`):**
The emitted `ResidentScalarBox.unboxUInt16Function` traps with `"unreachable"` on `131073`,
whereas the concrete host `unboxStep .uint16` returns `.Return [.i32 0] (clearFailure a)`. -/
theorem unboxUInt16_traps_outOfRange {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {tf : Wasm.Function} {idx : Nat} {a : Store Host} {b : Store Unit} {tail : List Value}
    (adapted : FirTalos.function sm Fir.Wasm.Emit.ResidentScalarBox.unboxUInt16Function = .ok tf)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf) :
    unboxStep .uint16 a [.i32 131073] = .Return [.i32 0] (clearFailure a) ∧
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n idx b (.i32 131073 :: tail) {} = .Trap b "unreachable" := by
  constructor
  · simp [unboxStep, mismatch_witness_uint16_outOfRange, BoxedScalar.lane, physicalOfLane,
      Word32.ofUInt16]
  · obtain ⟨paramsEq, localsEq, _⟩ := FirTalos.Correctness.function_preserves_signature adapted
    apply traps_of_wp_body_at notImport found
    rw [unboxUInt16_adapted adapted]
    have params : tf.params.length = 1 := by rw [paramsEq]; rfl
    have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
      rw [localsEq]; rfl
    simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
      unboxUInt16Program, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_and_cons, show (1 : UInt32) &&& 131073 = 1 from rfl,
      Wasm.wp_eq_cons]
    refine wp_pass_if_one (locals := ⟨[.i32 131073], [.i32 0, .i32 0, .i32 0], []⟩) (vs := []) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
      show (131073 : UInt32) >>> ((1 : UInt32) % 32) = 65536 from rfl]
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      ite_false, Nat.sub_self, List.set_cons_zero,
      show (1 < 0 + 1 + (0 + 1 + 1 + 1)) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
      show ¬ (1 < 0 + 1) from by decide, ite_true,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_and_cons, show (0xffff0000 : UInt32) &&& 65536 = 65536 from rfl,
      Wasm.wp_eq_cons, show ((65536 : UInt32) = 0) = False from by decide]
    exact wp_trap_if_zero (locals := ⟨[.i32 131073], [.i32 65536, .i32 0, .i32 0], []⟩) (vs := [])

/-- **Emitted Mismatch Witness 2 (stored-kind mismatch ignored by host `unboxStep .uint32`):**
On any live `.uint64` heap box at `a` (`heapBase ≤ a.value`) related by `ResidentMemoryRel`,
the concrete host `unboxStep .uint32` returns `.Return [.i64 v] (clearFailure stH)`
(an `.i64` lane on a `.uint32` unbox call!), whereas the emitted
`ResidentScalarBox.unboxUInt32Function` traps with `"unreachable"` at the `header.aux0` check. -/
theorem unboxUInt32_traps_heapKind_mismatch {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {tf : Wasm.Function} {idx : Nat} {stH : Store Host} {b : Store Unit}
    {a : Word32} {v : UInt64} {tail : List Value}
    (adapted : FirTalos.function sm Fir.Wasm.Emit.ResidentScalarBox.unboxUInt32Function = .ok tf)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf)
    (memory : ResidentMemoryRel stH.host.runtime.heap b.mem)
    (base : heapBase ≤ a.value)
    (read64 : readBoxedScalar stH.host.runtime.heap .uint64 a = .ok (.uint64 v)) :
    unboxStep .uint32 stH [.i32 (UInt32.ofNat a.value)] = .Return [.i64 v] (clearFailure stH) ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b (.i32 (UInt32.ofNat a.value) :: tail) {} = .Trap b "unreachable" := by
  constructor
  · have h32 := mismatch_witness_heapKind_ignored read64
    have hW : Word32.ofUInt32 (UInt32.ofNat a.value) = a := by
      cases a with
      | mk val hlt =>
          simp [Word32.ofUInt32, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using hlt)]
    simp [unboxStep, clearFailure, hW, h32, BoxedScalar.lane, physicalOfLane]
  · -- Extract live header facts from `read64`
    have hCls : a.classify = .heap := by
      unfold readBoxedScalar at read64
      cases hC : a.classify <;>
        simp [hC, BoxedScalarKind.allowsTaggedRepresentation, Bind.bind, Except.bind] at read64
      rfl
    have hHdrEx : ∃ hdr, stH.host.runtime.heap.readLiveHeader a = .ok hdr ∧
        hdr.kind = .boxed ∧
        hdr.allocationBytes = UInt32.ofNat (headerBytes + boxedPayloadBytes) ∧
        hdr.aux0 = BoxedScalarKind.uint64.code := by
      unfold readBoxedScalar at read64
      simp only [hCls, liftMemory, Bind.bind, Except.bind] at read64
      cases hH : stH.host.runtime.heap.readLiveHeader a with
      | error e => simp [hH] at read64
      | ok hdr =>
          simp only [hH] at read64
          cases hK : (hdr.kind == .boxed) with
          | false => simp [hK, BoxedScalarKind.allowsTaggedRepresentation] at read64
          | true =>
              simp only [hK, ↓reduceIte] at read64
              have hObjKind : hdr.kind = .boxed := by
                cases hk : hdr.kind <;> first | rfl | (rw [hk] at hK; exact absurd hK (by decide))
              unfold readHeapBoxedScalar at read64
              cases hCode : BoxedScalarKind.ofCode? hdr.aux0 with
              | none => simp [hCode] at read64
              | some sk =>
                  simp only [hCode, Bind.bind, Except.bind, pure, Except.pure] at read64
                  split at read64
                  · split at read64
                    · split at read64
                      · rename_i hAlloc
                        cases hP : stH.host.runtime.heap.memory.readUInt64 (a.value + headerBytes) with
                        | error e => simp [hP, liftMemory] at read64
                        | ok pay =>
                            simp only [hP, liftMemory] at read64
                            split at read64
                            · simp only [Except.ok.injEq] at read64
                              have hSk : sk = .uint64 := by
                                clear hCode
                                cases sk <;> simp [BoxedScalar.ofPayload] at read64 ⊢
                              rw [hSk] at hCode
                              have hAux0 : hdr.aux0 = BoxedScalarKind.uint64.code := by
                                unfold BoxedScalarKind.ofCode? at hCode
                                split at hCode
                                · cases hCode
                                · split at hCode
                                  · cases hCode
                                  · split at hCode
                                    · cases hCode
                                    · split at hCode
                                      · exact beq_iff_eq.mp ‹_›
                                      · split at hCode
                                        · cases hCode
                                        · split at hCode
                                          · cases hCode
                                          · split at hCode <;> cases hCode
                              have hAllocU : hdr.allocationBytes =
                                  UInt32.ofNat (headerBytes + boxedPayloadBytes) := by
                                apply UInt32.toNat_inj.mp; rw [hAlloc]; rfl
                              exact ⟨hdr, rfl, hObjKind, hAllocU, hAux0⟩
                            · simp at read64
                      · simp at read64
                    · simp at read64
                  · simp at read64
    obtain ⟨hdr, hHdr, hKind, hAlloc, hAux0⟩ := hHdrEx
    have hw := liveHeaderWords_of_readLiveHeader memory hHdr
    have hToNat : (UInt32.ofNat a.value).toNat = a.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
    have hNotLt : ¬ UInt32.ofNat a.value < UInt32.ofNat heapBase := by
      rw [UInt32.lt_iff_toNat_lt, hToNat, UInt32.toNat_ofNat_of_lt' (by decide)]
      exact Nat.not_lt.mpr base
    have hAligned : UInt32.ofNat a.value &&& UInt32.ofNat (target.heapAlignment - 1) = 0 := by
      have hMod : a.value % 8 = 0 := by
        unfold Word32.classify at hCls
        split at hCls; · cases hCls
        split at hCls; · cases hCls
        split at hCls; · assumption
        cases hCls
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, hToNat]
      exact (Nat.and_two_pow_sub_one_eq_mod a.value 3).trans hMod
    obtain ⟨paramsEq, localsEq, _⟩ := FirTalos.Correctness.function_preserves_signature adapted
    apply traps_of_wp_body_at notImport found
    rw [unboxUInt32_adapted adapted]
    have params : tf.params.length = 1 := by rw [paramsEq]; rfl
    have locals_ : tf.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
    have hLoc0 : (⟨[.i32 (UInt32.ofNat a.value)], [], []⟩ : Wasm.Locals).get 0 =
        some (.i32 (UInt32.ofNat a.value)) := rfl
    have hBoundWord (i : Nat) (hi : i < 8) :
        ¬ ((UInt32.ofNat a.value).toNat + (UInt32.ofNat (4 * i)).toNat + 4 > b.mem.pages * 65536) := by
      have hB := hw.bound
      have hSmall : (UInt32.ofNat (4 * i)).toNat = 4 * i :=
        UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
      rw [hSmall]; unfold headerBytes wasmPageBytes at hB; omega
    simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
      unboxUInt32Program, List.cons_append, Wasm.wp_localGet_cons, hLoc0,
      Wasm.wp_const_cons, Wasm.wp_ltU_cons, hNotLt, ite_false, Wasm.wp_eq_cons, ite_true]
    refine wp_pass_if_one (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := []) ?_
    simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_const_cons, Wasm.wp_and_cons]
    rw [UInt32.and_comm, hAligned]
    simp only [Wasm.wp_eq_cons, ite_true]
    refine wp_pass_if_one (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := []) ?_
    simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hBoundWord 0 (by decide),
      ite_false, hw.kind, hKind, Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
    refine wp_pass_if_one (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := []) ?_
    simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hBoundWord 1 (by decide),
      ite_false, Wasm.wp_const_cons, Wasm.wp_and_cons]
    rw [UInt32.and_comm, hw.liveFlag]
    simp only [Wasm.wp_eq_cons, ite_true]
    refine wp_pass_if_one (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := []) ?_
    simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hBoundWord 3 (by decide),
      ite_false, hw.alloc, hAlloc, Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
    refine wp_pass_if_one (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := []) ?_
    simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hBoundWord 4 (by decide),
      ite_false, hw.aux0, hAux0, Wasm.wp_const_cons, Wasm.wp_eq_cons,
      show (BoxedScalarKind.uint64.code = BoxedScalarKind.uint32.code) = False from by decide]
    exact wp_trap_if_zero (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := [])

end FirTalos.Linking
