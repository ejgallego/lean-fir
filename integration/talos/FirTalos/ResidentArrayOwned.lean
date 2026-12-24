import FirTalos.ResidentIncrement

set_option autoImplicit false

/-!
# The emitted array reads that return an owned element

`Array.uget` and `Array.getInternal` read as their borrowed variants do, and
then take a share of the element with `fir_inc_once`. The host answers with
the same word and the memory after `incrementReference`.
-/

namespace FirTalos.ResidentArrayOwned

open Lean (FVarId)
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.ResidentArrayReads FirTalos.ResidentIncrement
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.ResidentReferenceCount (incrementOnceName)

variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host} {st : Wasm.Store host}

/-! ## The share -/

/-- The call at the end of an owned read, in a module that has the helper. -/
theorem share_runs {sm : Fir.Wasm.Module} {ti : Wasm.Function} {inc : Nat} {tables : ClosureTables}
    {h : Heap .bits32} {s t : MemoryState} {am : AddrMap} {w z : Nat} {c x : ConcreteValue}
    {event : Option Observed} {v : Word32} {r : Option String} (rel : LiveMappedHeapRel tables h s am)
    (canonical : CanonicalHeaders h s am) (memory : ResidentMemoryRel s st.mem) (word : c = .word32 v)
    (val : ∃ y, SpecValueRel am c y ∧ y.matchesType .tobject = true) (answer : arrayAnswer s w (.item false c r) = .ok x t z event)
    (once_ : FirTalos.function sm once = .ok ti) (notImport : module.imports[inc]? = none)
    (found : module.funcs[inc - module.imports.length]? = some ti) :
    z = w ∧ event = r.map .report ∧ x = .word32 v ∧ ∀ tail, Wasm.TerminatesWith env module inc st
      (.i32 (UInt32.ofNat v.value) :: tail)
      (fun final values => values = tail ∧ ∃ mem, final = { st with mem := mem } ∧ ResidentMemoryRel t mem) := by
  subst word
  simp only [arrayAnswer] at answer
  split at answer
  case h_2 => cases answer
  next t' run =>
  simp only [TargetReply.ok.injEq] at answer
  obtain ⟨rfl, rfl, rfl, rfl⟩ := answer
  refine ⟨rfl, rfl, rfl, fun tail => incrementOnce_runs once_ notImport found memory (fun hdr read => ?_) run⟩
  have heap := (MemoryState.PrefixExtension.readLiveHeader_facts s v hdr read).1
  obtain ⟨y, val, object⟩ := val
  cases val with
  | heap l _ map _ =>
    obtain ⟨d, cell, live⟩ := rel.2 l v map
    exact (canonical.header l d v hdr cell live map read).2.1
  | tagged n p => simp at heap
  | erased => simp at heap
  | _ => cases object

/-! ## `Array.uget` -/

abbrev ugetOwned : Function := Fir.Wasm.Emit.ResidentArray.ugetFunction

theorem uget_shape : ugetOwned.body =
    requireArraySource ugetOwned.params[1]!.1 ++
      (ResidentArray.loadArraySizeSourceProgram ugetOwned.params[1]!.1 ugetOwned.locals[0]!.1 ++
      ([.localGet ugetOwned.params[2]!.1, .i64ExtendI32U .uint64, .i32WrapI64 .uint32,
        .localSet ugetOwned.locals[1]!.1, .localGet ugetOwned.locals[1]!.1, .localGet ugetOwned.locals[0]!.1,
        .i32LtU, .ifElse [] [.unreachable]] ++
      (ResidentArray.elementAddressSourceProgram ugetOwned.params[1]!.1 ugetOwned.locals[1]!.1
          ugetOwned.locals[3]!.1 ++
      [.localGet ugetOwned.locals[3]!.1, .i32Load .tobject 0, .localSet ugetOwned.locals[4]!.1,
        .localGet ugetOwned.locals[4]!.1, .call (.declaration incrementOnceName),
        .localGet ugetOwned.locals[4]!.1, .ret]))) := by
  rfl

def ugetProgram (inc : Nat) : Wasm.Program :=
  requireArrayProgram 1 ++ (ResidentArray.loadArraySizeProgram 1 4 ++
    (([.localGet 2] ++ (ResidentPrimitives.unsignedI32RoundTrip ++
      [.localSet 5, .localGet 5, .localGet 4, .ltU, .iff 0 0 [] [.unreachable]])) ++
      (ResidentArray.elementAddressProgram 1 5 7 ++
        [.localGet 7, .load32 0, .localSet 8, .localGet 8, .call inc, .localGet 8, .ret])))

theorem uget_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {inc : Nat}
    (adapted : FirTalos.function sm ugetOwned = .ok tf)
    (i : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc) :
    tf.body = ugetProgram inc ++ FirTalos.functionTerminal sm ugetOwned := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have p1 : FirTalos.findFVar? (ugetOwned.params.toList ++ ugetOwned.locals.toList) ugetOwned.params[1]!.1 = some 1 := by decide
  have p2 : FirTalos.findFVar? (ugetOwned.params.toList ++ ugetOwned.locals.toList) ugetOwned.params[2]!.1 = some 2 := by decide
  have l0 : FirTalos.findFVar? (ugetOwned.params.toList ++ ugetOwned.locals.toList) ugetOwned.locals[0]!.1 = some 4 := by decide
  have l1 : FirTalos.findFVar? (ugetOwned.params.toList ++ ugetOwned.locals.toList) ugetOwned.locals[1]!.1 = some 5 := by decide
  have l3 : FirTalos.findFVar? (ugetOwned.params.toList ++ ugetOwned.locals.toList) ugetOwned.locals[3]!.1 = some 7 := by decide
  have l4 : FirTalos.findFVar? (ugetOwned.params.toList ++ ugetOwned.locals.toList) ugetOwned.locals[4]!.1 = some 8 := by decide
  rw [uget_shape]
  refine instructions_append (array_adapted p1) (instructions_append ?_ (instructions_append ?_
    (instructions_append ?_ ?_)))
  · simp [ResidentArray.loadArraySizeSourceProgram, ResidentArray.loadArraySizeProgram,
      FirTalos.instructions, FirTalos.instruction, p1, l0, Bind.bind, Except.bind, pure, Except.pure]
  · simp [ResidentPrimitives.unsignedI32RoundTrip, FirTalos.instructions, FirTalos.instruction, p2, l0, l1,
      Bind.bind, Except.bind, pure, Except.pure]
  · simp [ResidentArray.elementAddressSourceProgram, ResidentArray.elementAddressProgram,
      ResidentPrimitives.scale4Source, ResidentPrimitives.scale4Program, FirTalos.instructions,
      FirTalos.instruction, p1, l1, l3, Bind.bind, Except.bind, pure, Except.pure]
  · simp [FirTalos.instructions, FirTalos.instruction, l3, l4, i, Bind.bind, Except.bind, pure, Except.pure]

/-- The address computed by the two doublings. -/
theorem address_eq (a i : UInt32) :
    i + i + (i + i) + (UInt32.ofNat headerBytes + a) = ResidentArray.elementAddressWord a i ∧
    (i.toNat + i.toNat + (i.toNat + i.toNat) + (headerBytes + a.toNat)) % 4294967296 =
      (ResidentArray.elementAddressWord a i).toNat := by
  have same : i + i + (i + i) + (UInt32.ofNat headerBytes + a) = ResidentArray.elementAddressWord a i := by
    unfold ResidentArray.elementAddressWord ResidentPrimitives.scale4Word
    simp only
    ac_rfl
  refine ⟨same, ?_⟩
  rw [← same]
  simp [UInt32.toNat_add, headerBytes]

theorem uget_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx inc : Nat} {hdr : Header} {a i e : UInt32}
    {erased proof : Wasm.Value} {tail : List Wasm.Value} {P : Wasm.Store host → Prop}
    (adapted : FirTalos.function sm ugetOwned = .ok tf)
    (installed : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc)
    (share : ∀ tail, Wasm.TerminatesWith env module inc st (.i32 e :: tail)
      (fun final values => values = tail ∧ P final))
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (at_ : HeaderAt st.mem a hdr) (ok : ArrayHeader a hdr) (inside : i < hdr.aux1)
    (read : st.mem.read32 (ResidentArray.elementAddressWord a i) = e)
    (bound : (ResidentArray.elementAddressWord a i).toNat + 4 ≤ st.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith env module idx st (proof :: .i32 i :: .i32 a :: erased :: tail)
      (fun final values => P final ∧ values = .i32 e :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [uget_adapted adapted installed]
  have params : tf.params.length = 4 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold ugetProgram
  rw [List.append_assoc]
  refine wp_requireArray (locals := ⟨[erased, .i32 a, .i32 i, proof],
    [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], []⟩) (vs := []) at_ ok rfl ?_
  rw [List.append_assoc]
  refine wp_field (i := 5) (locals := ⟨[erased, .i32 a, .i32 i, proof],
    [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], []⟩) (vs := []) at_ rfl rfl ?_
  have load : ¬ st.mem.pages * 65536 < (ResidentArray.elementAddressWord a i).toNat + 4 := by
    unfold wasmPageBytes at bound; omega
  simp [ResidentPrimitives.unsignedI32RoundTrip, Wasm.Locals.set?, inside]
  apply Wasm.wp_iff_cons rfl
  simp [ResidentArray.elementAddressProgram, ResidentPrimitives.scale4Program, Wasm.Locals.set?]
  rw [(address_eq a i).2, ite_eq_right load, (address_eq a i).1, read]
  apply Wasm.wp_call_tw (share [])
  rintro final _ ⟨rfl, post⟩
  simpa [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results] using post

/-- Whenever the host answers `Array.uget` on an index of type `USize`, the
emitted function runs, returns the same word, and leaves related memories. -/
theorem uget_implements {sm : Fir.Wasm.Module} {tf ti : Wasm.Function} {idx inc : Nat}
    {tables : ClosureTables} {m : Spec.Module} {q : Request .bits32} {h : Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {tail : List Wasm.Value}
    (name : q.name = `Array.uget)
    (index : q.params.toList[2]?.map paramType = some (.scalar .usize)) (wf : q.wellFormed m)
    (rel : LiveMappedHeapRel tables h s am) (canonical : CanonicalHeaders h s am)
    (memory : ResidentMemoryRel s st.mem) (vals : TraceRel (SpecValueRel am) args q.args)
    (answer : arrayHost m q.name args s w = .ok x t z event)
    (adapted : FirTalos.function sm ugetOwned = .ok tf) (once_ : FirTalos.function sm once = .ok ti)
    (installed : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc)
    (noInc : module.imports[inc]? = none) (notImport : module.imports[idx]? = none)
    (atInc : module.funcs[inc - module.imports.length]? = some ti)
    (found : module.funcs[idx - module.imports.length]? = some tf) :
    z = w ∧ event = none ∧ ∃ e a i p v,
      args.toList = [e, .word32 a, .word32 i, p] ∧ x = .word32 v ∧
      ∀ erased proof, Wasm.TerminatesWith env module idx st
        (proof :: .i32 (UInt32.ofNat i.value) :: .i32 (UInt32.ofNat a.value) :: erased :: tail)
        (fun final values => (∃ mem, final = { st with mem := mem } ∧ ResidentMemoryRel t mem) ∧
          values = .i32 (UInt32.ofNat v.value) :: tail) := by
  obtain ⟨c', ⟨slot⟩, val, answer⟩ :=
    itemSlot (loan := false) (by rw [name]; rfl) index wf rel canonical memory vals answer
  obtain ⟨e, a, c, p, v, k, hdr, args_eq, result, decoded, _, header, array, lt, small, read, bound⟩ := slot
  obtain ⟨world, silent, same, share⟩ :=
    share_runs (env := env) rel canonical memory result val answer once_ noInc atInc
  cases c with
  | word32 i =>
    simp only [decode, position, Option.bind_some, Option.some.injEq] at decoded
    have at_ : k = i.value := by
      rw [← decoded]; exact Nat.mod_eq_of_lt i.isLt
    subst at_
    refine ⟨world, silent, e, a, i, p, v, args_eq, same, fun erased proof => ?_⟩
    refine uget_runs adapted installed share notImport found header array ?_ read bound
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
    exact lt
  | _ => simp [decode] at decoded

/-! ## `Array.getInternal` -/

abbrev getOwned : Function := Fir.Wasm.Emit.ResidentArray.getFunction

theorem get_shape : getOwned.body =
    requireArraySource getOwned.params[1]!.1 ++
      (ResidentArray.loadArraySizeSourceProgram getOwned.params[1]!.1 getOwned.locals[0]!.1 ++
      ([.localGet getOwned.params[2]!.1, .call (.declaration Fir.Wasm.Emit.ResidentNumeric.validateNaturalName),
        .localGet getOwned.params[2]!.1, .call (.declaration Fir.Wasm.Emit.ResidentNumeric.naturalHighName),
        .i32Const .uint32 0, .i32Eq, .ifElse [] [.unreachable],
        .localGet getOwned.params[2]!.1, .call (.declaration Fir.Wasm.Emit.ResidentNumeric.naturalLowName),
        .localSet getOwned.locals[1]!.1,
        .localGet getOwned.locals[1]!.1, .localGet getOwned.locals[0]!.1, .i32LtU, .ifElse [] [.unreachable]] ++
      (ResidentArray.elementAddressSourceProgram getOwned.params[1]!.1 getOwned.locals[1]!.1 getOwned.locals[3]!.1 ++
      [.localGet getOwned.locals[3]!.1, .i32Load .tobject 0, .localSet getOwned.locals[4]!.1,
        .localGet getOwned.locals[4]!.1, .call (.declaration incrementOnceName),
        .localGet getOwned.locals[4]!.1, .ret]))) := by
  rfl

def getProgram (check high low inc : Nat) : Wasm.Program :=
  requireArrayProgram 1 ++ (ResidentArray.loadArraySizeProgram 1 4 ++
    ([.localGet 2, .call check, .localGet 2, .call high, .const 0, .eq, .iff 0 0 [] [.unreachable],
      .localGet 2, .call low, .localSet 5, .localGet 5, .localGet 4, .ltU, .iff 0 0 [] [.unreachable]] ++
      (ResidentArray.elementAddressProgram 1 5 7 ++
        [.localGet 7, .load32 0, .localSet 8, .localGet 8, .call inc, .localGet 8, .ret])))

theorem get_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {check high low inc : Nat}
    (adapted : FirTalos.function sm getOwned = .ok tf)
    (c : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentNumeric.validateNaturalName) = some check)
    (hi : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentNumeric.naturalHighName) = some high)
    (lo : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentNumeric.naturalLowName) = some low)
    (i : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc) :
    tf.body = getProgram check high low inc ++ FirTalos.functionTerminal sm getOwned := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have p1 : FirTalos.findFVar? (getOwned.params.toList ++ getOwned.locals.toList) getOwned.params[1]!.1 = some 1 := by decide
  have p2 : FirTalos.findFVar? (getOwned.params.toList ++ getOwned.locals.toList) getOwned.params[2]!.1 = some 2 := by decide
  have l0 : FirTalos.findFVar? (getOwned.params.toList ++ getOwned.locals.toList) getOwned.locals[0]!.1 = some 4 := by decide
  have l1 : FirTalos.findFVar? (getOwned.params.toList ++ getOwned.locals.toList) getOwned.locals[1]!.1 = some 5 := by decide
  have l3 : FirTalos.findFVar? (getOwned.params.toList ++ getOwned.locals.toList) getOwned.locals[3]!.1 = some 7 := by decide
  have l4 : FirTalos.findFVar? (getOwned.params.toList ++ getOwned.locals.toList) getOwned.locals[4]!.1 = some 8 := by decide
  rw [get_shape]
  refine instructions_append (array_adapted p1) (instructions_append ?_ (instructions_append ?_
    (instructions_append ?_ ?_)))
  · simp [ResidentArray.loadArraySizeSourceProgram, ResidentArray.loadArraySizeProgram,
      FirTalos.instructions, FirTalos.instruction, p1, l0, Bind.bind, Except.bind, pure, Except.pure]
  · simp [FirTalos.instructions, FirTalos.instruction, p2, l0, l1, c, hi, lo,
      Bind.bind, Except.bind, pure, Except.pure]
  · simp [ResidentArray.elementAddressSourceProgram, ResidentArray.elementAddressProgram,
      ResidentPrimitives.scale4Source, ResidentPrimitives.scale4Program, FirTalos.instructions,
      FirTalos.instruction, p1, l1, l3, Bind.bind, Except.bind, pure, Except.pure]
  · simp [FirTalos.instructions, FirTalos.instruction, l3, l4, i, Bind.bind, Except.bind, pure, Except.pure]

theorem get_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx check high low inc : Nat} {hdr : Header}
    {a word i e : UInt32} {erased proof : Wasm.Value} {tail : List Wasm.Value} {P : Wasm.Store host → Prop}
    (adapted : FirTalos.function sm getOwned = .ok tf)
    (c : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentNumeric.validateNaturalName) = some check)
    (hi : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentNumeric.naturalHighName) = some high)
    (lo : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentNumeric.naturalLowName) = some low)
    (installed : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc)
    (calls : NaturalCalls env module check high low st word i)
    (share : ∀ tail, Wasm.TerminatesWith env module inc st (.i32 e :: tail)
      (fun final values => values = tail ∧ P final))
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (at_ : HeaderAt st.mem a hdr) (ok : ArrayHeader a hdr) (inside : i < hdr.aux1)
    (read : st.mem.read32 (ResidentArray.elementAddressWord a i) = e)
    (bound : (ResidentArray.elementAddressWord a i).toNat + 4 ≤ st.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith env module idx st (proof :: .i32 word :: .i32 a :: erased :: tail)
      (fun final values => P final ∧ values = .i32 e :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [get_adapted adapted c hi lo installed]
  have params : tf.params.length = 4 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold getProgram
  rw [List.append_assoc]
  refine wp_requireArray (locals := ⟨[erased, .i32 a, .i32 word, proof],
    [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], []⟩) (vs := []) at_ ok rfl ?_
  rw [List.append_assoc]
  refine wp_field (i := 5) (locals := ⟨[erased, .i32 a, .i32 word, proof],
    [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], []⟩) (vs := []) at_ rfl rfl ?_
  have load : ¬ st.mem.pages * 65536 < (ResidentArray.elementAddressWord a i).toNat + 4 := by
    unfold wasmPageBytes at bound; omega
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  simp [Wasm.Locals.set?]
  apply Wasm.wp_call_tw (calls.check [])
  rintro _ _ ⟨rfl, rfl⟩
  simp
  apply Wasm.wp_call_tw (calls.high [])
  rintro _ _ ⟨rfl, rfl⟩
  simp
  apply Wasm.wp_iff_cons rfl
  simp
  apply Wasm.wp_call_tw (calls.low [])
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.set?, inside]
  apply Wasm.wp_iff_cons rfl
  simp [ResidentArray.elementAddressProgram, ResidentPrimitives.scale4Program, Wasm.Locals.set?]
  rw [(address_eq a i).2, ite_eq_right load, (address_eq a i).1, read]
  apply Wasm.wp_call_tw (share [])
  rintro final _ ⟨rfl, post⟩
  simpa [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results] using post

/-- Whenever the host answers `Array.getInternal`, the emitted function runs,
returns the same word, and leaves related memories. -/
theorem get_implements {sm : Fir.Wasm.Module} {tf tc th tl ti : Wasm.Function} {idx check high low inc : Nat}
    {tables : ClosureTables} {m : Spec.Module} {q : Request .bits32} {h : Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {tail : List Wasm.Value}
    (name : q.name = `Array.getInternal)
    (index : q.params.toList[2]?.map paramType = some .tobject) (wf : q.wellFormed m)
    (rel : LiveMappedHeapRel tables h s am) (canonical : CanonicalHeaders h s am) (large : LargeNaturals h)
    (memory : ResidentMemoryRel s st.mem) (vals : TraceRel (SpecValueRel am) args q.args)
    (answer : arrayHost m q.name args s w = .ok x t z event)
    (adapted : FirTalos.function sm getOwned = .ok tf)
    (c : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentNumeric.validateNaturalName) = some check)
    (hi : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentNumeric.naturalHighName) = some high)
    (lo : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentNumeric.naturalLowName) = some low)
    (installed : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc)
    (checkOk : FirTalos.function sm Fir.Wasm.Emit.ResidentNumeric.validateNaturalFunction = .ok tc)
    (highOk : FirTalos.function sm Fir.Wasm.Emit.ResidentNumeric.naturalHighFunction = .ok th)
    (lowOk : FirTalos.function sm Fir.Wasm.Emit.ResidentNumeric.naturalLowFunction = .ok tl)
    (once_ : FirTalos.function sm once = .ok ti)
    (noCheck : module.imports[check]? = none) (noHigh : module.imports[high]? = none)
    (noLow : module.imports[low]? = none) (noInc : module.imports[inc]? = none)
    (notImport : module.imports[idx]? = none)
    (atCheck : module.funcs[check - module.imports.length]? = some tc)
    (atHigh : module.funcs[high - module.imports.length]? = some th)
    (atLow : module.funcs[low - module.imports.length]? = some tl)
    (atInc : module.funcs[inc - module.imports.length]? = some ti)
    (found : module.funcs[idx - module.imports.length]? = some tf) :
    z = w ∧ event = none ∧ ∃ e a i p v,
      args.toList = [e, .word32 a, .word32 i, p] ∧ x = .word32 v ∧
      ∀ erased proof, Wasm.TerminatesWith env module idx st
        (proof :: .i32 (UInt32.ofNat i.value) :: .i32 (UInt32.ofNat a.value) :: erased :: tail)
        (fun final values => (∃ mem, final = { st with mem := mem } ∧ ResidentMemoryRel t mem) ∧
          values = .i32 (UInt32.ofNat v.value) :: tail) := by
  obtain ⟨c', ⟨slot⟩, val, answer⟩ :=
    itemSlot (loan := false) (by rw [name]; rfl) index wf rel canonical memory vals answer
  obtain ⟨e, a, ci, p, v, k, hdr, args_eq, result, decoded, ⟨y, w', val', ok⟩, header, array, lt, small, read,
    bound⟩ := slot
  obtain ⟨world, silent, same, share⟩ :=
    share_runs (env := env) rel canonical memory result val answer once_ noInc atInc
  obtain ⟨fits, rfl⟩ := index_immediate rel large val' ok decoded small
  refine ⟨world, silent, e, a, _, p, v, args_eq, same, fun erased proof => ?_⟩
  have calls := naturalCalls (env := env) (st := st) (Word32.encodeImmediate_and_one k fits)
    checkOk highOk lowOk noCheck noHigh noLow atCheck atHigh atLow
  rw [Word32.encodeImmediate_shr_one] at calls
  refine get_runs adapted c hi lo installed calls share notImport found header array ?_ read bound
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
  exact lt

end FirTalos.ResidentArrayOwned
