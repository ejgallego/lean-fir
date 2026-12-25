import FirTalos.ResidentArrayOwned
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

/-!
# The emitted `a[i]!`

`Array.get!InternalBorrowed` and `Array.get!Internal`, with and without the
checks of the arguments, silent and reporting. The index is an immediate word
or a heap natural; a heap natural is larger than every array. Out of bounds
the function returns its default, after the report call if there is one.

A report writes to the panic range, which the source does not see. The report
function enters through `Reports`: whatever holds of the store after its call
holds of the store when the read returns.
-/

namespace FirTalos.ResidentArrayBang

open Lean (FVarId Name)
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.ResidentArrayReads FirTalos.ResidentIncrement
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.ResidentReferenceCount (incrementOnceName)
open Fir.Wasm.Emit.ResidentPanicReport (boundsMessage)

open private getBangFunction InputValidation.checked InputValidation.trusted from Fir.Wasm.Emit.ResidentArray

variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host} {st : Wasm.Store host}
  {Q : Wasm.Assertion host} {rest : Wasm.Program} {vs : List Wasm.Value} {locals : Wasm.Locals}

/-- The emitted function. -/
def bang (checked owned : Bool) (declaration : Name) (report? : Option Name) : Function :=
  getBangFunction (if checked then InputValidation.checked else InputValidation.trusted) declaration owned report?

theorem bang_borrowed :
    Fir.Wasm.Emit.ResidentArray.getBangBorrowedFunction = bang true false `Array.get!InternalBorrowed none := rfl

theorem bang_owned :
    Fir.Wasm.Emit.ResidentArray.getBangOwnedFunction = bang true true `Array.get!Internal none := rfl

/-- The reads among the functions installed with a report call. -/
theorem bang_reporting (report? : Option Name) :
    (Fir.Wasm.Emit.ResidentArray.boundsFunctions report?)[0]? =
        some (bang true false `Array.get!InternalBorrowed report?) ∧
      (Fir.Wasm.Emit.ResidentArray.boundsFunctions report?)[1]? =
        some (bang true true `Array.get!Internal report?) ∧
      (Fir.Wasm.Emit.ResidentArray.boundsFunctions report?)[3]? =
        some (bang false false `Array.get!InternalBorrowed report?) ∧
      (Fir.Wasm.Emit.ResidentArray.boundsFunctions report?)[4]? =
        some (bang false true `Array.get!Internal report?) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## The two calls -/

/-- What an owned read does with its result: `inc` takes a share of `e`. A
borrowed read does nothing. -/
def Shares (env : Wasm.HostEnv host) (module : Wasm.Module) (owned : Bool) (inc : Nat) (st : Wasm.Store host)
    (e : UInt32) (P : Wasm.Store host → Prop) : Prop :=
  match owned with
  | true => ∀ tail, Wasm.TerminatesWith env module inc st (.i32 e :: tail)
      (fun final values => values = tail ∧ P final)
  | false => P st

/-- The report call takes a store with `P` to one with `R`. A silent read has
no call. -/
def Reports (env : Wasm.HostEnv host) (module : Wasm.Module) (rep : Option Nat)
    (P R : Wasm.Store host → Prop) : Prop :=
  match rep with
  | some r => ∀ st, P st → ∀ tail, Wasm.TerminatesWith env module r st tail
      (fun final values => values = tail ∧ R final)
  | none => ∀ st, P st → R st

def shareProgram (owned : Bool) (x inc : Nat) : Wasm.Program :=
  if owned then [.localGet x, .call inc] else []

def reportProgram (rep : Option Nat) : Wasm.Program :=
  match rep with
  | some r => [.call r]
  | none => []

theorem wp_share {owned : Bool} {inc x : Nat} {e : UInt32} {P : Wasm.Store host → Prop}
    (shares : Shares env module owned inc st e P) (local_ : locals.get x = some (.i32 e))
    (next : ∀ final, P final → Wasm.wp module rest Q final { locals with values := vs } env) :
    Wasm.wp module (shareProgram owned x inc ++ rest) Q st { locals with values := vs } env := by
  cases owned with
  | false => exact next st shares
  | true =>
    have get : ({ locals with values := vs } : Wasm.Locals).get x = some (.i32 e) := by simpa using local_
    simp only [shareProgram, ite_true, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, get]
    apply Wasm.wp_call_tw (shares vs)
    rintro final _ ⟨rfl, post⟩
    exact next final post

theorem wp_report {rep : Option Nat} {P R : Wasm.Store host → Prop} (reports : Reports env module rep P R)
    (pre : P st) (next : ∀ final, R final → Wasm.wp module rest Q final { locals with values := vs } env) :
    Wasm.wp module (reportProgram rep ++ rest) Q st { locals with values := vs } env := by
  cases rep with
  | none => exact next st (reports st pre)
  | some r =>
    simp only [reportProgram, List.cons_append, List.nil_append]
    apply Wasm.wp_call_tw (reports st pre vs)
    rintro final _ ⟨rfl, post⟩
    exact next final post

/-! ## The index -/

/-- An index word that the emitted checks accept, and the number that the
function compares with the size: a heap natural counts as the size. -/
inductive IndexWord (mem : Wasm.Mem) (i size : UInt32) : UInt32 → Prop where
  | small : 1 &&& i ≠ 0 → IndexWord mem i size (i >>> 1)
  | big (hdr : Header) : 1 &&& i = 0 → HeaderAt mem i hdr → LiveHeader i hdr → hdr.kind = .natural →
      hdr.aux1 ≠ 0 → (hdr.aux1 = 1 → i.toNat + 40 ≤ mem.pages * wasmPageBytes ∧
        (mem.read32 (i + 36) = 0 → UInt32.ofNat maxImmediatePayload < mem.read32 (i + 32))) →
      IndexWord mem i size size

/-- The test of the one limb of a small heap natural. -/
def limbProgram (x : Nat) : Wasm.Program := [
  .localGet x, .load32 36, .const 0, .eq,
  .iff 0 0 [.const (UInt32.ofNat maxImmediatePayload), .localGet x, .load32 32, .ltU,
    .iff 0 0 [] [.unreachable]] []]

def naturalProgram (x : Nat) : Wasm.Program := [
  .localGet x, .load32 (UInt32.ofNat (4 * 0)), .const Fir.Wasm.Concrete.ObjectKind.natural.code, .eq,
  .iff 0 0 [] [.unreachable],
  .localGet x, .load32 (UInt32.ofNat (4 * 5)), .const 0, .eq, .iff 0 0 [.unreachable] [],
  .localGet x, .load32 (UInt32.ofNat (4 * 5)), .const 1, .eq, .iff 0 0 (limbProgram x) []]

def indexProgram (x : Nat) : Wasm.Program := [
  .localGet x, .const 1, .and, .iff 0 0 [] (requireLiveProgram x ++ naturalProgram x)]

theorem wp_index {x : Nat} {i size j : UInt32} (index : IndexWord st.mem i size j)
    (local_ : locals.get x = some (.i32 i))
    (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module (indexProgram x ++ rest) Q st { locals with values := vs } env := by
  have get (l : List Wasm.Value) : ({ locals with values := l } : Wasm.Locals).get x = some (.i32 i) := by
    simpa using local_
  simp only [indexProgram, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, get, Wasm.wp_const_cons,
    Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  cases index with
  | small odd =>
    rw [ite_eq_left odd]
    simpa using next
  | big hdr even at_ live kind some_ limb =>
    rw [ite_eq_right (by simpa using even)]
    refine wp_requireLive (vs := vs) at_ live local_ ?_
    simp only [naturalProgram]
    refine wp_field at_ local_ (i := 0) rfl ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, kind, ite_true]
    refine wp_unless (by decide) (wp_field at_ local_ (i := 5) rfl ?_)
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, some_, ite_false]
    refine wp_when (wp_field at_ local_ (i := 5) rfl ?_)
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases one : hdr.aux1 = 1
    · obtain ⟨inside, large⟩ := limb one
      unfold wasmPageBytes at inside
      rw [ite_eq_left (c := hdr.aux1 = 1) one, ite_eq_left (by decide)]
      have high : ¬ i.toNat + (36 : UInt32).toNat + 4 > st.mem.pages * 65536 := by
        rw [show (36 : UInt32).toNat = 36 from rfl]; omega
      have low : ¬ i.toNat + (32 : UInt32).toNat + 4 > st.mem.pages * 65536 := by
        rw [show (32 : UInt32).toNat = 32 from rfl]; omega
      simp only [limbProgram, Wasm.wp_localGet_cons, get, Wasm.wp_load32_cons, high, ite_false,
        Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases zero : st.mem.read32 (i + 36) = 0
      · rw [ite_eq_left (c := st.mem.read32 (i + 36) = 0) zero, ite_eq_left (by decide)]
        simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, get, Wasm.wp_load32_cons, low, ite_false,
          Wasm.wp_ltU_cons, large zero, ite_true]
        refine wp_unless (by decide) ?_
        simpa using next
      · rw [ite_eq_right (c := st.mem.read32 (i + 36) = 0) zero, ite_eq_right (by decide)]
        simpa using next
    · rw [ite_eq_right (c := hdr.aux1 = 1) one, ite_eq_right (by decide)]
      simpa using next

/-- Local `y` receives the number. Local `z` holds the size. -/
def decodeProgram (x y z : Nat) : Wasm.Program := [
  .localGet x, .const 1, .and,
  .iff 0 0 [.localGet x, .const 1, .shrU, .localSet y] [.localGet z, .localSet y]]

/-! ## The function -/

def argumentsProgram (checked : Bool) : Wasm.Program :=
  if checked then requireArrayProgram 2 ++ indexProgram 3 else []

def insideProgram (owned : Bool) (inc : Nat) : Wasm.Program :=
  ResidentArray.elementAddressProgram 2 5 7 ++ ([.localGet 7, .load32 0, .localSet 8] ++
    (shareProgram owned 8 inc ++ [.localGet 8, .ret]))

def outsideProgram (owned : Bool) (inc : Nat) (rep : Option Nat) : Wasm.Program :=
  shareProgram owned 1 inc ++ (reportProgram rep ++ [.localGet 1, .ret])

def bangProgram (checked owned : Bool) (inc : Nat) (rep : Option Nat) : Wasm.Program :=
  argumentsProgram checked ++ (ResidentArray.loadArraySizeProgram 2 4 ++ (decodeProgram 3 5 4 ++
    [.localGet 5, .localGet 4, .ltU, .iff 0 0 (insideProgram owned inc) (outsideProgram owned inc rep)]))

/-- The module knows the functions that the body calls. -/
structure Resolved (sm : Fir.Wasm.Module) (owned : Bool) (report? : Option Name) (inc : Nat) (rep : Option Nat) :
    Prop where
  share : owned = true → FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc
  report : report?.map (fun r => FirTalos.callIndex? sm (.declaration r)) = rep.map some

/-! The same program before adaptation. -/

def requireLiveSource (a : FVarId) : List Instruction := (requireArraySource a).take 17

def limbSource (x : FVarId) : List Instruction := [
  .localGet x, .i32Load .uint32 36, .i32Const .uint32 0, .i32Eq,
  .ifElse [.i32Const .uint32 (UInt32.ofNat maxImmediatePayload), .localGet x, .i32Load .uint32 32, .i32LtU,
    .ifElse [] [.unreachable]] []]

def naturalSource (x : FVarId) : List Instruction := [
  .localGet x, .i32Load .uint32 (UInt32.ofNat headerKindOffset),
  .i32Const .uint32 Fir.Wasm.Concrete.ObjectKind.natural.code, .i32Eq, .ifElse [] [.unreachable],
  .localGet x, .i32Load .uint32 (UInt32.ofNat headerAux1Offset), .i32Const .uint32 0, .i32Eq,
  .ifElse [.unreachable] [],
  .localGet x, .i32Load .uint32 (UInt32.ofNat headerAux1Offset), .i32Const .uint32 1, .i32Eq,
  .ifElse (limbSource x) []]

def indexSource (x : FVarId) : List Instruction := [
  .localGet x, .i32Const .uint32 1, .i32And, .ifElse [] (requireLiveSource x ++ naturalSource x)]

def decodeSource (x y z : FVarId) : List Instruction := [
  .localGet x, .i32Const .uint32 1, .i32And,
  .ifElse [.localGet x, .i32Const .uint32 1, .i32ShrU, .localSet y] [.localGet z, .localSet y]]

def shareSource (owned : Bool) (x : FVarId) : List Instruction :=
  if owned then [.localGet x, .call (.declaration incrementOnceName)] else []

def reportSource (report? : Option Name) : List Instruction :=
  match report? with
  | some r => [.call (.declaration r)]
  | none => []

def insideSource (owned : Bool) : List Instruction :=
  ResidentArray.elementAddressSourceProgram ⟨`array⟩ ⟨`indexValue⟩ ⟨`sourceCursor⟩ ++
    ([.localGet ⟨`sourceCursor⟩, .i32Load .tobject 0, .localSet ⟨`element⟩] ++
    (shareSource owned ⟨`element⟩ ++ [.localGet ⟨`element⟩, .ret]))

def outsideSource (owned : Bool) (report? : Option Name) : List Instruction :=
  shareSource owned ⟨`default⟩ ++ (reportSource report? ++ [.localGet ⟨`default⟩, .ret])

theorem bang_shape (checked owned : Bool) (declaration : Name) (report? : Option Name) :
    (bang checked owned declaration report?).body =
      (if checked then requireArraySource ⟨`array⟩ ++ indexSource ⟨`index⟩ else []) ++
      (ResidentArray.loadArraySizeSourceProgram ⟨`array⟩ ⟨`size⟩ ++
      (decodeSource ⟨`index⟩ ⟨`indexValue⟩ ⟨`size⟩ ++
      [.localGet ⟨`indexValue⟩, .localGet ⟨`size⟩, .i32LtU,
        .ifElse (insideSource owned) (outsideSource owned report?)])) := by
  cases checked <;> cases owned <;> cases report? <;> rfl

theorem bang_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {checked owned : Bool} {declaration : Name}
    {report? : Option Name} {inc : Nat} {rep : Option Nat}
    (adapted : FirTalos.function sm (bang checked owned declaration report?) = .ok tf)
    (resolved : Resolved sm owned report? inc rep) :
    tf.body = bangProgram checked owned inc rep ++
      FirTalos.functionTerminal sm (bang checked owned declaration report?) := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  obtain ⟨share, report⟩ := resolved
  rw [bang_shape]
  have find (v : FVarId) : FirTalos.findFVar? ((bang checked owned declaration report?).params.toList ++
      (bang checked owned declaration report?).locals.toList) v =
      FirTalos.findFVar? ((bang true true `x none).params.toList ++ (bang true true `x none).locals.toList) v :=
    rfl
  generalize bang checked owned declaration report? = f at find
  have p1 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ⟨`default⟩ = some 1 := by rw [find]; decide
  have p2 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ⟨`array⟩ = some 2 := by rw [find]; decide
  have p3 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ⟨`index⟩ = some 3 := by rw [find]; decide
  have l4 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ⟨`size⟩ = some 4 := by rw [find]; decide
  have l5 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ⟨`indexValue⟩ = some 5 := by rw [find]; decide
  have l7 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ⟨`sourceCursor⟩ = some 7 := by rw [find]; decide
  have l8 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ⟨`element⟩ = some 8 := by rw [find]; decide
  have shares (labels : FirTalos.LabelContext) {v : FVarId} {x : Nat}
      (at_ : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v = some x) :
      FirTalos.instructions sm f labels (shareSource owned v) = .ok (shareProgram owned x inc) := by
    cases owned with
    | false => simp [shareSource, shareProgram, FirTalos.instructions, pure, Except.pure]
    | true => simp [shareSource, shareProgram, FirTalos.instructions, FirTalos.instruction, at_, share rfl,
        Bind.bind, Except.bind, pure, Except.pure]
  have reports (labels : FirTalos.LabelContext) :
      FirTalos.instructions sm f labels (reportSource report?) = .ok (reportProgram rep) := by
    cases report? <;> cases rep <;> simp at report
    · simp [reportSource, reportProgram, FirTalos.instructions, pure, Except.pure]
    · simp [reportSource, reportProgram, FirTalos.instructions, FirTalos.instruction, report,
        Bind.bind, Except.bind, pure, Except.pure]
  have inside (labels : FirTalos.LabelContext) :
      FirTalos.instructions sm f labels (insideSource owned) = .ok (insideProgram owned inc) := by
    refine instructions_append ?_ (instructions_append ?_ (instructions_append (shares labels l8) ?_))
    · simp [ResidentArray.elementAddressSourceProgram, ResidentArray.elementAddressProgram,
        ResidentPrimitives.scale4Source, ResidentPrimitives.scale4Program, FirTalos.instructions,
        FirTalos.instruction, p2, l5, l7, Bind.bind, Except.bind, pure, Except.pure]
    · simp [FirTalos.instructions, FirTalos.instruction, l7, l8, Bind.bind, Except.bind, pure, Except.pure]
    · simp [FirTalos.instructions, FirTalos.instruction, l8, Bind.bind, Except.bind, pure, Except.pure]
  have outside (labels : FirTalos.LabelContext) :
      FirTalos.instructions sm f labels (outsideSource owned report?) = .ok (outsideProgram owned inc rep) := by
    refine instructions_append (shares labels p1) (instructions_append (reports labels) ?_)
    simp [FirTalos.instructions, FirTalos.instruction, p1, Bind.bind, Except.bind, pure, Except.pure]
  refine instructions_append ?_ (instructions_append ?_ (instructions_append ?_ ?_))
  · cases checked with
    | false => simp [argumentsProgram, FirTalos.instructions, pure, Except.pure]
    | true =>
      refine instructions_append (array_adapted p2) ?_
      simp [indexSource, indexProgram, requireLiveSource, requireArraySource, requireLiveProgram,
        naturalSource, naturalProgram, limbSource, limbProgram, FirTalos.instructions, FirTalos.instruction, p3,
        Bind.bind, Except.bind, pure, Except.pure, headerFlagsOffset, headerRefCountOffset, headerKindOffset,
        headerAux1Offset]
  · simp [ResidentArray.loadArraySizeSourceProgram, ResidentArray.loadArraySizeProgram,
      FirTalos.instructions, FirTalos.instruction, p2, l4, Bind.bind, Except.bind, pure, Except.pure]
  · simp [decodeSource, decodeProgram, FirTalos.instructions, FirTalos.instruction, p3, l4, l5,
      Bind.bind, Except.bind, pure, Except.pure]
  · simp [FirTalos.instructions, FirTalos.instruction, l4, l5, inside, outside,
      Bind.bind, Except.bind, pure, Except.pure]

/-- One run. `j` is the number compared with the size and `e` the word
returned: the element inside, the default `d` outside. -/
theorem bang_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx inc : Nat} {rep : Option Nat} {hdr : Header}
    {checked owned : Bool} {declaration : Name} {report? : Option Name} {a d i j e : UInt32}
    {erased : Wasm.Value} {tail : List Wasm.Value} {P : Wasm.Store host → Prop}
    (adapted : FirTalos.function sm (bang checked owned declaration report?) = .ok tf)
    (resolved : Resolved sm owned report? inc rep)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (at_ : HeaderAt st.mem a hdr) (ok : ArrayHeader a hdr) (index : IndexWord st.mem i hdr.aux1 j)
    (outcome : (j < hdr.aux1 ∧ st.mem.read32 (ResidentArray.elementAddressWord a j) = e ∧
        (ResidentArray.elementAddressWord a j).toNat + 4 ≤ st.mem.pages * wasmPageBytes ∧
        Shares env module owned inc st e P) ∨
      (¬ j < hdr.aux1 ∧ e = d ∧ ∃ R, Shares env module owned inc st d R ∧ Reports env module rep R P)) :
    Wasm.TerminatesWith env module idx st (.i32 i :: .i32 a :: .i32 d :: erased :: tail)
      (fun final values => P final ∧ values = .i32 e :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [bang_adapted adapted resolved]
  have params : tf.params.length = 4 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have arguments (rest : Wasm.Program) {Q : Wasm.Assertion host}
      (next : Wasm.wp module rest Q st ⟨[erased, .i32 d, .i32 a, .i32 i],
        [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], []⟩ env) :
      Wasm.wp module (argumentsProgram checked ++ rest) Q st ⟨[erased, .i32 d, .i32 a, .i32 i],
        [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], []⟩ env := by
    cases checked with
    | false => exact next
    | true =>
      simp only [argumentsProgram, ite_true, List.append_assoc]
      refine wp_requireArray (locals := ⟨[erased, .i32 d, .i32 a, .i32 i],
        [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], []⟩) (vs := []) at_ ok rfl ?_
      exact wp_index (locals := ⟨[erased, .i32 d, .i32 a, .i32 i],
        [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], []⟩) (vs := []) index rfl next
  unfold bangProgram
  rw [List.append_assoc]
  refine arguments _ ?_
  rw [List.append_assoc]
  refine wp_field (i := 5) (locals := ⟨[erased, .i32 d, .i32 a, .i32 i],
    [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], []⟩) (vs := []) at_ rfl rfl ?_
  have after : Wasm.wp module ([.localGet 5, .localGet 4, .ltU,
        .iff 0 0 (insideProgram owned inc) (outsideProgram owned inc rep)] ++
        FirTalos.functionTerminal sm (bang checked owned declaration report?))
      (FirTalos.Correctness.FunctionBodyPost tf (.i32 i :: .i32 a :: .i32 d :: erased :: tail)
        (fun final values => P final ∧ values = .i32 e :: tail)) st
      ⟨[erased, .i32 d, .i32 a, .i32 i], [.i32 hdr.aux1, .i32 j, .i32 0, .i32 0, .i32 0], []⟩ env := by
    simp
    apply Wasm.wp_iff_cons rfl
    rcases outcome with ⟨lt, read, bound, shares⟩ | ⟨ge, rfl, R, shares, reports⟩
    · have load : ¬ st.mem.pages * 65536 < (ResidentArray.elementAddressWord a j).toNat + 4 := by
        unfold wasmPageBytes at bound; omega
      rw [ite_eq_left (c := j < hdr.aux1) lt, ite_eq_left (by decide)]
      simp [insideProgram, ResidentArray.elementAddressProgram, ResidentPrimitives.scale4Program,
        Wasm.Locals.set?]
      rw [(ResidentArrayOwned.address_eq a j).2, ite_eq_right load, (ResidentArrayOwned.address_eq a j).1, read]
      refine wp_share (locals := ⟨[erased, .i32 d, .i32 a, .i32 i], [.i32 hdr.aux1, .i32 j, .i32 0,
        .i32 (ResidentArray.elementAddressWord a j), .i32 e], []⟩) (vs := []) shares rfl fun final post => ?_
      simpa [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results] using post
    · rw [ite_eq_right (c := j < hdr.aux1) ge, ite_eq_right (by decide)]
      refine wp_share (locals := ⟨[erased, .i32 e, .i32 a, .i32 i],
        [.i32 hdr.aux1, .i32 j, .i32 0, .i32 0, .i32 0], []⟩) (vs := []) shares rfl fun mid post => ?_
      refine wp_report (locals := ⟨[erased, .i32 e, .i32 a, .i32 i],
        [.i32 hdr.aux1, .i32 j, .i32 0, .i32 0, .i32 0], []⟩) (vs := []) reports post fun final post => ?_
      simpa [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results] using post
  rw [List.append_assoc]
  simp only [decodeProgram, List.cons_append, List.nil_append]
  simp [Wasm.Locals.set?]
  apply Wasm.wp_iff_cons rfl
  cases index with
  | small odd =>
    rw [ite_eq_left odd]
    simpa [Wasm.Locals.set?] using after
  | big _ even =>
    rw [ite_eq_right (by simpa using even)]
    simpa [Wasm.Locals.set?] using after

/-! ## The host -/

/-- An index of a small array, as the emitted code sees it. -/
theorem indexWord {mem : Wasm.Mem} {tables : ClosureTables} {s : MemoryState} {am : AddrMap}
    {h : Heap .bits32} {c : ConcreteValue} {y w : Value .bits32} {k : Nat} {size : UInt32}
    (rel : LiveMappedHeapRel tables h s am) (canonical : CanonicalHeaders h s am) (large : LargeNaturals h)
    (memory : ResidentMemoryRel s mem) (val : SpecValueRel am c y) (ok : checkedValue y .tobject = .ok w)
    (decoded : (decode s .tobject c).bind position = some k) (most : size.toNat < 1073741824) :
    ∃ i j, c = .word32 i ∧ IndexWord mem (UInt32.ofNat i.value) size j ∧ (j < size ↔ k < size.toNat) ∧
      (k < size.toNat → j = UInt32.ofNat k) := by
  rw [(decode_eq rel.1 (rel.value val) val ok).1] at decoded
  cases val with
  | tagged n p =>
    simp only [content, position, Option.bind_some, Option.some.injEq] at decoded
    subst decoded
    have fits : n ≤ maxImmediatePayload := p
    have shift := Word32.encodeImmediate_shr_one n fits
    have odd := Word32.encodeImmediate_and_one n fits
    refine ⟨_, _, rfl, .small (by rw [UInt32.and_comm, odd]; decide), ?_, fun _ => shift⟩
    rw [show UInt32.ofNat (Word32.encodeImmediate n p).value >>> 1 = UInt32.ofNat n from shift,
      UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; unfold maxImmediatePayload at fits; omega)]
  | heap l a map heap =>
    obtain ⟨d, cell, live⟩ := rel.2 l a map
    have isNatural : d.object = .natural k := by
      cases o : d.object <;> simp [content, cell, live, o, isLeaf, position] at decoded
      rw [decoded]
    have big := large l d k cell live isNatural
    have limit : WordSize.bits32.maxTaggedPayload = 2147483647 := by decide
    rw [limit] at big
    obtain ⟨hdr, _, exact, bound, inside, header, obj⟩ := liveHeader rel canonical map cell live
    simp only [ObjectRel, isNatural] at obj
    obtain ⟨kind, _, bytes, limbs⟩ := obj
    have even : 1 &&& UInt32.ofNat a.value = 0 := by
      have aligned := header.aligned
      rw [show (1 : UInt32) = UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) &&& 1 by decide,
        UInt32.and_comm, ← UInt32.and_assoc, aligned]
      decide
    refine ⟨a, size, rfl, .big hdr even (headerAt memory exact bound) header kind (fun zero => ?_)
      (fun one => ?_), ⟨fun lt => absurd lt (UInt32.lt_irrefl _), fun lt => by omega⟩, fun lt => by omega⟩
    · rw [zero] at limbs
      cases limbs
      omega
    · rw [one] at limbs bytes
      have at_ : a.value + headerBytes + 7 < s.memory.size := by
        simp only [naturalLimbBytes, headerBytes, UInt32.toNat_one] at bytes ⊢; omega
      have low := memory.readUInt32_eq_read32 (address := a.value + headerBytes) (by omega)
      have high := memory.readUInt32_eq_read32 (address := a.value + headerBytes + 4) (by omega)
      have word : (UInt32.ofNat a.value).toNat = a.value :=
        UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
      have sum (n : Nat) : UInt32.ofNat a.value + UInt32.ofNat n = UInt32.ofNat (a.value + n) :=
        (UInt32.ofNat_add ..).symm
      refine ⟨by rw [word, ← memory.size_eq]; simp only [headerBytes] at at_; omega, fun zero => ?_⟩
      rw [show (36 : UInt32) = UInt32.ofNat 36 from rfl, sum] at zero
      rw [show (32 : UInt32) = UInt32.ofNat 32 from rfl, sum]
      simp only [headerBytes] at low high
      simp only [UInt32.toNat_one, readNaturalLimbs, LinearMemory.readUInt64, headerBytes, naturalLimbBytes,
        Nat.mul_zero, Nat.add_zero, low, high, zero, Bind.bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at limbs
      rw [UInt32.lt_iff_toNat_lt, show (UInt32.ofNat maxImmediatePayload).toNat = 2147483647 by decide]
      generalize mem.read32 _ = lo at limbs ⊢
      simp at limbs
      omega
  | erased => cases decoded
  | _ => cases ok

/-- What the host has read when it answers `a[i]!`. The answer is `v`, with
the message `r`. -/
structure BangSlot (mem : Wasm.Mem) (args : Array ConcreteValue) (v : Word32) (r : Option String) where
  e : ConcreteValue
  d : Word32
  a : Word32
  i : Word32
  j : UInt32
  hdr : Header
  args_eq : args.toList = [e, .word32 d, .word32 a, .word32 i]
  header : HeaderAt mem (UInt32.ofNat a.value) hdr
  array : ArrayHeader (UInt32.ofNat a.value) hdr
  index : IndexWord mem (UInt32.ofNat i.value) hdr.aux1 j
  outcome : (j < hdr.aux1 ∧ r = none ∧
      mem.read32 (ResidentArray.elementAddressWord (UInt32.ofNat a.value) j) = UInt32.ofNat v.value ∧
      (ResidentArray.elementAddressWord (UInt32.ofNat a.value) j).toNat + 4 ≤ mem.pages * wasmPageBytes) ∨
    (¬ j < hdr.aux1 ∧ r = some boundsMessage ∧ v = d)

theorem bangSlot {mem : Wasm.Mem} {tables : ClosureTables} {m : Spec.Module} {q : Request .bits32}
    {h : Heap .bits32} {s t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {loan : Bool} (op : readOp q.name = some (.bang loan))
    (index : q.params.toList[3]?.map paramType = some .tobject)
    (wf : q.wellFormed m) (rel : LiveMappedHeapRel tables h s am) (canonical : CanonicalHeaders h s am)
    (large : LargeNaturals h) (memory : ResidentMemoryRel s mem)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (answer : arrayHost m q.name args s w = .ok x t z event) :
    ∃ v r, Nonempty (BangSlot mem args v r) ∧
      (∃ y, SpecValueRel am (.word32 v) y ∧ y.matchesType .tobject = true) ∧
      arrayAnswer s w (.item loan (.word32 v) r) = .ok x t z event := by
  obtain ⟨_, d, declared, _, params, _, _, _, _, typed⟩ := wf
  have pairs := typed_pairs (rel.args vals) typed vals
  have both := find_agree (host_agree rel.1) (.bang loan) pairs
  unfold arrayHost at answer
  rw [declared, op] at answer
  simp only [Option.bind_some, ← params] at answer
  split at answer
  case isFalse => cases answer
  split at answer
  · cases answer
  next r result =>
  have element_ : ∀ c r', r = .item loan c r' → ∃ v, SpecValueRel am c v ∧ v.matchesType .tobject = true := by
    rintro c r' rfl
    rw [result] at both
    generalize source : find (sourceReader h) _ _ = g at both
    cases both with
    | item _ _ val => exact ⟨_, val.1, (find_item source).1⟩
  split at answer
  case isFalse => cases answer
  have sizes := (RC.bindParams_typed typed).1
  have sizes' := vals.1
  have whole : args.toList = (q.params.toList.zip args.toList).map Prod.snd :=
    (List.map_snd_zip (by simp only [Array.length_toList]; omega)).symm
  have kinds : q.params.toList = (q.params.toList.zip args.toList).map Prod.fst :=
    (List.map_fst_zip (by simp only [Array.length_toList]; omega)).symm
  rw [kinds] at index
  generalize q.params.toList.zip args.toList = l at result pairs whole index
  generalize q.params.toList.zip q.args.toList = l' at pairs
  unfold find at result
  split at result <;> try contradiction
  next loan' first pd cd p c pi ci eq =>
  cases eq
  split at result
  case isFalse => cases result
  next lent =>
  cases pairs with
  | cons _ pairs =>
  cases pairs with
  | cons second pairs =>
  cases pairs with
  | cons third pairs =>
  cases pairs with
  | cons fourth _ =>
  obtain ⟨d, rfl⟩ : ∃ d, cd = .word32 d := by
    obtain ⟨val, _, v, ok⟩ := second
    have plain : ∀ u, paramType pd ≠ .scalar u := by
      intro u scalar
      simp [hostReader, scalar] at lent
    have word := checked_word plain ok
    cases val with
    | tagged | heap | erased => exact ⟨_, rfl⟩
    | _ => exact absurd rfl (word _)
  obtain ⟨val, _, v, ok⟩ := third
  split at result
  case h_2 => cases result
  next b k block position_ =>
  obtain ⟨n, f⟩ := b
  simp only [hostReader] at block position_
  split at block <;> try cases block
  next a plain =>
  have word := checked_word (fun t e => plain t e) ok
  obtain ⟨l, map⟩ := blockMapped val word block
  obtain ⟨hdr, read, size, exact, bound, header⟩ := arrayHeader rel canonical map block
  simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq] at index
  obtain ⟨val4, _, w4, ok4⟩ := fourth
  rw [index] at position_ ok4
  obtain ⟨i, j, rfl, iw, less, here⟩ := indexWord rel canonical large memory val4 ok4 position_ header.most
  simp only [arrayBlock, read] at block
  split at block <;> cases block
  simp only at result
  split at result
  · next lt =>
    obtain ⟨y, element, rfl⟩ := Option.map_eq_some_iff.mp result
    cases slot : s.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k) with
    | error e => rw [slot] at element; cases element
    | ok v =>
      rw [slot] at element
      cases element
      have inside := read_inside slot
      have address := ResidentArray.elementAddressWord_ofNat a.value k
      refine ⟨v, none, ⟨{
        e := _, d := d, a := a, i := i, j := j, hdr := hdr
        args_eq := whole, header := headerAt memory exact bound, array := header, index := iw
        outcome := .inl ⟨less.mpr lt, rfl, ?_, ?_⟩ }⟩, element_ _ _ rfl, answer⟩
      · rw [here lt, address]; exact memory.readWord32_eq_read32 inside slot
      · rw [here lt, address, memory.address_roundtrip inside, ← memory.size_eq]; omega
  · next ge =>
    cases result
    exact ⟨d, _, ⟨{
      e := _, d := d, a := a, i := i, j := j, hdr := hdr
      args_eq := whole, header := headerAt memory exact bound, array := header, index := iw
      outcome := .inr ⟨fun lt => ge (less.mp lt), rfl, rfl⟩ }⟩, element_ _ _ rfl, answer⟩

/-! ## The function implements the host -/

/-- The module has `fir_inc_once` at `inc`. -/
structure HasIncrement (sm : Fir.Wasm.Module) (module : Wasm.Module) (inc : Nat) : Prop where
  resolved : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc
  notImport : module.imports[inc]? = none
  code : ∃ ti, FirTalos.function sm once = .ok ti ∧ module.funcs[inc - module.imports.length]? = some ti

/-- The store after the host's step: only the memory changed, and it is related
to the host's memory `t`. -/
def Holds (st : Wasm.Store host) (t : MemoryState) (final : Wasm.Store host) : Prop :=
  ∃ mem, final = { st with mem := mem } ∧ ResidentMemoryRel t mem

/-- The host's last step on a loan or an owned element. -/
theorem answer_shares {sm : Fir.Wasm.Module} {inc : Nat} {tables : ClosureTables}
    {h : Heap .bits32} {s t : MemoryState} {am : AddrMap} {w z : Nat} {x : ConcreteValue}
    {event : Option Observed} {v : Word32} {r : Option String} {owned : Bool}
    (rel : LiveMappedHeapRel tables h s am) (canonical : CanonicalHeaders h s am)
    (memory : ResidentMemoryRel s st.mem)
    (val : ∃ y, SpecValueRel am (.word32 v) y ∧ y.matchesType .tobject = true)
    (answer : arrayAnswer s w (.item (!owned) (.word32 v) r) = .ok x t z event)
    (increment : owned = true → HasIncrement sm module inc) :
    z = w ∧ event = r.map .report ∧ x = .word32 v ∧
      Shares env module owned inc st (UInt32.ofNat v.value) (Holds st t) := by
  cases owned with
  | true =>
    obtain ⟨_, notImport, ti, code, found⟩ := increment rfl
    exact ResidentArrayOwned.share_runs rel canonical memory rfl val answer code notImport found
  | false =>
    simp only [Bool.not_false, arrayAnswer, TargetReply.ok.injEq] at answer
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer
    exact ⟨rfl, rfl, rfl, st.mem, rfl, memory⟩

/-- Whenever the host answers `a[i]!`, the emitted function runs and returns
the same word.

If the host reports nothing, the memories are related afterwards. If it reports
the failed bounds check, the function calls the report function from a store
with related memories, and returns with what that call establishes. -/
theorem bang_implements {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx inc : Nat} {rep : Option Nat}
    {checked owned : Bool} {declaration : Name} {report? : Option Name}
    {tables : ClosureTables} {m : Spec.Module} {q : Request .bits32} {h : Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {tail : List Wasm.Value}
    (op : readOp q.name = some (.bang (!owned)))
    (index : q.params.toList[3]?.map paramType = some .tobject) (wf : q.wellFormed m)
    (rel : LiveMappedHeapRel tables h s am) (canonical : CanonicalHeaders h s am) (large : LargeNaturals h)
    (memory : ResidentMemoryRel s st.mem) (vals : TraceRel (SpecValueRel am) args q.args)
    (answer : arrayHost m q.name args s w = .ok x t z event)
    (adapted : FirTalos.function sm (bang checked owned declaration report?) = .ok tf)
    (increment : owned = true → HasIncrement sm module inc)
    (report : report?.map (fun r => FirTalos.callIndex? sm (.declaration r)) = rep.map some)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf) :
    z = w ∧ ∃ e d a i v,
      args.toList = [e, .word32 d, .word32 a, .word32 i] ∧ x = .word32 v ∧
      ((event = none ∧ ∀ erased, Wasm.TerminatesWith env module idx st
          (.i32 (UInt32.ofNat i.value) :: .i32 (UInt32.ofNat a.value) :: .i32 (UInt32.ofNat d.value) ::
            erased :: tail)
          (fun final values => Holds st t final ∧ values = .i32 (UInt32.ofNat v.value) :: tail)) ∨
        (event = some (.report boundsMessage) ∧ ∀ P, Reports env module rep (Holds st t) P →
          ∀ erased, Wasm.TerminatesWith env module idx st
            (.i32 (UInt32.ofNat i.value) :: .i32 (UInt32.ofNat a.value) :: .i32 (UInt32.ofNat d.value) ::
              erased :: tail)
            (fun final values => P final ∧ values = .i32 (UInt32.ofNat v.value) :: tail))) := by
  obtain ⟨v, r, ⟨slot⟩, val, answer⟩ := bangSlot op index wf rel canonical large memory vals answer
  obtain ⟨e, d, a, i, j, hdr, args_eq, header, array, iw, outcome⟩ := slot
  obtain ⟨world, event_, same, shares⟩ :=
    answer_shares (env := env) rel canonical memory val answer increment
  have resolved : Resolved sm owned report? inc rep := ⟨fun yes => (increment yes).resolved, report⟩
  refine ⟨world, e, d, a, i, v, args_eq, same, ?_⟩
  rcases outcome with ⟨lt, rfl, read, bound⟩ | ⟨ge, rfl, rfl⟩
  · exact .inl ⟨event_, fun erased =>
      bang_runs adapted resolved notImport found header array iw (.inl ⟨lt, read, bound, shares⟩)⟩
  · exact .inr ⟨event_, fun P reports erased =>
      bang_runs adapted resolved notImport found header array iw (.inr ⟨ge, rfl, _, shares, reports⟩)⟩

end FirTalos.ResidentArrayBang
