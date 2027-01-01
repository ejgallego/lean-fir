module

public import FirTalos.Correctness.StructuredWasmAdequacy
public import FirTalos.Correctness.StructuredWasmHalt

/-!
# From `Wasm.run` to the step machine

The helper theorems are about `Wasm.run`, which takes fuel and returns a result.
The simulation is about `StructuredWasmStep`. For the code that the compiler
emits, a run with a result is a path of steps: `run_steps` for a return and
`run_traps` for a trap. `adapt_emitted` says that every adapted
module is such code. The other direction is `StructuredWasmStep.finitePath_run`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExecSteps

open Wasm FirTalos.Correctness

/-- The emitted instructions that neither branch nor call. -/
def ordinary : Instruction → Bool
  | .const _ | .constI64 _ | .f32Const _ | .f64Const _ | .localGet _ | .localSet _
  | .globalGet _ | .globalSet _ | .eqz | .eq | .ne | .ltS | .ltU | .gtS | .gtU | .leS | .leU
  | .geS | .geU | .clz | .ctz | .popcnt | .add | .sub | .mul | .divS | .divU | .remS | .remU
  | .and | .or | .xor | .shl | .shrS | .shrU | .rotl | .rotr | .eqzI64 | .eqI64 | .neI64
  | .ltSI64 | .ltUI64 | .gtSI64 | .gtUI64 | .leSI64 | .leUI64 | .geSI64 | .geUI64 | .clzI64
  | .ctzI64 | .popcntI64 | .addI64 | .subI64 | .mulI64 | .divSI64 | .divUI64 | .remSI64
  | .remUI64 | .andI64 | .orI64 | .xorI64 | .shlI64 | .shrSI64 | .shrUI64 | .rotlI64 | .rotrI64
  | .f32Eq | .f32Ne | .f32Lt | .f32Gt | .f32Le | .f32Ge | .f32Abs | .f32Neg | .f32Ceil
  | .f32Floor | .f32Trunc | .f32Nearest | .f32Sqrt | .f32Add | .f32Sub | .f32Mul | .f32Div
  | .f32Min | .f32Max | .f32Copysign | .f64Eq | .f64Ne | .f64Lt | .f64Gt | .f64Le | .f64Ge
  | .f64Abs | .f64Neg | .f64Ceil | .f64Floor | .f64Trunc | .f64Nearest | .f64Sqrt | .f64Add
  | .f64Sub | .f64Mul | .f64Div | .f64Min | .f64Max | .f64Copysign | .load32 _ | .load8S _
  | .load8U _ | .load16S _ | .load16U _ | .load64 _ | .load8SI64 _ | .load8UI64 _
  | .load16SI64 _ | .load16UI64 _ | .load32SI64 _ | .load32UI64 _ | .f32Load _ | .f64Load _
  | .store8 _ | .store16 _ | .store32 _ | .store64 _ | .store8I64 _ | .store16I64 _
  | .store32I64 _ | .f32Store _ | .f64Store _ | .memorySize | .memoryGrow | .wrapI64
  | .extendSI32 | .extendUI32 | .extend8S | .extend16S | .extend8SI64 | .extend16SI64
  | .extend32SI64 | .f32ConvertI32S | .f32ConvertI32U | .f32ConvertI64S | .f32ConvertI64U
  | .f64ConvertI32S | .f64ConvertI32U | .f64ConvertI64S | .f64ConvertI64U | .i32TruncF32S
  | .i32TruncF32U | .i32TruncF64S | .i32TruncF64U | .i64TruncF32S | .i64TruncF32U
  | .i64TruncF64S | .i64TruncF64U | .i32TruncSatF32S | .i32TruncSatF32U | .i32TruncSatF64S
  | .i32TruncSatF64U | .i64TruncSatF32S | .i64TruncSatF32U | .i64TruncSatF64S
  | .i64TruncSatF64U | .f32DemoteF64 | .f64PromoteF32 | .i32ReinterpretF32 | .i64ReinterpretF64
  | .f32ReinterpretI32 | .f64ReinterpretI64 | .unreachable => true
  | _ => false

/-- The outcomes of an instruction that neither branches nor calls. -/
def Local {α : Type} : Continuation α → Prop
  | .Fallthrough .. | .Trap .. | .Invalid .. => True
  | _ => False

set_option maxHeartbeats 4000000 in
theorem ordinary_local {α : Type} {m : Module} {env : HostEnv α} {st : Store α} {s : Locals} {i : Instruction}
    (h : ordinary i = true) : Local (execOne 1 m st s i env) := by
  cases i <;> first
    | (exact absurd h (by decide))
    | (unfold execOne; repeat' split) <;> trivial

theorem ordinary_emitted {i : Instruction} (h : ordinary i = true) : IsEmittedAtomicInstruction i := by
  cases i <;> first | trivial | exact absurd h (by decide)

mutual
/-- Emitted code inside `d` labels: no branch leaves the function. -/
def fits : Nat → Program → Bool
  | _, [] => true
  | d, i :: p => fitsOne d i && fits d p

def fitsOne : Nat → Instruction → Bool
  | d, .block _ _ body [] [] => fits (d + 1) body
  | d, .loop 0 _ body [] [] => fits (d + 1) body
  | d, .iff _ _ yes no [] [] => fits (d + 1) yes && fits (d + 1) no
  | d, .br n => n < d
  | _, .call _ => true
  | _, .ret => true
  | _, i => ordinary i
end

variable {α : Type} {m : Module} {env : HostEnv α}

/-- The next instruction traps. -/
def Traps (m : Module) (env : HostEnv α) (state : StructuredWasmState α) (st : Store α) (msg : String) : Prop :=
  ∃ s i rest, state.control = .running s (i :: rest) ∧
    execOne 1 m state.store s i env = .Trap st msg ∧
    (ordinary i = true ∨ ∃ id imp, i = .call id ∧ m.imports[id]? = some imp)

/-- What a result of `exec` says about the steps from `start`. -/
def Reached (m : Module) (env : HostEnv α) (start : StructuredWasmState α) (d : Nat) (rest : Program)
    (frames : List StructuredWasmFrame) : Continuation α → Prop
  | .Fallthrough st s => FiniteReaches (StructuredWasmStep m env) start ⟨st, .running s rest, frames⟩
  | .Break k st s => k < d ∧ FiniteReaches (StructuredWasmStep m env) start ⟨st, .breaking k s, frames⟩
  | .Return st vs => FiniteReaches (StructuredWasmStep m env) start ⟨st, .returning vs, frames⟩
  | .Trap st msg => ∃ last, FiniteReaches (StructuredWasmStep m env) start last ∧ Traps m env last st msg
  | .ReturnCall .. => False
  | _ => True

theorem Reached.after {a b : StructuredWasmState α} {d : Nat} {rest : Program}
    {frames : List StructuredWasmFrame} {c : Continuation α}
    (first : FiniteReaches (StructuredWasmStep m env) a b) (h : Reached m env b d rest frames c) :
    Reached m env a d rest frames c := by
  cases c with
  | Fallthrough | Return => exact first.trans h
  | Break => exact ⟨h.1, first.trans h.2⟩
  | Trap => obtain ⟨last, path, trap⟩ := h; exact ⟨last, first.trans path, trap⟩
  | ReturnCall => exact h
  | _ => trivial

/-- Every function of the module is emitted code. -/
def Emitted (m : Module) : Prop := ∀ f ∈ m.funcs, fits 0 f.body = true

/-- The claim for one instruction. A loop also has it when its body restarts. -/
structure One (m : Module) (env : HostEnv α) (fuel : Nat) : Prop where
  step : ∀ {d i st s rest frames}, fitsOne d i = true →
    Reached m env ⟨st, .running s (i :: rest), frames⟩ d rest frames (execOne fuel m st s i env)
  again : ∀ {d r body st s rest frames}, fits (d + 1) body = true →
    Reached m env ⟨st, .running s body, .loop 0 r s.values body rest :: frames⟩ d rest frames
      (execOne fuel m st s (.loop 0 r body) env)

theorem One.program {fuel : Nat} (one : One m env fuel) :
    ∀ {p : Program} {d st s rest frames}, fits d p = true →
      Reached m env ⟨st, .running s (p ++ rest), frames⟩ d rest frames (exec fuel m st s p env)
  | [], d, st, s, rest, frames, _ => by simpa [exec, Reached] using finiteReaches_refl _
  | i :: p, d, st, s, rest, frames, ok => by
    simp only [fits, Bool.and_eq_true] at ok
    have first := one.step (st := st) (s := s) (rest := p ++ rest) (frames := frames) ok.1
    unfold exec
    cases h : execOne fuel m st s i env with
    | Fallthrough st' s' =>
      rw [h] at first
      exact (one.program ok.2).after first
    | _ => rw [h] at first; exact first

theorem execOne_block_eq (f : Nat) (m : Module) (env : HostEnv α) (st : Store α) (s : Locals) (p r : Nat) (body : Program) :
    execOne (f + 1) m st s (.block p r body) env =
      match exec f m st s body env with
      | .Fallthrough st s' => .Fallthrough st { s' with values := s'.values.take r ++ s.values.drop p }
      | .Break 0 st s' => .Fallthrough st { s' with values := s'.values.take r ++ s.values.drop p }
      | .Break (k + 1) st s => .Break k st s
      | other => other := by
  rw [execOne.eq_def]; rfl

theorem execOne_iff_eq (f : Nat) (m : Module) (env : HostEnv α) (st : Store α) (ps ls vs : List Value) (c : UInt32)
    (p r : Nat) (yes no : Program) :
    execOne (f + 1) m st ⟨ps, ls, .i32 c :: vs⟩ (.iff p r yes no) env =
      match exec f m st ⟨ps, ls, vs⟩ (if c ≠ 0 then yes else no) env with
      | .Fallthrough st s' => .Fallthrough st { s' with values := s'.values.take r ++ vs.drop p }
      | .Break 0 st s' => .Fallthrough st { s' with values := s'.values.take r ++ vs.drop p }
      | .Break (k + 1) st s => .Break k st s
      | other => other := by
  rw [execOne.eq_def]; rfl

theorem execOne_iff_shape {f : Nat} {st : Store α} {s : Locals} {p r : Nat} {yes no : Program}
    (shape : ∀ c vs, s.values ≠ .i32 c :: vs) :
    ∃ msg, execOne (f + 1) m st s (.iff p r yes no) env = .Invalid msg := by
  rw [execOne.eq_def]
  dsimp only
  split
  · next h => exact absurd h (shape _ _)
  · exact ⟨_, rfl⟩

theorem execOne_call_eq (f : Nat) (m : Module) (env : HostEnv α) (st : Store α) (s : Locals) (id : Nat) :
    execOne (f + 1) m st s (.call id) env =
      match run f m id st s.values env with
      | .Success vs st' => .Fallthrough st' { s with values := vs }
      | .Trap st' msg => .Trap st' msg
      | .Invalid msg => .Invalid msg
      | .OutOfFuel => .OutOfFuel
      | .Thrown tag args st' => .Throwing tag args st' s := by
  rw [execOne.eq_def]; rfl

theorem execOne_br_eq (f : Nat) (m : Module) (env : HostEnv α) (st : Store α) (s : Locals) (n : Nat) :
    execOne (f + 1) m st s (.br n) env = .Break n st s := by
  rw [execOne.eq_def]

theorem execOne_ret_eq (f : Nat) (m : Module) (env : HostEnv α) (st : Store α) (s : Locals) :
    execOne (f + 1) m st s .ret env = .Return st s.values := by
  rw [execOne.eq_def]

/-- A label frame closes a finished body. -/
theorem Reached.label {start : StructuredWasmState α} {d r : Nat} {below : List Value} {rest : Program}
    {frames : List StructuredWasmFrame} {c : Continuation α}
    (h : Reached m env start (d + 1) [] (.label r below rest :: frames) c) :
    Reached m env start d rest frames (match (motive := Continuation α → Continuation α) c with
      | .Fallthrough st s => .Fallthrough st { s with values := s.values.take r ++ below }
      | .Break 0 st s => .Fallthrough st { s with values := s.values.take r ++ below }
      | .Break (k + 1) st s => .Break k st s
      | other => other) := by
  cases c with
  | Fallthrough => exact h.trans (finiteReaches_of_step .leaveLabel)
  | Break k =>
    cases k with
    | zero => exact h.2.trans (finiteReaches_of_step .breakLabelZero)
    | succ k => exact ⟨by have := h.1; omega, h.2.trans (finiteReaches_of_step .breakLabelSucc)⟩
  | Return => exact h.trans (finiteReaches_of_step .returnLabel)
  | _ => exact h

/-- A call frame closes a finished body. -/
theorem Reached.call {start : StructuredWasmState α} {r : Nat} {below : List Value} {rest : Program}
    {s : Locals} {frames : List StructuredWasmFrame} {c : Continuation α}
    (h : Reached m env start 0 [] (.call r below s rest :: frames) c) :
    match (motive := Continuation α → Prop) c with
    | .Fallthrough st t => FiniteReaches (StructuredWasmStep m env) start
        ⟨st, .running { s with values := t.values.take r ++ below } rest, frames⟩
    | .Return st vs => FiniteReaches (StructuredWasmStep m env) start
        ⟨st, .running { s with values := vs.take r ++ below } rest, frames⟩
    | .Break .. | .ReturnCall .. => False
    | .Trap st msg => ∃ last, FiniteReaches (StructuredWasmStep m env) start last ∧ Traps m env last st msg
    | _ => True := by
  cases c with
  | Fallthrough => exact h.trans (finiteReaches_of_step .leaveCall)
  | Break => exact absurd h.1 (Nat.not_lt_zero _)
  | Return => exact h.trans (finiteReaches_of_step .returnCall)
  | _ => exact h

theorem one_zero : One m env 0 where
  step {_ i _ _ _ _} _ := by
    have none : ∀ st s, execOne 0 m st s i env = .OutOfFuel := fun st s => by rw [execOne.eq_def]
    rw [none]; trivial
  again {_ r body _ _ _ _} _ := by
    have none : ∀ st s, execOne 0 m st s (.loop 0 r body) env = .OutOfFuel := fun st s => by rw [execOne.eq_def]
    rw [none]; trivial

theorem one_ordinary {fuel d : Nat} {i : Instruction} {st : Store α} {s : Locals} {rest : Program}
    {frames : List StructuredWasmFrame} (h : ordinary i = true) :
    Reached m env ⟨st, .running s (i :: rest), frames⟩ d rest frames (execOne (fuel + 1) m st s i env) := by
  have loc := ordinary_local (m := m) (env := env) (st := st) (s := s) h
  have same : execOne (fuel + 1) m st s i env = execOne 1 m st s i env :=
    execOne_fuel_mono (by omega) (fun none => by rw [none] at loc; exact loc)
  rw [same]
  cases run : execOne 1 m st s i env with
  | Fallthrough => exact finiteReaches_of_step (.atomic (ordinary_emitted h) run)
  | Trap => exact ⟨_, finiteReaches_refl _, s, i, rest, rfl, run, .inl h⟩
  | Invalid => trivial
  | _ => rw [run] at loc; exact loc.elim

theorem again_succ {fuel d r : Nat} {body rest : Program} {st : Store α} {s : Locals}
    {frames : List StructuredWasmFrame} (one : One m env fuel) (ok : fits (d + 1) body = true) :
    Reached m env ⟨st, .running s body, .loop 0 r s.values body rest :: frames⟩ d rest frames
      (execOne (fuel + 1) m st s (.loop 0 r body) env) := by
  have inner := one.program (st := st) (s := s) (rest := []) (frames := .loop 0 r s.values body rest :: frames) ok
  rw [List.append_nil] at inner
  rw [execOne_loop_succ]
  cases h : exec fuel m st s body env with
  | Fallthrough => rw [h] at inner; exact inner.trans (finiteReaches_of_step .leaveLoop)
  | Break k st' s' =>
    rw [h] at inner
    cases k with
    | zero =>
      have next := one.again (st := st') (s := { s' with values := s.values }) (r := r) (rest := rest)
        (frames := frames) ok
      exact next.after (inner.2.trans (finiteReaches_of_step .breakLoopZero))
    | succ k => exact ⟨by have := inner.1; omega, inner.2.trans (finiteReaches_of_step .breakLoopSucc)⟩
  | Return => rw [h] at inner; exact inner.trans (finiteReaches_of_step .returnLoop)
  | _ => rw [h] at inner; exact inner

theorem step_iff {fuel d p r : Nat} {yes no rest : Program} {st : Store α} {s : Locals}
    {frames : List StructuredWasmFrame} (one : One m env fuel)
    (okYes : fits (d + 1) yes = true) (okNo : fits (d + 1) no = true) :
    Reached m env ⟨st, .running s (.iff p r yes no :: rest), frames⟩ d rest frames
      (execOne (fuel + 1) m st s (.iff p r yes no) env) := by
  by_cases shape : ∃ c vs, s.values = .i32 c :: vs
  · obtain ⟨c, vs, eq⟩ := shape
    obtain ⟨params, locals, values⟩ := s
    cases eq
    rw [execOne_iff_eq]
    by_cases zero : c = 0
    · subst zero
      have body := one.program (st := st) (s := ⟨params, locals, vs⟩) (rest := [])
        (frames := .label r (vs.drop p) rest :: frames) okNo
      rw [List.append_nil] at body
      exact (body.after (finiteReaches_of_step
        (.enterIffElse (locals := ⟨params, locals, vs⟩) (thenBody := yes) (paramArity := p)))).label
    · have body := one.program (st := st) (s := ⟨params, locals, vs⟩) (rest := [])
        (frames := .label r (vs.drop p) rest :: frames) okYes
      rw [List.append_nil] at body
      rw [ite_eq_left zero]
      exact (body.after (finiteReaches_of_step
        (.enterIffThen (locals := ⟨params, locals, vs⟩) (elseBody := no) (paramArity := p) zero))).label
  · obtain ⟨msg, eq⟩ := execOne_iff_shape (m := m) (env := env) (f := fuel) (st := st) (p := p) (r := r)
      (yes := yes) (no := no) (s := s) (fun c vs h => shape ⟨c, vs, h⟩)
    rw [eq]; trivial

theorem step_call {fuel d id : Nat} {rest : Program} {st : Store α} {s : Locals}
    {frames : List StructuredWasmFrame} (emitted : Emitted m) (one : One m env fuel) :
    Reached m env ⟨st, .running s (.call id :: rest), frames⟩ d rest frames
      (execOne (fuel + 1) m st s (.call id) env) := by
  cases imported : m.imports[id]? with
  | some imp =>
    have same : execOne (fuel + 1) m st s (.call id) env = execOne 1 m st s (.call id) env := by
      rw [execOne_call_eq, execOne_call_eq, run, run, imported]
    rw [same]
    cases h : execOne 1 m st s (.call id) env with
    | Fallthrough => exact finiteReaches_of_step (.importedCall imported h)
    | Trap => exact ⟨_, finiteReaches_refl _, s, _, rest, rfl, h, .inr ⟨id, imp, rfl, imported⟩⟩
    | Invalid | OutOfFuel | Throwing => trivial
    | _ => rw [execOne_call_eq] at h; split at h <;> cases h
  | none =>
    rw [execOne_call_eq, run]
    simp only [imported]
    cases found : m.funcs[id - m.imports.length]? with
    | none => trivial
    | some f =>
      have body := one.program (st := st) (s := f.toLocals (s.values.take f.numParams).reverse) (rest := [])
        (frames := .call f.results.length (s.values.drop f.numParams) s rest :: frames)
        (emitted f (List.mem_of_getElem? found))
      rw [List.append_nil] at body
      have done := (body.after (finiteReaches_of_step (.enterCall imported found))).call
      dsimp only
      cases h : exec fuel m st (f.toLocals (s.values.take f.numParams).reverse) f.body env <;>
        rw [h] at done <;> first | exact done | exact done.elim | trivial

theorem one_succ {fuel : Nat} (emitted : Emitted m) (one : One m env fuel) : One m env (fuel + 1) where
  again ok := again_succ one ok
  step {d i st s rest frames} ok := by
    by_cases ord : ordinary i = true
    · exact one_ordinary ord
    unfold fitsOne at ok
    split at ok
    · rename_i p r body
      rw [execOne_block_eq]
      have body := one.program (st := st) (s := s) (rest := [])
        (frames := .label r (s.values.drop p) rest :: frames) ok
      rw [List.append_nil] at body
      exact (body.after (finiteReaches_of_step .enterBlock)).label
    · exact (again_succ one ok).after (finiteReaches_of_step .enterLoop)
    · rw [Bool.and_eq_true] at ok; exact step_iff one ok.1 ok.2
    · rw [execOne_br_eq]; exact ⟨by simpa using ok, finiteReaches_of_step .beginBreak⟩
    · exact step_call emitted one
    · rw [execOne_ret_eq]; exact finiteReaches_of_step .beginReturn
    · exact absurd ok ord

theorem one (emitted : Emitted m) : ∀ fuel, One m env fuel
  | 0 => one_zero
  | n + 1 => one_succ emitted (one emitted n)

/-- A call that returns is a path of steps to the state after the call. -/
theorem run_steps {fuel id : Nat} {st st' : Store α} {s : Locals} {vs : List Value} {rest : Program}
    {frames : List StructuredWasmFrame} (emitted : Emitted m)
    (runs : run fuel m id st s.values env = .Success vs st') :
    FiniteReaches (StructuredWasmStep m env) ⟨st, .running s (.call id :: rest), frames⟩
      ⟨st', .running { s with values := vs } rest, frames⟩ := by
  have h := step_call (d := 0) (rest := rest) (frames := frames) (id := id) (st := st) (s := s)
    emitted (one (env := env) emitted fuel)
  rw [execOne_call_eq, runs] at h
  exact h

/-- A call that traps is a path of steps to the instruction that traps. -/
theorem run_traps {fuel id : Nat} {st st' : Store α} {s : Locals} {msg : String} {rest : Program}
    {frames : List StructuredWasmFrame} (emitted : Emitted m)
    (runs : run fuel m id st s.values env = .Trap st' msg) :
    ∃ last, FiniteReaches (StructuredWasmStep m env) ⟨st, .running s (.call id :: rest), frames⟩ last ∧
      Traps m env last st' msg := by
  have h := step_call (d := 0) (rest := rest) (frames := frames) (id := id) (st := st) (s := s)
    emitted (one (env := env) emitted fuel)
  rw [execOne_call_eq, runs] at h
  exact h

/-! ## The adapter produces emitted code -/

theorem fits_append {d : Nat} {p q : Program} (left : fits d p = true) (right : fits d q = true) :
    fits d (p ++ q) = true := by
  induction p with
  | nil => exact right
  | cons i p ih =>
    simp only [fits, Bool.and_eq_true, List.cons_append] at left ⊢
    exact ⟨left.1, ih left.2⟩

theorem findLabel_lt {labels : LabelContext} {label : Lean.FVarId} {n : Nat}
    (found : findLabel? labels label = some n) : n < labels.length := by
  induction labels generalizing n with
  | nil => cases found
  | cons l labels ih =>
    have next : ∀ {n}, (findLabel? labels label).map (· + 1) = some n → n < (l :: labels).length := by
      intro n h
      obtain ⟨k, eq, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih eq
      simp only [List.length_cons]; omega
    cases l with
    | none => exact next found
    | some c =>
      rw [findLabel?] at found
      split at found
      · cases found; exact Nat.succ_pos _
      · exact next found

mutual
theorem instruction_fits (module : Fir.Wasm.Module) (function : Fir.Wasm.Function) (labels : LabelContext)
    (source : Fir.Wasm.Instruction) {target : Instruction}
    (adapted : FirTalos.instruction module function labels source = .ok target) :
    fitsOne labels.length target = true := by
  cases source
  case block label body =>
    simp only [FirTalos.instruction] at adapted
    cases eq : FirTalos.instructions module function (some label :: labels) body with
    | error => simp [eq, Functor.map, Except.map] at adapted
    | ok p =>
      simp [eq, Functor.map, Except.map] at adapted
      subst target
      exact instructions_fit module function (some label :: labels) body eq
  case loop label body =>
    simp only [FirTalos.instruction] at adapted
    cases eq : FirTalos.instructions module function (some label :: labels) body with
    | error => simp [eq, Functor.map, Except.map] at adapted
    | ok p =>
      simp [eq, Functor.map, Except.map] at adapted
      subst target
      exact instructions_fit module function (some label :: labels) body eq
  case ifElse yes no =>
    simp only [FirTalos.instruction] at adapted
    cases eqYes : FirTalos.instructions module function (none :: labels) yes with
    | error => simp [eqYes, Bind.bind, Except.bind] at adapted
    | ok p =>
      cases eqNo : FirTalos.instructions module function (none :: labels) no with
      | error => simp [eqYes, eqNo, Bind.bind, Except.bind, Functor.map, Except.map] at adapted
      | ok q =>
        simp [eqYes, eqNo, Bind.bind, Except.bind, Pure.pure, Except.pure] at adapted
        subst target
        simp only [fitsOne, Bool.and_eq_true]
        exact ⟨instructions_fit module function (none :: labels) yes eqYes,
          instructions_fit module function (none :: labels) no eqNo⟩
  case br label =>
    simp only [FirTalos.instruction] at adapted
    cases found : findLabel? labels label with
    | none => simp [found, Bind.bind, Except.bind] at adapted
    | some n =>
      simp [found, Pure.pure, Except.pure] at adapted
      subst target
      simpa [fitsOne] using findLabel_lt found
  case localGet x =>
    simp only [FirTalos.instruction] at adapted
    cases found : findFVar? (function.params.toList ++ function.locals.toList) x <;>
      simp [found, Bind.bind, Except.bind, Pure.pure, Except.pure] at adapted
    subst target; rfl
  case localGetObject x =>
    simp only [FirTalos.instruction] at adapted
    cases found : findFVar? (function.params.toList ++ function.locals.toList) x <;>
      simp [found, Bind.bind, Except.bind, Pure.pure, Except.pure] at adapted
    subst target; rfl
  case localSet x =>
    simp only [FirTalos.instruction] at adapted
    cases found : findFVar? (function.params.toList ++ function.locals.toList) x <;>
      simp [found, Bind.bind, Except.bind, Pure.pure, Except.pure] at adapted
    subst target; rfl
  case call callee =>
    simp only [FirTalos.instruction] at adapted
    cases found : callIndex? module callee <;>
      simp [found, Bind.bind, Except.bind, Pure.pure, Except.pure] at adapted
    subst target; rfl
  all_goals
    simp only [FirTalos.instruction, Pure.pure, Except.pure, Except.ok.injEq] at adapted
    subst target
    rfl
termination_by sizeOf source

theorem instructions_fit (module : Fir.Wasm.Module) (function : Fir.Wasm.Function) (labels : LabelContext)
    (body : List Fir.Wasm.Instruction) {target : Program}
    (adapted : FirTalos.instructions module function labels body = .ok target) :
    fits labels.length target = true := by
  cases body with
  | nil =>
    simp [FirTalos.instructions, Pure.pure, Except.pure] at adapted
    subst target; rfl
  | cons source rest =>
    simp only [FirTalos.instructions] at adapted
    cases first : FirTalos.instruction module function labels source with
    | error => simp [first, Bind.bind, Except.bind] at adapted
    | ok i =>
      cases later : FirTalos.instructions module function labels rest with
      | error => simp [first, later, Bind.bind, Except.bind, Functor.map, Except.map] at adapted
      | ok p =>
        simp [first, later, Bind.bind, Except.bind, Functor.map, Except.map, Pure.pure, Except.pure] at adapted
        subst target
        simp only [fits, Bool.and_eq_true]
        exact ⟨instruction_fits module function labels source first,
          instructions_fit module function labels rest later⟩
termination_by sizeOf body
end

theorem terminal_fits (module : Fir.Wasm.Module) (source : Fir.Wasm.Function) :
    fits 0 (functionTerminal module source) = true := by
  unfold functionTerminal
  dsimp only
  repeat' first
    | rfl
    | split

theorem function_fits {module : Fir.Wasm.Module} {source : Fir.Wasm.Function} {target : Wasm.Function}
    (adapted : FirTalos.function module source = .ok target) : fits 0 target.body = true := by
  unfold FirTalos.function at adapted
  cases eq : FirTalos.instructions module source [] source.body with
  | error => simp [eq, Bind.bind, Except.bind] at adapted
  | ok p =>
    simp [eq, Bind.bind, Except.bind, Pure.pure, Except.pure] at adapted
    subst target
    exact fits_append (instructions_fit module source [] source.body eq) (terminal_fits module source)

theorem functions_fit {module : Fir.Wasm.Module} {sources : List Fir.Wasm.Function} {targets : List Wasm.Function}
    (adapted : sources.mapM (FirTalos.function module) = .ok targets) : ∀ f ∈ targets, fits 0 f.body = true := by
  induction sources generalizing targets with
  | nil =>
    simp [Pure.pure, Except.pure] at adapted
    subst targets; simp
  | cons source sources ih =>
    simp only [List.mapM_cons] at adapted
    cases first : FirTalos.function module source with
    | error => simp [first, Bind.bind, Except.bind] at adapted
    | ok f =>
      cases later : sources.mapM (FirTalos.function module) with
      | error => simp [first, later, Bind.bind, Except.bind] at adapted
      | ok fs =>
        simp [first, later, Bind.bind, Except.bind, Pure.pure, Except.pure] at adapted
        subst targets
        exact List.forall_mem_cons.mpr ⟨function_fits first, ih later⟩

/-- Every module from the adapter is emitted code. -/
theorem adapt_emitted {source : Fir.Wasm.Module} {target : AdaptedModule}
    (adapted : FirTalos.adapt source = .ok target) : Emitted target.wasmModule := by
  rcases Correctness.adapt_preserves_module_layout adapted with ⟨functions, eq, layout⟩
  rw [layout]
  exact functions_fit eq

end FirTalos.ExecSteps
