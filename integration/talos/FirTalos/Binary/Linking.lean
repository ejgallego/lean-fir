module

public import FirTalos.Binary.Endless

/-!
# Linking

The ideal module calls its runtime operations as imports. The linked module is
closed: each such call is replaced by a list of instructions, and helper functions
are added. The list can store into scratch locals, which the linker puts behind
the locals of the calling function. The list therefore depends on this function.
`Operation` says that one list implements one operation. It mentions no program. Given that for every operation, each step of the ideal
module is a walk of the linked module, or the linked module runs out of memory
(`Linked.step`). `LinkedRuns` puts the walks together.

Open: that the output of `ResidentLinker` satisfies `Linked`, and the operations.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm FirTalos.Correctness FirTalos.Binary.Endless

variable {H V : Type}

/-- The number of parameters and locals of a function, and the number of scratch
locals that the linker puts behind them. -/
structure Shape where
  own : Nat
  extra : Nat

/-- Where the linker puts things. Functions go by their old index. -/
structure Table where
  /-- Code that replaces a call of an imported operation in one function. -/
  code : Nat → Nat → Program → Prop
  shape : Nat → Shape
  /-- The functions that the linker keeps. It drops those that nothing calls. -/
  kept : Nat → Prop
  /-- The new index of a function, by its old index. -/
  func : Nat → Nat
  global : Nat → Nat
  /-- The globals that the linker keeps. It drops the slots of constants that nothing uses. -/
  live : Nat → Prop := fun _ => True

/-- The linked function has the same locals and then the scratch locals. -/
structure More (z : Shape) (s t : Locals) : Prop where
  params : t.params = s.params
  locals : ∃ extra, extra.length = z.extra ∧ t.locals = s.locals ++ extra
  own : s.params.length + s.locals.length = z.own
  values : t.values = s.values

/-- Instructions that the linker keeps. -/
inductive Plain (T : Table) : Instruction → Instruction → Prop
  | localGet (i : Nat) : Plain T (.localGet i) (.localGet i)
  | localSet (i : Nat) : Plain T (.localSet i) (.localSet i)
  | globalGet (i : Nat) : T.live i → Plain T (.globalGet i) (.globalGet (T.global i))
  | globalSet (i : Nat) : T.live i → Plain T (.globalSet i) (.globalSet (T.global i))
  | const (n : UInt32) : Plain T (.const n) (.const n)
  | constI64 (n : UInt64) : Plain T (.constI64 n) (.constI64 n)
  | float64 (x : UInt64) : Plain T (.f64Const x) (.f64Const x)
  | reinterpret32 : Plain T .f32ReinterpretI32 .f32ReinterpretI32
  | eq : Plain T .eq .eq
  | eqI64 : Plain T .eqI64 .eqI64
  | unreachable : Plain T .unreachable .unreachable

/-- Code of the function `j` before and after the linker. -/
inductive Code (T : Table) (m : Module) (j : Nat) : Program → Program → Prop
  | nil : Code T m j [] []
  | plain {i i' : Instruction} {p q : Program} : Plain T i i' → Code T m j p q → Code T m j (i :: p) (i' :: q)
  | operation {k : Nat} {imp : ImportDecl} {c p q : Program} : m.imports[k]? = some imp →
      T.code j k c → Code T m j p q → Code T m j (.call k :: p) (c ++ q)
  | call {k : Nat} {p q : Program} : m.imports[k]? = none → T.kept k → Code T m j p q →
      Code T m j (.call k :: p) (.call (T.func k) :: q)
  | block {a r : Nat} {b c p q : Program} : Code T m j b c → Code T m j p q →
      Code T m j (.block a r b :: p) (.block a r c :: q)
  | loop {a r : Nat} {b c p q : Program} : Code T m j b c → Code T m j p q →
      Code T m j (.loop a r b :: p) (.loop a r c :: q)
  | iff {a r : Nat} {b c b' c' p q : Program} : Code T m j b c → Code T m j b' c' → Code T m j p q →
      Code T m j (.iff a r b b' :: p) (.iff a r c c' :: q)
  | br {k : Nat} {p q : Program} : Code T m j p q → Code T m j (.br k :: p) (.br k :: q)
  | ret {p q : Program} : Code T m j p q → Code T m j (.ret :: p) (.ret :: q)

/-- A function before and after the linker. -/
structure Func (T : Table) (m : Module) (j : Nat) (f g : Function) : Prop where
  params : g.params = f.params
  results : g.results = f.results
  locals : ∃ extra, extra.length = (T.shape j).extra ∧ g.locals = f.locals ++ extra
  own : f.params.length + f.locals.length = (T.shape j).own
  body : Code T m j f.body g.body

/-- The frames below code of the function `j`. -/
inductive Frames (T : Table) (m : Module) : Nat → List StructuredWasmFrame → List StructuredWasmFrame → Prop
  | nil {j : Nat} : Frames T m j [] []
  | label {j r : Nat} {below : List Value} {p q : Program} {fs gs : List StructuredWasmFrame} :
      Code T m j p q → Frames T m j fs gs → Frames T m j (.label r below p :: fs) (.label r below q :: gs)
  | loop {j a r : Nat} {below : List Value} {b c p q : Program} {fs gs : List StructuredWasmFrame} :
      Code T m j b c → Code T m j p q → Frames T m j fs gs →
      Frames T m j (.loop a r below b p :: fs) (.loop a r below c q :: gs)
  | call {i j r : Nat} {below : List Value} {s t : Locals} {p q : Program} {fs gs : List StructuredWasmFrame} :
      More (T.shape j) s t → Code T m j p q → Frames T m j fs gs →
      Frames T m i (.call r below s p :: fs) (.call r below t q :: gs)

theorem Frames.depth {T : Table} {m : Module} {j : Nat} {fs gs : List StructuredWasmFrame} (h : Frames T m j fs gs) :
    callDepth fs = callDepth gs := by
  induction h <;> simp_all [callDepth]

inductive Control (T : Table) (m : Module) (j : Nat) : StructuredWasmControl → StructuredWasmControl → Prop
  | running {s t : Locals} {p q : Program} : More (T.shape j) s t → Code T m j p q → Control T m j (.running s p) (.running t q)
  | breaking {k : Nat} {s t : Locals} : More (T.shape j) s t → Control T m j (.breaking k s) (.breaking k t)
  | returning {vs : List Value} : Control T m j (.returning vs) (.returning vs)
  | halted {vs : List Value} : Control T m j (.halted vs) (.halted vs)

/-- `R` relates the store of the ideal module, with its host, to the memory of
the linked module. -/
structure Related (T : Table) (m : Module) (R : Store H → Store Unit → Prop)
    (a : StructuredWasmState H) (b : StructuredWasmState Unit) : Prop where
  store : R a.store b.store
  code : ∃ j, Control T m j a.control b.control ∧ Frames T m j a.frames b.frames

/-- At least one step. The states in between are first `old` and then `new`. -/
inductive Walk (m : Module) (new : StructuredWasmState Unit → Prop) :
    (StructuredWasmState Unit → Prop) → StructuredWasmState Unit → StructuredWasmState Unit → Prop
  | one {old : StructuredWasmState Unit → Prop} {a b : StructuredWasmState Unit} :
      StructuredWasmStep m {} a b → Walk m new old a b
  | before {old : StructuredWasmState Unit → Prop} {a b c : StructuredWasmState Unit} :
      StructuredWasmStep m {} a b → old b → Walk m new old b c → Walk m new old a c
  | after {old : StructuredWasmState Unit → Prop} {a b c : StructuredWasmState Unit} :
      StructuredWasmStep m {} a b → new b → Walk m new new b c → Walk m new old a c

/-- Code runs in a call below `depth`, or its memory shows the same as `st`. A
run that never comes back can be seen in the middle of an operation, but only at
the depth of its caller. -/
def Quiet {V : Type} (view : Store Unit → V) (depth : Nat) (st : Store Unit)
    (s : StructuredWasmState Unit) : Prop :=
  depth < callDepth s.frames ∨ view s.store = view st

/-- The linked code traps for lack of memory: `full` holds of the memory at the
trap, and it shows the same as `before`. -/
def Exhausts (n : Module) (view : Store Unit → V) (full : Store Unit → Prop) (before : Store Unit)
    (b : StructuredWasmState Unit) : Prop :=
  ∃ last st msg, FiniteReaches (StructuredWasmStep n {}) b last ∧ ExecSteps.Traps n {} last st msg ∧
    full st ∧ view st = view before

/-- `code` implements the imported operation `k` in functions of shape `z`. The linked module can run out
of memory first, since it also holds the panic report. It must run out when the ideal
operation does: `ends` says that the ideal trap is for lack of memory. -/
structure Operation (m n : Module) (env : HostEnv H) (R : Store H → Store Unit → Prop)
    (view : Store Unit → V) (full : Store Unit → Prop) (ends : Store H → Prop) (z : Shape) (k : Nat)
    (code : Program) : Prop where
  returns : ∀ {a a' : Store H} {b : Store Unit} {s s' t : Locals} {fuel : Nat}, R a b → More z s t →
    execOne fuel m a s (.call k) env = .Fallthrough a' s' →
    (∃ b' t', R a' b' ∧ More z s' t' ∧ ∀ rest frames,
      Walk n (Quiet view (callDepth frames) b') (Quiet view (callDepth frames) b) ⟨b, .running t (code ++ rest), frames⟩
        ⟨b', .running t' rest, frames⟩) ∨
    ∀ rest frames, Exhausts n view full b ⟨b, .running t (code ++ rest), frames⟩
  traps : ∀ {a a' : Store H} {b : Store Unit} {s t : Locals} {fuel : Nat} {msg : String}, R a b → More z s t →
    execOne fuel m a s (.call k) env = .Trap a' msg → ends a' →
    ∀ rest frames, Exhausts n view full b ⟨b, .running t (code ++ rest), frames⟩

/-- Everything that the linking theorem needs. -/
structure Linked (T : Table) (m n : Module) (env : HostEnv H) (R : Store H → Store Unit → Prop)
    (view : Store Unit → V) (full : Store Unit → Prop) (ends : Store H → Prop) : Prop where
  closed : n.imports = []
  funcs : ∀ k f, T.kept k → m.imports[k]? = none → m.funcs[k - m.imports.length]? = some f →
    ∃ g, n.funcs[T.func k]? = some g ∧ Func T m k f g
  operations : ∀ j k imp c, T.code j k c → m.imports[k]? = some imp → Operation m n env R view full ends (T.shape j) k c
  globalGet : ∀ {a b} (i : Nat) (v : Value), T.live i → R a b → a.globals.globals[i]? = some v →
    b.globals.globals[T.global i]? = some v
  globalSet : ∀ {a b} (i : Nat) (v : Value) {old}, T.live i → R a b → a.globals.globals[i]? = some old →
    R { a with globals := { globals := a.globals.globals.set i v } }
      { b with globals := { globals := b.globals.globals.set (T.global i) v } }

variable {T : Table} {m n : Module} {env : HostEnv H} {R : Store H → Store Unit → Prop}
  {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store H → Prop}

/-- A call of a function of the module finds its arguments on the stack. This
holds in runs of a valid module. -/
def Supplied (m : Module) (a : StructuredWasmState H) : Prop :=
  ∀ s k rest f, a.control = .running s (.call k :: rest) → m.imports[k]? = none →
    m.funcs[k - m.imports.length]? = some f → f.numParams ≤ s.values.length

theorem More.get {z : Shape} {s t : Locals} {i : Nat} {v : Value} (h : More z s t) (found : s.get i = some v) :
    t.get i = some v := by
  obtain ⟨ps, ls, vs⟩ := s
  obtain ⟨ps', ls', vs'⟩ := t
  obtain ⟨p, ⟨extra, _, l⟩, _, w⟩ := h
  dsimp only at p l w; subst p l w
  simp only [Locals.get, List.length_append] at found ⊢
  split at found
  · next low => rw [ite_eq_left low]; exact found
  · next low =>
    rw [ite_eq_right low]
    split at found
    · next mid => rw [ite_eq_left (by omega), List.getElem?_append_left (by omega)]; exact found
    · cases found

theorem More.set {z : Shape} {s t s' : Locals} {i : Nat} {v : Value} (h : More z s t) (done : s.set? i v = some s') :
    ∃ t', t.set? i v = some t' ∧ More z s' t' := by
  obtain ⟨ps, ls, vs⟩ := s
  obtain ⟨ps', ls', vs'⟩ := t
  obtain ⟨p, ⟨extra, len, l⟩, own, w⟩ := h
  dsimp only at p l w own; subst p l w
  simp only [Locals.set?, List.length_append] at done ⊢
  split at done
  · next low =>
    cases done
    exact ⟨_, ite_eq_left low, rfl, ⟨extra, len, rfl⟩, by dsimp only; rw [List.length_set]; exact own, rfl⟩
  · next low =>
    rw [ite_eq_right low]
    split at done
    · next mid =>
      cases done
      refine ⟨_, ite_eq_left (by omega), rfl, ⟨extra, len, ?_⟩, by dsimp only; rw [List.length_set]; exact own, rfl⟩
      exact List.set_append_left _ _ (by omega)
    · cases done

theorem More.withValues {z : Shape} {s t : Locals} (h : More z s t) (vs : List Value) :
    More z { s with values := vs } { t with values := vs } := ⟨h.1, h.2, h.3, rfl⟩

theorem More.leave {z : Shape} {s t : Locals} (h : More z s t) (r : Nat) (below : List Value) :
    More z { s with values := s.values.take r ++ below } { t with values := t.values.take r ++ below } :=
  ⟨h.1, h.2, h.3, by rw [h.4]⟩

/-- A kept instruction does the same in the linked module. -/
theorem Linked.plain (L : Linked T m n env R view full ends) {i j : Instruction} (kept : Plain T i j) {fuel : Nat}
    {z : Shape} {a a' : Store H} {b : Store Unit} {s s' t : Locals} (stores : R a b) (locals : More z s t)
    (done : execOne fuel m a s i env = .Fallthrough a' s') :
    ∃ b' t', execOne 1 n b t j {} = .Fallthrough b' t' ∧ R a' b' ∧ More z s' t' := by
  have vals := locals.4
  cases fuel with
  | zero => rw [execOne.eq_def] at done; cases done
  | succ fuel =>
  rw [execOne.eq_def] at done ⊢
  cases kept with
  | localGet i =>
    dsimp only at done ⊢
    split at done
    · next v found => cases done; rw [locals.get found, vals]; exact ⟨_, _, rfl, stores, locals.withValues _⟩
    · cases done
  | localSet i =>
    dsimp only at done ⊢
    rw [vals]
    split at done
    · next v vs shape =>
      split at done
      · next s₁ set =>
        cases done
        obtain ⟨t₁, set', more⟩ := locals.set set
        rw [set']; exact ⟨_, _, rfl, stores, more.withValues _⟩
      · cases done
    · cases done
  | globalGet i alive =>
    dsimp only at done ⊢
    split at done
    · next v found =>
      cases done
      rw [L.globalGet i v alive stores found, vals]
      exact ⟨_, _, rfl, stores, locals.withValues _⟩
    · cases done
  | globalSet i alive =>
    dsimp only at done ⊢
    rw [vals]
    split at done
    · next v vs shape =>
      split at done
      · next old found =>
        cases done
        rw [L.globalGet i old alive stores found]
        exact ⟨_, _, rfl, L.globalSet i v alive stores found, locals.withValues _⟩
      · cases done
    · cases done
  | const | constI64 | float64 => cases done; exact ⟨_, _, rfl, stores, by rw [vals]; exact locals.withValues _⟩
  | eq | eqI64 | reinterpret32 =>
    dsimp only at done ⊢
    rw [vals]
    split at done
    · next shape => cases done; exact ⟨_, _, rfl, stores, locals.withValues _⟩
    · cases done
  | unreachable => cases done

theorem Plain.atomic {i j : Instruction} (h : Plain T i j) : IsEmittedAtomicInstruction j := by
  cases h <;> trivial

/-- Each step of the ideal module is a walk of the linked module, or the linked
module runs out of memory. -/
theorem Linked.step (L : Linked T m n env R view full ends) {a a' : StructuredWasmState H} {b : StructuredWasmState Unit}
    (rel : Related T m R a b) (enough : Supplied m a)
    (s : StructuredWasmStep m env a a') :
    (∃ b', Related T m R a' b' ∧ Walk n (Quiet view (callDepth b'.frames) b'.store) (Quiet view (callDepth b'.frames) b.store) b b') ∨
      Exhausts n view full b.store b := by
  obtain ⟨st, control, frames⟩ := b
  obtain ⟨stores, j, ctl, frs⟩ := rel
  dsimp only at stores ctl frs
  cases s with
  | atomic atom done =>
    cases ctl with
    | running locals code =>
      cases code with
      | plain kept code =>
        obtain ⟨b', t', done', stores', locals'⟩ := L.plain kept stores locals done
        exact .inl ⟨⟨b', .running t' _, frames⟩, ⟨stores', _, .running locals' code, frs⟩, .one (.atomic kept.atomic done')⟩
      | _ => exact atom.elim
  | importedCall imported done =>
    cases ctl with
    | running locals code =>
      cases code with
      | operation imported' used code =>
        rcases (L.operations _ _ _ _ used imported').returns stores locals done with ⟨b', t', stores', locals', walk⟩ | out
        case inr => exact .inr (out _ _)
        exact .inl ⟨⟨b', .running t' _, frames⟩, ⟨stores', _, .running locals' code, frs⟩, walk _ _⟩
      | call local_ => rw [imported] at local_; cases local_
      | plain kept => cases kept
  | enterCall notImport found =>
    cases ctl with
    | running locals code =>
      cases code with
      | operation imported => rw [notImport] at imported; cases imported
      | call _ kept code =>
        obtain ⟨g, found', fn⟩ := L.funcs _ _ kept notImport found
        have many := enough _ _ _ _ rfl notImport found
        have count : g.numParams = _ := congrArg List.length fn.params
        refine .inl ⟨_, ⟨stores, _, .running ⟨?_, ?_, ?_, ?_⟩ fn.body, ?_⟩,
          .one (.enterCall (by rw [L.closed]; rfl) (by rw [L.closed]; exact found'))⟩
        · simp only [Function.toLocals]; rw [count, locals.4]; rfl
        · obtain ⟨extra, len, eq⟩ := fn.locals
          exact ⟨extra.map ValueType.zero, by rw [List.length_map]; exact len, by simp only [Function.toLocals, eq, List.map_append]⟩
        · rw [← fn.own]
          simp only [Function.toLocals, List.length_reverse, List.length_take, List.length_map, Nat.min_eq_left many]; rfl
        · rfl
        · rw [count, locals.4, fn.results]
          exact .call locals code frs
      | plain kept => cases kept
  | enterBlock =>
    cases ctl with
    | running locals code =>
      cases code with
      | block body code => exact .inl ⟨_, ⟨stores, _, .running locals body, by rw [← locals.4]; exact .label code frs⟩, .one .enterBlock⟩
      | plain kept => cases kept
  | enterLoop =>
    cases ctl with
    | running locals code =>
      cases code with
      | loop body code => exact .inl ⟨_, ⟨stores, _, .running locals body, by rw [← locals.4]; exact .loop body code frs⟩, .one .enterLoop⟩
      | plain kept => cases kept
  | enterIffThen nonzero =>
    cases ctl with
    | @running _ t _ _ locals code =>
      cases code with
      | iff yes no code =>
        obtain ⟨ps, ls, vs⟩ := t
        obtain ⟨p, l, o, v⟩ := locals
        dsimp only at p l o v; subst v
        refine .inl ⟨_, ⟨stores, _, ?_, .label code frs⟩, .one (.enterIffThen (locals := ⟨ps, ls, []⟩) nonzero)⟩
        exact .running ⟨p, l, o, rfl⟩ yes
      | plain kept => cases kept
  | enterIffElse =>
    cases ctl with
    | @running _ t _ _ locals code =>
      cases code with
      | iff yes no code =>
        obtain ⟨ps, ls, vs⟩ := t
        obtain ⟨p, l, o, v⟩ := locals
        dsimp only at p l o v; subst v
        refine .inl ⟨_, ⟨stores, _, ?_, .label code frs⟩, .one (.enterIffElse (locals := ⟨ps, ls, []⟩))⟩
        exact .running ⟨p, l, o, rfl⟩ no
      | plain kept => cases kept
  | leaveLabel =>
    cases ctl with
    | running locals code => cases code; cases frs with
      | label code frs => exact .inl ⟨_, ⟨stores, _, .running (locals.leave _ _) code, frs⟩, .one .leaveLabel⟩
  | leaveLoop =>
    cases ctl with
    | running locals code => cases code; cases frs with
      | loop _ code frs => exact .inl ⟨_, ⟨stores, _, .running (locals.leave _ _) code, frs⟩, .one .leaveLoop⟩
  | haltFallthrough =>
    cases ctl with
    | running locals code => cases code; cases frs; exact .inl ⟨_, ⟨stores, j, by rw [← locals.4]; exact .halted, .nil⟩, .one .haltFallthrough⟩
  | haltReturn => cases ctl; cases frs; exact .inl ⟨_, ⟨stores, j, .halted, .nil⟩, .one .haltReturn⟩
  | leaveCall =>
    cases ctl with
    | running locals code =>
      cases code
      cases frs with
      | call saved code frs =>
        exact .inl ⟨_, ⟨stores, _, .running (by rw [locals.4]; exact saved.withValues _) code, frs⟩, .one .leaveCall⟩
  | beginBreak =>
    cases ctl with
    | running locals code =>
      cases code with
      | br code => exact .inl ⟨_, ⟨stores, _, .breaking locals, frs⟩, .one .beginBreak⟩
      | plain kept => cases kept
  | breakLabelZero =>
    cases ctl with
    | breaking locals =>
      cases frs with
      | label code frs =>
        exact .inl ⟨_, ⟨stores, _, .running (locals.leave _ _) code, frs⟩, .one .breakLabelZero⟩
  | breakLabelSucc =>
    cases ctl with
    | breaking locals => cases frs with
      | label _ frs => exact .inl ⟨_, ⟨stores, _, .breaking locals, frs⟩, .one .breakLabelSucc⟩
  | breakLoopZero =>
    cases ctl with
    | breaking locals =>
      cases frs with
      | loop body code frs =>
        exact .inl ⟨_, ⟨stores, _, .running (locals.leave _ _) body, .loop body code frs⟩,
          .one .breakLoopZero⟩
  | breakLoopSucc =>
    cases ctl with
    | breaking locals => cases frs with
      | loop _ _ frs => exact .inl ⟨_, ⟨stores, _, .breaking locals, frs⟩, .one .breakLoopSucc⟩
  | beginReturn =>
    cases ctl with
    | running locals code =>
      cases code with
      | ret code => exact .inl ⟨_, ⟨stores, _, by rw [← locals.4]; exact .returning, frs⟩, .one .beginReturn⟩
      | plain kept => cases kept
  | returnLabel =>
    cases ctl; cases frs with
    | label _ frs => exact .inl ⟨_, ⟨stores, _, .returning, frs⟩, .one .returnLabel⟩
  | returnLoop =>
    cases ctl; cases frs with
    | loop _ _ frs => exact .inl ⟨_, ⟨stores, _, .returning, frs⟩, .one .returnLoop⟩
  | returnCall =>
    cases ctl; cases frs with
    | call saved code frs => exact .inl ⟨_, ⟨stores, _, .running (saved.withValues _) code, frs⟩, .one .returnCall⟩

/-- If the ideal module runs out of memory, so does the linked module. -/
theorem Linked.trap (L : Linked T m n env R view full ends) {a : StructuredWasmState H}
    {b : StructuredWasmState Unit} (rel : Related T m R a b) {fuel k : Nat} {imp : ImportDecl} {s : Locals}
    {rest : Program} {st : Store H} {msg : String} (at_ : a.control = .running s (.call k :: rest))
    (imported : m.imports[k]? = some imp) (trap : execOne fuel m a.store s (.call k) env = .Trap st msg)
    (out : ends st) : Exhausts n view full b.store b := by
  obtain ⟨sb, control, frames⟩ := b
  obtain ⟨stores, j, ctl, frs⟩ := rel
  rw [at_] at ctl
  cases ctl with
  | running locals code =>
    cases code with
    | operation imported' used code => exact (L.operations _ _ _ _ used imported').traps stores locals trap out _ _
    | call local_ => rw [imported] at local_; cases local_
    | plain kept => cases kept

end FirTalos.Linking
