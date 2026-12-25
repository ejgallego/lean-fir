import FirTalos.Binary.Endless

/-!
# Linking

The ideal module calls its runtime operations as imports. The linked module is
closed: each such call is replaced by a fixed list of instructions, and helper
functions are added. `Operation` says that one list implements one operation. It
mentions no program. Given that for every operation, each step of the ideal
module is a walk of the linked module, or the linked module runs out of memory
(`Linked.step`). `LinkedRuns` puts the walks together.

Open: that the output of `ResidentLinker` satisfies `Linked`, and the operations.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm FirTalos.Correctness FirTalos.Binary.Endless

variable {H V : Type}

/-- Where the linker puts things. -/
structure Table where
  /-- The code that replaces a call of an imported operation. -/
  code : Nat → Program
  /-- The new index of a function, by its old index. -/
  func : Nat → Nat
  global : Nat → Nat

/-- The linked function has the same locals and then more. -/
def More (s t : Locals) : Prop :=
  t.params = s.params ∧ (∃ extra, t.locals = s.locals ++ extra) ∧ t.values = s.values

/-- Instructions that the linker keeps. -/
inductive Plain (T : Table) : Instruction → Instruction → Prop
  | localGet (i : Nat) : Plain T (.localGet i) (.localGet i)
  | localSet (i : Nat) : Plain T (.localSet i) (.localSet i)
  | globalGet (i : Nat) : Plain T (.globalGet i) (.globalGet (T.global i))
  | globalSet (i : Nat) : Plain T (.globalSet i) (.globalSet (T.global i))
  | const (n : UInt32) : Plain T (.const n) (.const n)
  | constI64 (n : UInt64) : Plain T (.constI64 n) (.constI64 n)
  | eq : Plain T .eq .eq
  | eqI64 : Plain T .eqI64 .eqI64
  | unreachable : Plain T .unreachable .unreachable

/-- Code before and after the linker. -/
inductive Code (T : Table) (m : Module) : Program → Program → Prop
  | nil : Code T m [] []
  | plain {i j : Instruction} {p q : Program} : Plain T i j → Code T m p q → Code T m (i :: p) (j :: q)
  | operation {k : Nat} {imp : ImportDecl} {p q : Program} : m.imports[k]? = some imp →
      Code T m p q → Code T m (.call k :: p) (T.code k ++ q)
  | call {k : Nat} {p q : Program} : m.imports[k]? = none → Code T m p q →
      Code T m (.call k :: p) (.call (T.func k) :: q)
  | block {a r : Nat} {b c p q : Program} : Code T m b c → Code T m p q →
      Code T m (.block a r b :: p) (.block a r c :: q)
  | loop {a r : Nat} {b c p q : Program} : Code T m b c → Code T m p q →
      Code T m (.loop a r b :: p) (.loop a r c :: q)
  | iff {a r : Nat} {b c b' c' p q : Program} : Code T m b c → Code T m b' c' → Code T m p q →
      Code T m (.iff a r b b' :: p) (.iff a r c c' :: q)
  | br {k : Nat} {p q : Program} : Code T m p q → Code T m (.br k :: p) (.br k :: q)
  | ret {p q : Program} : Code T m p q → Code T m (.ret :: p) (.ret :: q)

/-- A function before and after the linker. -/
structure Func (T : Table) (m : Module) (f g : Function) : Prop where
  params : g.params = f.params
  results : g.results = f.results
  locals : ∃ extra, g.locals = f.locals ++ extra
  body : Code T m f.body g.body

inductive Frames (T : Table) (m : Module) : List StructuredWasmFrame → List StructuredWasmFrame → Prop
  | nil : Frames T m [] []
  | label {r : Nat} {below : List Value} {p q : Program} {fs gs : List StructuredWasmFrame} :
      Code T m p q → Frames T m fs gs → Frames T m (.label r below p :: fs) (.label r below q :: gs)
  | loop {a r : Nat} {below : List Value} {b c p q : Program} {fs gs : List StructuredWasmFrame} :
      Code T m b c → Code T m p q → Frames T m fs gs →
      Frames T m (.loop a r below b p :: fs) (.loop a r below c q :: gs)
  | call {r : Nat} {below : List Value} {s t : Locals} {p q : Program} {fs gs : List StructuredWasmFrame} :
      More s t → Code T m p q → Frames T m fs gs →
      Frames T m (.call r below s p :: fs) (.call r below t q :: gs)

theorem Frames.depth {T : Table} {m : Module} {fs gs : List StructuredWasmFrame} (h : Frames T m fs gs) :
    callDepth fs = callDepth gs := by
  induction h <;> simp_all [callDepth]

inductive Control (T : Table) (m : Module) : StructuredWasmControl → StructuredWasmControl → Prop
  | running {s t : Locals} {p q : Program} : More s t → Code T m p q → Control T m (.running s p) (.running t q)
  | breaking {k : Nat} {s t : Locals} : More s t → Control T m (.breaking k s) (.breaking k t)
  | returning {vs : List Value} : Control T m (.returning vs) (.returning vs)
  | halted {vs : List Value} : Control T m (.halted vs) (.halted vs)

/-- `R` relates the store of the ideal module, with its host, to the memory of
the linked module. -/
structure Related (T : Table) (m : Module) (R : Store H → Store Unit → Prop)
    (a : StructuredWasmState H) (b : StructuredWasmState Unit) : Prop where
  store : R a.store b.store
  control : Control T m a.control b.control
  frames : Frames T m a.frames b.frames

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

/-- `code` implements the imported operation `k`. The linked module can run out
of memory first, since it also holds the panic report. It must run out when the ideal
operation does: `ends` says that the ideal trap is for lack of memory. -/
structure Operation (m n : Module) (env : HostEnv H) (R : Store H → Store Unit → Prop)
    (view : Store Unit → V) (full : Store Unit → Prop) (ends : Store H → Prop) (k : Nat)
    (code : Program) : Prop where
  returns : ∀ {a a' : Store H} {b : Store Unit} {s s' t : Locals} {fuel : Nat}, R a b → More s t →
    execOne fuel m a s (.call k) env = .Fallthrough a' s' →
    (∃ b' t', R a' b' ∧ More s' t' ∧ ∀ rest frames,
      Walk n (Quiet view (callDepth frames) b') (Quiet view (callDepth frames) b) ⟨b, .running t (code ++ rest), frames⟩
        ⟨b', .running t' rest, frames⟩) ∨
    ∀ rest frames, Exhausts n view full b ⟨b, .running t (code ++ rest), frames⟩
  traps : ∀ {a a' : Store H} {b : Store Unit} {s t : Locals} {fuel : Nat} {msg : String}, R a b → More s t →
    execOne fuel m a s (.call k) env = .Trap a' msg → ends a' →
    ∀ rest frames, Exhausts n view full b ⟨b, .running t (code ++ rest), frames⟩

/-- Everything that the linking theorem needs. -/
structure Linked (T : Table) (m n : Module) (env : HostEnv H) (R : Store H → Store Unit → Prop)
    (view : Store Unit → V) (full : Store Unit → Prop) (ends : Store H → Prop) : Prop where
  closed : n.imports = []
  funcs : ∀ k f, m.imports[k]? = none → m.funcs[k - m.imports.length]? = some f →
    ∃ g, n.funcs[T.func k]? = some g ∧ Func T m f g
  operations : ∀ k imp, m.imports[k]? = some imp → Operation m n env R view full ends k (T.code k)
  globalGet : ∀ {a b} (i : Nat) (v : Value), R a b → a.globals.globals[i]? = some v →
    b.globals.globals[T.global i]? = some v
  globalSet : ∀ {a b} (i : Nat) (v : Value), R a b →
    R { a with globals := { globals := a.globals.globals.set i v } }
      { b with globals := { globals := b.globals.globals.set (T.global i) v } }

variable {T : Table} {m n : Module} {env : HostEnv H} {R : Store H → Store Unit → Prop}
  {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store H → Prop}

theorem More.get {s t : Locals} {i : Nat} {v : Value} (h : More s t) (found : s.get i = some v) :
    t.get i = some v := by
  obtain ⟨ps, ls, vs⟩ := s
  obtain ⟨ps', ls', vs'⟩ := t
  obtain ⟨p, ⟨extra, l⟩, w⟩ := h
  dsimp only at p l w; subst p l w
  simp only [Locals.get, List.length_append] at found ⊢
  split at found
  · next low => rw [ite_eq_left low]; exact found
  · next low =>
    rw [ite_eq_right low]
    split at found
    · next mid => rw [ite_eq_left (by omega), List.getElem?_append_left (by omega)]; exact found
    · cases found

theorem More.set {s t s' : Locals} {i : Nat} {v : Value} (h : More s t) (done : s.set? i v = some s') :
    ∃ t', t.set? i v = some t' ∧ More s' t' := by
  obtain ⟨ps, ls, vs⟩ := s
  obtain ⟨ps', ls', vs'⟩ := t
  obtain ⟨p, ⟨extra, l⟩, w⟩ := h
  dsimp only at p l w; subst p l w
  simp only [Locals.set?, List.length_append] at done ⊢
  split at done
  · next low => cases done; exact ⟨_, ite_eq_left low, rfl, ⟨extra, rfl⟩, rfl⟩
  · next low =>
    rw [ite_eq_right low]
    split at done
    · next mid =>
      cases done
      refine ⟨_, ite_eq_left (by omega), rfl, ⟨extra, ?_⟩, rfl⟩
      exact List.set_append_left _ _ (by omega)
    · cases done

theorem More.values {s t : Locals} (h : More s t) (vs : List Value) :
    More { s with values := vs } { t with values := vs } := ⟨h.1, h.2.1, rfl⟩

theorem More.leave {s t : Locals} (h : More s t) (r : Nat) (below : List Value) :
    More { s with values := s.values.take r ++ below } { t with values := t.values.take r ++ below } :=
  ⟨h.1, h.2.1, by rw [h.2.2]⟩

/-- A kept instruction does the same in the linked module. -/
theorem Linked.plain (L : Linked T m n env R view full ends) {i j : Instruction} (kept : Plain T i j) {fuel : Nat}
    {a a' : Store H} {b : Store Unit} {s s' t : Locals} (stores : R a b) (locals : More s t)
    (done : execOne fuel m a s i env = .Fallthrough a' s') :
    ∃ b' t', execOne 1 n b t j {} = .Fallthrough b' t' ∧ R a' b' ∧ More s' t' := by
  have vals := locals.2.2
  cases fuel with
  | zero => rw [execOne.eq_def] at done; cases done
  | succ fuel =>
  rw [execOne.eq_def] at done ⊢
  cases kept with
  | localGet i =>
    dsimp only at done ⊢
    split at done
    · next v found => cases done; rw [locals.get found, vals]; exact ⟨_, _, rfl, stores, locals.values _⟩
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
        rw [set']; exact ⟨_, _, rfl, stores, more.values _⟩
      · cases done
    · cases done
  | globalGet i =>
    dsimp only at done ⊢
    split at done
    · next v found =>
      cases done
      rw [L.globalGet i v stores found, vals]
      exact ⟨_, _, rfl, stores, locals.values _⟩
    · cases done
  | globalSet i =>
    dsimp only at done ⊢
    rw [vals]
    split at done
    · next v vs shape =>
      split at done
      · next old found =>
        cases done
        rw [L.globalGet i old stores found]
        exact ⟨_, _, rfl, L.globalSet i v stores, locals.values _⟩
      · cases done
    · cases done
  | const | constI64 => cases done; exact ⟨_, _, rfl, stores, by rw [vals]; exact locals.values _⟩
  | eq | eqI64 =>
    dsimp only at done ⊢
    rw [vals]
    split at done
    · next shape => cases done; exact ⟨_, _, rfl, stores, locals.values _⟩
    · cases done
  | unreachable => cases done

theorem Plain.atomic {i j : Instruction} (h : Plain T i j) : IsEmittedAtomicInstruction j := by
  cases h <;> trivial

/-- Each step of the ideal module is a walk of the linked module, or the linked
module runs out of memory. -/
theorem Linked.step (L : Linked T m n env R view full ends) {a a' : StructuredWasmState H} {b : StructuredWasmState Unit}
    (rel : Related T m R a b) (s : StructuredWasmStep m env a a') :
    (∃ b', Related T m R a' b' ∧ Walk n (Quiet view (callDepth b'.frames) b'.store) (Quiet view (callDepth b'.frames) b.store) b b') ∨
      Exhausts n view full b.store b := by
  obtain ⟨st, control, frames⟩ := b
  obtain ⟨stores, ctl, frs⟩ := rel
  dsimp only at stores ctl frs
  cases s with
  | atomic atom done =>
    cases ctl with
    | running locals code =>
      cases code with
      | plain kept code =>
        obtain ⟨b', t', done', stores', locals'⟩ := L.plain kept stores locals done
        exact .inl ⟨⟨b', .running t' _, frames⟩, ⟨stores', .running locals' code, frs⟩, .one (.atomic kept.atomic done')⟩
      | _ => exact atom.elim
  | importedCall imported done =>
    cases ctl with
    | running locals code =>
      cases code with
      | operation imported' code =>
        rcases (L.operations _ _ imported').returns stores locals done with ⟨b', t', stores', locals', walk⟩ | out
        case inr => exact .inr (out _ _)
        exact .inl ⟨⟨b', .running t' _, frames⟩, ⟨stores', .running locals' code, frs⟩, walk _ _⟩
      | call local_ => rw [imported] at local_; cases local_
      | plain kept => cases kept
  | enterCall notImport found =>
    cases ctl with
    | running locals code =>
      cases code with
      | operation imported => rw [notImport] at imported; cases imported
      | call _ code =>
        obtain ⟨g, found', fn⟩ := L.funcs _ _ notImport found
        refine .inl ⟨_, ⟨stores, ?_, ?_⟩, .one (.enterCall (by rw [L.closed]; rfl) (by rw [L.closed]; exact found'))⟩
        · have count : g.numParams = _ := congrArg List.length fn.params
          refine .running ⟨?_, ?_, rfl⟩ fn.body
          · simp only [Function.toLocals]; rw [count, locals.2.2]; rfl
          · obtain ⟨extra, eq⟩ := fn.locals
            exact ⟨extra.map ValueType.zero, by simp only [Function.toLocals, eq, List.map_append]⟩
        · have count : g.numParams = _ := congrArg List.length fn.params
          rw [count, locals.2.2, fn.results]
          exact .call locals code frs
      | plain kept => cases kept
  | enterBlock =>
    cases ctl with
    | running locals code =>
      cases code with
      | block body code => exact .inl ⟨_, ⟨stores, .running locals body, by rw [← locals.2.2]; exact .label code frs⟩, .one .enterBlock⟩
      | plain kept => cases kept
  | enterLoop =>
    cases ctl with
    | running locals code =>
      cases code with
      | loop body code => exact .inl ⟨_, ⟨stores, .running locals body, by rw [← locals.2.2]; exact .loop body code frs⟩, .one .enterLoop⟩
      | plain kept => cases kept
  | enterIffThen nonzero =>
    cases ctl with
    | @running _ t _ _ locals code =>
      cases code with
      | iff yes no code =>
        obtain ⟨ps, ls, vs⟩ := t
        obtain ⟨p, l, v⟩ := locals
        dsimp only at p l v; subst v
        refine .inl ⟨_, ⟨stores, ?_, .label code frs⟩, .one (.enterIffThen (locals := ⟨ps, ls, []⟩) nonzero)⟩
        exact .running ⟨p, l, rfl⟩ yes
      | plain kept => cases kept
  | enterIffElse =>
    cases ctl with
    | @running _ t _ _ locals code =>
      cases code with
      | iff yes no code =>
        obtain ⟨ps, ls, vs⟩ := t
        obtain ⟨p, l, v⟩ := locals
        dsimp only at p l v; subst v
        refine .inl ⟨_, ⟨stores, ?_, .label code frs⟩, .one (.enterIffElse (locals := ⟨ps, ls, []⟩))⟩
        exact .running ⟨p, l, rfl⟩ no
      | plain kept => cases kept
  | leaveLabel =>
    cases ctl with
    | running locals code => cases code; cases frs with
      | label code frs => exact .inl ⟨_, ⟨stores, .running (locals.leave _ _) code, frs⟩, .one .leaveLabel⟩
  | leaveLoop =>
    cases ctl with
    | running locals code => cases code; cases frs with
      | loop _ code frs => exact .inl ⟨_, ⟨stores, .running (locals.leave _ _) code, frs⟩, .one .leaveLoop⟩
  | haltFallthrough =>
    cases ctl with
    | running locals code => cases code; cases frs; exact .inl ⟨_, ⟨stores, by rw [← locals.2.2]; exact .halted, .nil⟩, .one .haltFallthrough⟩
  | haltReturn => cases ctl; cases frs; exact .inl ⟨_, ⟨stores, .halted, .nil⟩, .one .haltReturn⟩
  | leaveCall =>
    cases ctl with
    | running locals code =>
      cases code
      cases frs with
      | call saved code frs =>
        exact .inl ⟨_, ⟨stores, .running (by rw [locals.2.2]; exact saved.values _) code, frs⟩, .one .leaveCall⟩
  | beginBreak =>
    cases ctl with
    | running locals code =>
      cases code with
      | br code => exact .inl ⟨_, ⟨stores, .breaking locals, frs⟩, .one .beginBreak⟩
      | plain kept => cases kept
  | breakLabelZero =>
    cases ctl with
    | breaking locals =>
      cases frs with
      | label code frs =>
        exact .inl ⟨_, ⟨stores, .running (locals.leave _ _) code, frs⟩, .one .breakLabelZero⟩
  | breakLabelSucc =>
    cases ctl with
    | breaking locals => cases frs with
      | label _ frs => exact .inl ⟨_, ⟨stores, .breaking locals, frs⟩, .one .breakLabelSucc⟩
  | breakLoopZero =>
    cases ctl with
    | breaking locals =>
      cases frs with
      | loop body code frs =>
        exact .inl ⟨_, ⟨stores, .running (locals.leave _ _) body, .loop body code frs⟩,
          .one .breakLoopZero⟩
  | breakLoopSucc =>
    cases ctl with
    | breaking locals => cases frs with
      | loop _ _ frs => exact .inl ⟨_, ⟨stores, .breaking locals, frs⟩, .one .breakLoopSucc⟩
  | beginReturn =>
    cases ctl with
    | running locals code =>
      cases code with
      | ret code => exact .inl ⟨_, ⟨stores, by rw [← locals.2.2]; exact .returning, frs⟩, .one .beginReturn⟩
      | plain kept => cases kept
  | returnLabel =>
    cases ctl; cases frs with
    | label _ frs => exact .inl ⟨_, ⟨stores, .returning, frs⟩, .one .returnLabel⟩
  | returnLoop =>
    cases ctl; cases frs with
    | loop _ _ frs => exact .inl ⟨_, ⟨stores, .returning, frs⟩, .one .returnLoop⟩
  | returnCall =>
    cases ctl; cases frs with
    | call saved code frs => exact .inl ⟨_, ⟨stores, .running (saved.values _) code, frs⟩, .one .returnCall⟩

/-- If the ideal module runs out of memory, so does the linked module. -/
theorem Linked.trap (L : Linked T m n env R view full ends) {a : StructuredWasmState H}
    {b : StructuredWasmState Unit} (rel : Related T m R a b) {fuel k : Nat} {imp : ImportDecl} {s : Locals}
    {rest : Program} {st : Store H} {msg : String} (at_ : a.control = .running s (.call k :: rest))
    (imported : m.imports[k]? = some imp) (trap : execOne fuel m a.store s (.call k) env = .Trap st msg)
    (out : ends st) : Exhausts n view full b.store b := by
  obtain ⟨sb, control, frames⟩ := b
  obtain ⟨stores, ctl, frs⟩ := rel
  rw [at_] at ctl
  cases ctl with
  | running locals code =>
    cases code with
    | operation imported' code => exact (L.operations _ _ imported').traps stores locals trap out _ _
    | call local_ => rw [imported] at local_; cases local_
    | plain kept => cases kept

end FirTalos.Linking
