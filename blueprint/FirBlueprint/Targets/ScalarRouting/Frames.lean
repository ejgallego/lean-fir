import FirBlueprint.Targets.ScalarRouting.Runs

/-!
# What is saved at a code boundary

Only call frames count towards call depth. The validated focus also
identifies the current local values and lets us reason about the active
code with the caller stacks removed.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)

namespace Fir.Scalar

def binds (fs : List Frame) : Nat :=
  (fs.filter fun f => match f with | .bind .. => true | _ => false).length

def isCall : StructuredWasmFrame → Bool
  | .call .. => true
  | _ => false

def depth (fs : List StructuredWasmFrame) : Nat := (fs.filter isCall).length

private theorem labels {n r below rest} :
    (List.replicate n (.label r below rest)).filter isCall = [] := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [List.replicate_succ, isCall, ih]

theorem callDepth {p sym target hosts result expected src dst}
    (stack : ConcreteStructuredSupportedFrameStack p sym target hosts result expected src dst) :
    depth dst = binds src := by
  unfold depth binds
  have casesEmpty : ∀ a b n, (structuredWasmCaseLabels a b n).filter isCall = [] := by
    rintro a b (_|n)
    · rfl
    · simp [structuredWasmCaseLabels, isCall]
  induction stack <;>
    first
    | rfl
    | (simp only [List.filter_append, casesEmpty, labels, List.nil_append, List.filter_cons, isCall]
       simp [*])

variable {p : ImpureProgram} {sym : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {root : AbiKind} {impl : ExternalImpl}
  {w : RefinementWitness} {s : MachineState} {t : StructuredWasmState Host}

section
open FirTalos (instruction instructions)

/-- In the scalar fragment the entry instruction of a block is neither
an assignment nor a call. A direct call must load its first operand.
A case chain first tests its discriminator or uses its fallback. -/
private def BlockHead (code : _root_.Wasm.Program) : Prop :=
  ∃ h rest, code = h :: rest ∧ ∀ i, h ≠ .localSet i ∧ h ≠ .call i

private theorem startsCall {ctx fn labels d args ins ws suffix kinds e}
    (ok : instructions sym fn labels (ins ++ [.call (.declaration e)]) = .ok ws)
    (argsOk : compileDeclarationArguments ctx d args = .ok (ins, kinds))
    (pos : args.isEmpty = false) :
    BlockHead (ws ++ suffix) := by
  obtain ⟨actual, idx, adapted, _, rfl⟩ := instructions_append_declaration_call_eq ok
  rw [List.append_assoc]
  have h := DeclarationArgsCompiled.ofCompileDeclarationArguments argsOk
  have nonempty : args.toList ≠ [] := by simpa using pos
  generalize args.toList = xs at h nonempty
  generalize kinds.toList = ks at h
  cases h with
  | nil => contradiction
  | fvar =>
    obtain ⟨_, _, first, _, rfl⟩ := instructions_cons_eq_ok adapted
    refine ⟨_, _, rfl, ?_⟩
    simp only [instruction] at first
    split at first <;> cases first
    simp
  | canonicalErased =>
    obtain ⟨_, _, first, _, rfl⟩ := instructions_cons_eq_ok adapted
    simp [instruction, pure, Except.pure] at first
    cases first
    exact ⟨_, _, rfl, by simp⟩

private theorem chainStarts {ctx fn labels id alts fb ws suffix}
    (h : CaseChainAdapted ctx sym fn labels id alts fb ws)
    (fallback : ∀ result, instructions sym fn labels fb = .ok result →
      BlockHead (result ++ suffix)) : BlockHead (ws ++ suffix) := by
  induction alts with
  | nil => exact fallback _ (CaseChainAdapted.nil_eq h)
  | cons alt rest ih =>
    cases alt with
    | alt _ _ _ absurd => nomatch absurd
    | default => exact ih (CaseChainAdapted.default_eq h)
    | ctorAlt info _ =>
      have fits : caseConstructorTagFits (caseDiscriminatorMode ctx id) info = true := by
        obtain ⟨_, ok, _⟩ := h
        simp only [compileCaseChain, compileCaseChainWith, compileCaseChainWithM] at ok
        split at ok <;> first | assumption | contradiction
      cases mode : caseDiscriminatorMode ctx id <;> rw [mode] at fits
      · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := CaseChainAdapted.objectConstructor_eq mode fits h
        exact ⟨_, _, rfl, by simp⟩
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := CaseChainAdapted.scalarUInt8Constructor_eq mode fits h
        exact ⟨_, _, rfl, by simp⟩

private theorem Body.starts {ctx fn labels c code}
    (aligned : LocalLayoutAligned ctx fn)
    (body : Body p c) (adapted : CodeAdaptedWithSuffix ctx sym fn labels c code) :
    BlockHead code := by
  induction body generalizing code with
  | ret =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := adapted.return_eq aligned
    exact ⟨_, _, rfl, by simp⟩
  | call site positive =>
    obtain ⟨ins, _, _, _, compiled, ok, _, _, rfl⟩ := adapted.let_eq
    -- The positive arity excludes the lazy cache branch.
    simp only [compileLetValue, site, positive, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure] at compiled
    repeat' first | contradiction | split at compiled
    rename_i pair argsOk
    cases pair
    cases compiled
    exact startsCall ok argsOk positive
  | @branch cs _ ih =>
    obtain ⟨fb, ws, suffix, compiled, chain, rfl⟩ := adapted.cases_eq
    apply chainStarts chain
    intro result ok
    cases a : cs.alts.toList.find? isDefaultAlt with
    | some alt =>
      cases alt with
      | alt _ _ _ absurd => nomatch absurd
      | ctorAlt =>
        have h := List.find?_some a
        simp [isDefaultAlt] at h
      | default =>
        simp only [compileCaseFallback, compileCaseFallbackWithM, a] at compiled
        exact ih _ (List.mem_of_find?_eq_some a) (CodeAdapted.withSuffix ⟨fb, compiled, ok⟩)
    | none =>
      simp [compileCaseFallback, compileCaseFallbackWithM, a, pure, Except.pure] at compiled
      subst fb
      simp [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure] at ok
      cases ok
      exact ⟨_, _, rfl, by simp⟩

end

structure CodeView (p : ImpureProgram) (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (impl : ExternalImpl) (w : RefinementWitness)
    (s : MachineState) (t : StructuredWasmState Host) : Prop where
  calls : depth t.frames = binds s.frames
  clear : t.store.host.failure? = none
  locals : ∃ l body fn, fn ∈ sym.functions ∧ t.control = .running l body ∧
    EnvLocalsRelated w (functionBindings fn) s.env l
  isolate : ∃ result, ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl result w
    {s with frames := []} {t with frames := []}
  /-- A scalar code entry is distinct from both a staged call and the
  assignment that binds a reply. -/
  boundary : Ready p s.control → ∀ {l i rest},
    t.control ≠ .running l (.localSet i :: rest) ∧ t.control ≠ .running l (.call i :: rest)

/-- When isolating the activation its result kind becomes the root result
kind. Both stacks become empty, including any case labels. The paired states retain the exact
current resources, validation, store, runtime and witness. -/
theorem atCode {code}
    (paired : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl root w s t)
    (active : s.control = .code code) :
    CodeView p sym target hosts impl w s t := by
  cases paired with
  | @code _ _ _ spec =>
    rename_i atResult rel _
    let f := rel.core.core.focus
    refine ⟨callDepth rel.frames.supported, ?_, ?_, ⟨_, withoutCallers atResult rel⟩, ?_⟩
    · rw [f.targetStoreEq]
      exact f.stateRelated.2.1
    · rw [f.sourceEnvEq]
      exact ⟨_, _, _, Array.mem_of_getElem? spec.sourceFunctionFound, f.targetControlEq,
        f.stateRelated.2.2⟩
    · intro ready l i rest
      rw [f.sourceControlEq, Ready] at ready
      obtain ⟨head, more, eq, different⟩ := ready.starts spec.localsAligned f.adapted
      rw [f.targetControlEq, eq]
      simp [(different i).1, (different i).2]
  | directReady r _ | saturatedReady r _ | lazyReady r _ | externalReady r _ =>
    have bad := r.core.ready.sourceControlEq
    rw [active] at bad
    cases bad
  | externalBind r _ =>
    have bad := r.core.bindFocus.sourceControlEq
    rw [active] at bad
    cases bad
  | returned r _ =>
    have bad := r.yielded.sourceControlEq
    rw [active] at bad
    cases bad

theorem physicalWord {k v x} (rel : PhysicalValueRel w k v (.scalar (.uint64 x))) :
    v = .i64 x := by
  cases rel <;> rename_i rel <;> cases rel
  rfl

theorem physicalByte {k v x} (rel : PhysicalValueRel w k v (.scalar (.uint8 x))) :
    v = .i32 (UInt32.ofNat x.toNat) := by
  cases rel <;> rename_i rel <;> cases rel
  case uint8 eq => rw [eq]

theorem local64 {l bs x id env₀}
    (env : EnvLocalsRelated w bs env₀ l)
    (lookupX : lookup env₀ id = some (.scalar (.uint64 x))) :
    ∃ i, FirTalos.findFVar? bs id = some i ∧ l.get i = some (.i64 x) := by
  obtain ⟨i, _, _, index, _, found, holds⟩ := env lookupX
  rw [physicalWord holds] at found
  exact ⟨i, index, found⟩

theorem local8 {l bs x id env₀}
    (env : EnvLocalsRelated w bs env₀ l)
    (lookupX : lookup env₀ id = some (.scalar (.uint8 x))) :
    ∃ i, FirTalos.findFVar? bs id = some i ∧ l.get i = some (.i32 (UInt32.ofNat x.toNat)) := by
  obtain ⟨i, _, _, index, _, found, holds⟩ := env lookupX
  rw [physicalByte holds] at found
  exact ⟨i, index, found⟩

end Fir.Scalar
