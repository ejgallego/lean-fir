import FirBlueprint.Targets.ResidentLinkerRefinementPass
import FirBlueprint.Targets.NatFragmentExecution

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment

namespace FirBlueprint.Targets.NatFragment.Resident

/-- Mathematical evaluator with a range check at *each* binding, including
dead bindings. Its result specifies both admission and the exact return. -/
def evalImmediate (values : Name → Nat) : LCNF.Code .impure → Option Nat
  | .return id => some (values id.name)
  | .let decl tail => do
    let n ← match decl.value with
      | .lit (.nat n) => some n
      | .fap _ args => match args.toList with
        | [.fvar a, .fvar b] => some (values a.name + values b.name)
        | _ => none
      | _ => none
    if n ≤ maxImmediatePayload then evalImmediate (bindNatural values decl.fvarId n) tail
    else none
  | _ => none

def evalNamed (program : Fir.LeanIR.ImpureProgram) (entry : Name) (a b : Nat) :
    Option Nat := do
  let decl ← program.findDecl? entry
  match decl.params.toList, decl.value with
  | [x, y], .code body => evalImmediate (inputNaturals x.fvarId y.fvarId a b) body
  | _, _ => none

private structure Frame (bindings : LocalKinds) (scope : FirBlueprint.Contracts.NatFragment.Scope)
    (values : Name → Nat) (locals : Wasm.Locals) : Prop where
  size : locals.params.length + locals.locals.length = bindings.length
  read : ∀ {id : FVarId} {slot}, id.name ∈ scope → FirTalos.findFVar? bindings id = some slot →
    locals.get slot = some (.i32 (word (values id.name)))

private theorem Frame.write {bindings : LocalKinds} {scope : FirBlueprint.Contracts.NatFragment.Scope}
    {values : Name → Nat} {locals : Wasm.Locals} {id : FVarId} {slot n : Nat}
    (frame : Frame bindings scope values locals) (found : FirTalos.findFVar? bindings id = some slot) :
    ∃ updated, locals.set? slot (.i32 (word n)) = some updated ∧
      Frame bindings (id.name :: scope) (bindNatural values id n) updated := by
  obtain ⟨updated, stored⟩ := locals_set?_exists (value := Wasm.Value.i32 (word n))
    (by rw [frame.size]; exact findFVar?_lt_length found)
  have update := localUpdate_of_set? stored
  have lengths := locals_lengths_of_set? stored
  refine ⟨updated, stored, ⟨by rw [lengths.1, lengths.2, frame.size], ?_⟩⟩
  intro candidate index member indexed
  by_cases same : candidate.name = id.name
  · have eqSlot := (findFVar?_eq_of_name_eq bindings same).trans found
    rw [indexed] at eqSlot
    cases eqSlot
    simpa [bindNatural, same] using update.1
  · rw [update.2 (findFVar?_ne_of_name_ne bindings same indexed found)]
    exact (by simpa [bindNatural, same] using frame.read (by simpa [same] using member) indexed)

variable {bindings : LocalKinds} {source : Fir.Wasm.Module}
variable {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
variable {code : LCNF.Code .impure} {body : Wasm.Program}

/-- An empty-stack straight-line body refines under arbitrary slot and call
indices. Each literal consumes its actual import row. Every addition uses the
same installed defined-function contract and resumes at its original slot. -/
theorem wp_replaceHostImportWithDefined {host : Type}
    {m : Wasm.Module} {idx : Nat} {env : Wasm.HostEnv host}
    (layout : CodeLayout bindings source borrowed produced code body)
    (runAdd : ∀ (s : Wasm.Store host) (a b : Nat), a + b ≤ maxImmediatePayload →
      Wasm.TerminatesWith env m idx s [.i32 (word b), .i32 (word a)]
        (fun final vs => final = s ∧ vs = [.i32 (word (a + b))]))
    (s : Wasm.Store host) (locals : Wasm.Locals) (values : Name → Nat) (result : Nat)
    (size : locals.params.length + locals.locals.length = bindings.length)
    (read : ∀ {id : FVarId} {slot}, id.name ∈ borrowed ++ produced →
      FirTalos.findFVar? bindings id = some slot → locals.get slot = some (.i32 (word (values id.name))))
    (evaluated : evalImmediate values code = some result)
    (Q : Wasm.Assertion host) (returned : Q (.Return s [.i32 (word result)])) :
    Wasm.wp m (body.map (replaceCall source idx)) Q s { locals with values := [] } env := by
  induction layout generalizing locals values with
  | @ret produced id slot owned found =>
    simp only [evalImmediate, Option.some.injEq] at evaluated
    have loaded := read (List.mem_append_right _ owned) found
    rw [← evaluated] at returned
    have localValue : ({ locals with values := [] } : Wasm.Locals).get slot =
        some (.i32 (word (values id.name))) := loaded
    simpa only [List.map_cons, List.map_nil, replaceCall, Wasm.wp_localGet_cons,
      localValue, Wasm.wp_ret_cons] using returned
  | @literal produced decl tail body n slot i value found imported next ih =>
    simp only [evalImmediate, value] at evaluated
    by_cases small : n ≤ maxImmediatePayload
    · simp [small] at evaluated
      obtain ⟨updated, stored, frame⟩ := Frame.write (n := n) (Frame.mk size read) found
      have cont := ih updated _ frame.size (fun member indexed =>
        frame.read (by simpa [List.mem_append, List.mem_cons, or_left_comm] using member) indexed) evaluated
      have step := FirTalos.Correctness.wp_localSet_of_set stored cont
      simpa [replaceCall, imported, runtimeImport, Wasm.wp_const_cons] using step
    · simp [small] at evaluated
  | @add produced decl tail body left right l r slot i value leftScoped rightScoped lf rf found imported next ih =>
    let a := values left.name
    let b := values right.name
    have ev : (if a + b ≤ maxImmediatePayload then
      evalImmediate (bindNatural values decl.fvarId (a+b)) tail else none) = some result := by
      simpa [evalImmediate, value, a, b] using evaluated
    split at ev
    next small =>
      obtain ⟨updated, stored, frame⟩ := Frame.write (n := a+b) (Frame.mk size read) found
      have cont := ih updated _ frame.size (fun member indexed =>
        frame.read (by simpa [List.mem_append, List.mem_cons, or_left_comm] using member) indexed) ev
      have call := ResidentPrimitives.wp_definedCallResultSet (tail := []) (arguments :=
        [Wasm.Value.i32 (word b), .i32 (word a)]) (runAdd s a b small) stored cont
      have ready : ConstructorArgsReady locals [.localGet l, .localGet r]
          [.i32 (word a), .i32 (word b)] :=
        .localGet (read leftScoped lf) (.localGet (read rightScoped rf) .nil)
      simpa [replaceCall, imported, additionImport] using ready.wp (tail := []) call
    next => cases ev

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}

/-- The user entry moves past the eliminated import prefix to an arbitrary
defined-function slot, independently of the resident helper's slot. -/
theorem terminatesWith_of_residentReplacement {host : Type}
    (profile : EntryProfile program entryName) {resultKind : AbiKind}
    {original : Wasm.Program} {m : Wasm.Module} {entry addIndex : Nat}
    (layout : CodeLayout profile.bindings (profile.symbolic resultKind)
      [profile.left.fvarId.name, profile.right.fvarId.name] [] profile.code original)
    (closed : m.imports = []) (helper : m.funcs[addIndex]? = some physicalHelper)
    (entryFound : m.funcs[entry]? = some (profile.physicalFunction
      (original.map (replaceCall (profile.symbolic resultKind) addIndex))))
    (s : Wasm.Store host) (a b result : Nat)
    (evaluated : evalNamed program entryName a b = some result) :
    Wasm.TerminatesWith Wasm.HostEnv.empty m entry s [.i32 (word b), .i32 (word a)]
      (fun final vs => final = s ∧ vs = [.i32 (word result)]) := by
  let fn := profile.physicalFunction (original.map (replaceCall (profile.symbolic resultKind) addIndex))
  let locals := fn.toLocals [.i32 (word a), .i32 (word b)]
  apply terminatesWith_of_wp_body_at (function := fn) (by simp [closed])
    (by simpa [closed, fn] using entryFound)
  apply wp_replaceHostImportWithDefined layout (helperTerminates closed helper Wasm.HostEnv.empty)
    s locals (inputNaturals profile.left.fvarId profile.right.fvarId a b) result
  · simp [locals, fn, EntryProfile.physicalFunction, Wasm.Function.toLocals, objectRows]
    omega
  · intro id slot member found
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h
    · have lookup := findFVar?_eq_of_name_eq profile.bindings h
      rw [found] at lookup
      simp [objectRows, FirTalos.findFVar?] at lookup
      subst slot
      simp [inputNaturals, bindNatural, h, Ne.symm profile.different]
      rfl
    · have lookup := findFVar?_eq_of_name_eq profile.bindings h
      rw [found] at lookup
      simp [objectRows, FirTalos.findFVar?, Ne.symm profile.different] at lookup
      subst slot
      simp [inputNaturals, bindNatural, h]
      rfl
  · simpa [evalNamed, profile.findEntry, profile.entryParams, profile.entryCode] using evaluated
  · simp [FunctionBodyPost, fn, EntryProfile.physicalFunction, Wasm.Function.numParams]

open Fir.LeanIR.Impure
open private validationExternals from Fir.Validation.LCNF
open private natAddTaggedArgument natAddTaggedResult from FirBlueprint.Targets.NatAddResidentLinked

/-- The immediate evaluator agrees with the named source interpreter, including
the external transitions of every addition. -/
theorem sourceResult (p : EntryProfile program entryName) (runtime : RuntimeState)
    (a b result : Nat) (leftFits : a ≤ maxImmediatePayload) (rightFits : b ≤ maxImmediatePayload)
    (evaluated : evalNamed program entryName a b = some result) :
    ∃ final, ExecEvaluates validationExternals
      (initialState program entryName #[natAddTaggedValue a, natAddTaggedValue b] runtime)
      (ReturnedObservation final (natAddTaggedValue result)) := by
  have bodyResult {borrowed produced code} (valid : SourceCode borrowed produced code)
      (r : RuntimeState) (env : Env) (values : Name → Nat)
      (read : ∀ id : FVarId, id.name ∈ borrowed ++ produced →
        lookup env id = some (natAddTaggedValue (values id.name)) ∧ values id.name ≤ maxImmediatePayload)
      (ev : evalImmediate values code = some result) :
      ∃ final, ExecEvaluates validationExternals (bodyState program r env code)
        (ReturnedObservation final (natAddTaggedValue result)) := by
    revert r env values
    induction valid with
    | ret owned =>
      intro r env values read ev
      obtain rfl := Option.some.inj ev
      exact ⟨r, returnBody (read _ (List.mem_append_right _ owned)).1⟩
    | @literal produced decl tail n value fresh next ih =>
      intro r env values read ev
      have ev' : (if n ≤ maxImmediatePayload then
          evalImmediate (bindNatural values decl.fvarId n) tail else none) = some result := by
        simpa [evalImmediate, value] using ev
      split at ev'
      next small =>
        have lit := natAddTaggedResult r n 0 (by simpa using small)
        simp only [Nat.add_zero] at lit
        obtain ⟨final, steps⟩ := ih r (Fir.LeanIR.Impure.bind env decl.fvarId (natAddTaggedValue n))
          (bindNatural values decl.fvarId n) (by
            intro id member
            by_cases same : id.name = decl.fvarId.name
            · simp [Fir.LeanIR.Impure.bind, lookup, bindNatural, same, small]
            · simpa [Fir.LeanIR.Impure.bind, lookup, bindNatural, same, Ne.symm same] using
                read id (by simpa [List.mem_append, List.mem_cons, same] using member)) ev'
        exact ⟨final, prependStep (literalBodyStep value) (by simpa only [lit] using steps)⟩
      next => cases ev'
    | @add produced decl tail left right value leftScoped rightScoped fresh next ih =>
      intro r env values read ev
      let x := values left.name
      let y := values right.name
      have evaluated' : (if x+y ≤ maxImmediatePayload then
          evalImmediate (bindNatural values decl.fvarId (x+y)) tail else none) = some result := by
        simpa [evalImmediate, value, x, y] using ev
      split at evaluated'
      next small =>
        have l := read left leftScoped
        have h := read right rightScoped
        have lit := natAddTaggedResult r x y small
        obtain ⟨final, steps⟩ := ih (additionRuntime r (natAddTaggedValue x) (natAddTaggedValue y) (x+y))
          (Fir.LeanIR.Impure.bind env decl.fvarId (natAddTaggedValue (x+y)))
          (bindNatural values decl.fvarId (x+y)) (by
            intro id member
            by_cases same : id.name = decl.fvarId.name
            · simp [Fir.LeanIR.Impure.bind, lookup, bindNatural, same, small]
            · simpa [Fir.LeanIR.Impure.bind, lookup, bindNatural, same, Ne.symm same] using
                read id (by simpa [List.mem_append, List.mem_cons, same] using member)) evaluated'
        exact ⟨final, additionBodySteps p value l.1 h.1 (natAddTaggedArgument r x l.2)
          (natAddTaggedArgument r y h.2) (by simpa only [lit] using steps)⟩
      next => cases evaluated'
  obtain ⟨final, steps⟩ := bodyResult p.sourceCode runtime
    (Fir.LeanIR.Impure.bind (Fir.LeanIR.Impure.bind [] p.left.fvarId (natAddTaggedValue a))
      p.right.fvarId (natAddTaggedValue b)) (inputNaturals p.left.fvarId p.right.fvarId a b) (by
        intro id member
        simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with left | right
        · simp [Fir.LeanIR.Impure.bind, lookup, bindNatural, inputNaturals, left, p.different,
            Ne.symm p.different, leftFits]
        · simp [Fir.LeanIR.Impure.bind, lookup, bindNatural, inputNaturals, right, rightFits])
    (by simpa [evalNamed, p.findEntry, p.entryParams, p.entryCode] using evaluated)
  exact ⟨final, prependStep (enteredBody p runtime _ _) steps⟩

end FirBlueprint.Targets.NatFragment.Resident
