import FirBlueprint.Targets.SourceFuel

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private def SameWorldTrace (before after : RuntimeState) : Prop :=
  after.world = before.world ∧ after.trace = before.trace

private theorem SameWorldTrace.refl {r : RuntimeState} : SameWorldTrace r r :=
  ⟨rfl, rfl⟩

private theorem SameWorldTrace.trans {r₁ r₂ r₃ : RuntimeState}
    (h₁ : SameWorldTrace r₁ r₂) (h₂ : SameWorldTrace r₂ r₃) :
    SameWorldTrace r₁ r₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

private theorem list_foldlM_sameWorldTrace {α : Type}
    {f : RuntimeState → α → Except RuntimeFault RuntimeState}
    (hf : ∀ r x r', f r x = .ok r' → SameWorldTrace r r') :
    ∀ (xs : List α) {r r' : RuntimeState},
      xs.foldlM f r = .ok r' → SameWorldTrace r r'
  | [], r, r', h => by
      simp [List.foldlM, Pure.pure, Except.pure] at h
      subst h
      exact .refl
  | x :: xs, r, r', h => by
      simp only [List.foldlM, Bind.bind, Except.bind] at h
      cases hstep : f r x with
      | error _ => simp [hstep] at h
      | ok mid =>
          simp only [hstep] at h
          exact (hf r x mid hstep).trans (list_foldlM_sameWorldTrace hf xs h)

private theorem array_foldlM_sameWorldTrace {α : Type}
    {f : RuntimeState → α → Except RuntimeFault RuntimeState}
    (hf : ∀ r x r', f r x = .ok r' → SameWorldTrace r r')
    (xs : Array α) {r r' : RuntimeState}
    (h : xs.foldlM f r = .ok r') : SameWorldTrace r r' := by
  rw [← Array.foldlM_toList] at h
  exact list_foldlM_sameWorldTrace hf xs.toList h

private theorem setCell_sameWorldTrace {r r' : RuntimeState} {loc : Location} {cell : HeapCell}
    (h : setCell r loc cell = .ok r') : SameWorldTrace r r' := by
  unfold setCell at h
  cases hrep : replaceCell r.heap loc cell with
  | none => simp [hrep] at h
  | some heap =>
      simp only [hrep, Except.ok.injEq] at h
      subst h
      exact .refl

private theorem alloc_sameWorldTrace (r : RuntimeState) (obj : HeapObject) (persistent := false) :
    SameWorldTrace r (alloc r obj persistent).1 :=
  .refl

private theorem setGlobal_sameWorldTrace (r : RuntimeState) (name : Name) (value : Value) :
    SameWorldTrace r (r.setGlobal name value) :=
  ⟨r.markPersistent_world value, r.markPersistent_trace value⟩

private theorem incLocation_sameWorldTrace {r r' : RuntimeState} {loc amount : Nat}
    (h : incLocation r loc amount = .ok r') : SameWorldTrace r r' := by
  unfold incLocation at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hcell : getLiveCell r loc with
  | error _ => simp [hcell] at h
  | ok cell =>
      simp only [hcell] at h
      split at h
      · cases h
        exact .refl
      · exact setCell_sameWorldTrace h

private theorem incValue_sameWorldTrace {r r' : RuntimeState} {v : Value} {amount : Nat}
    {check : Bool} (h : incValue r v amount check = .ok r') : SameWorldTrace r r' := by
  unfold incValue at h
  cases v with
  | object ref =>
      cases ref with
      | heap _ =>
          simp only at h
          exact incLocation_sameWorldTrace h
      | tagged _ =>
          simp only at h
          split at h
          · cases h; exact .refl
          · cases h
  | usize _ | scalar _ | erased | reuseToken _ =>
      simp at h

private theorem decLocationFuel_sameWorldTrace :
    ∀ (fuel : Nat) {r r' : RuntimeState} {loc : Location},
      decLocationFuel fuel r loc = .ok r' → SameWorldTrace r r'
  | 0, _, _, _, h => by cases h
  | fuel + 1, r, r', loc, h => by
      simp only [decLocationFuel, Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw] at h
      cases hcell : getLiveCell r loc with
      | error _ => simp [hcell] at h
      | ok cell =>
          simp only [hcell] at h
          split at h
          · cases h; exact .refl
          · split at h
            · cases h
            · split at h
              · exact setCell_sameWorldTrace h
              · cases hset : setCell r loc { cell with rc := 0, live := false } with
                | error _ => simp [hset] at h
                | ok mid =>
                    simp only [hset] at h
                    refine (setCell_sameWorldTrace hset).trans ?_
                    refine array_foldlM_sameWorldTrace (fun _ v _ hv => ?_)
                      cell.object.ownedValues h
                    cases v with
                    | object ref =>
                        cases ref with
                        | heap _ =>
                            simp only at hv
                            exact decLocationFuel_sameWorldTrace fuel hv
                        | tagged _ =>
                            simp only [Except.ok.injEq] at hv
                            subst hv
                            exact .refl
                    | usize _ | scalar _ | erased | reuseToken _ =>
                        simp only [Except.ok.injEq] at hv
                        subst hv
                        exact .refl

private theorem decLocation_sameWorldTrace {r r' : RuntimeState} {loc : Location}
    (h : decLocation r loc = .ok r') : SameWorldTrace r r' :=
  decLocationFuel_sameWorldTrace _ h

private theorem decValueOnce_sameWorldTrace {r r' : RuntimeState} {v : Value} {check : Bool}
    (h : decValueOnce r v check = .ok r') : SameWorldTrace r r' := by
  unfold decValueOnce at h
  cases v with
  | object ref =>
      cases ref with
      | heap _ =>
          simp only at h
          exact decLocation_sameWorldTrace h
      | tagged _ =>
          simp only at h
          split at h
          · cases h; exact .refl
          · cases h
  | usize _ | scalar _ | erased | reuseToken _ =>
      simp at h

private theorem decValue_sameWorldTrace {r r' : RuntimeState} {v : Value} {amount : Nat}
    {check : Bool} (h : decValue r v amount check = .ok r') : SameWorldTrace r r' :=
  list_foldlM_sameWorldTrace (fun _ _ _ hv => decValueOnce_sameWorldTrace hv) _ h

private theorem deleteValue_sameWorldTrace {r r' : RuntimeState} {v : Value}
    (h : deleteValue r v = .ok r') : SameWorldTrace r r' := by
  unfold deleteValue at h
  cases v with
  | erased =>
      simp only [Except.ok.injEq] at h
      subst h
      exact .refl
  | object ref =>
      cases ref with
      | heap loc =>
          simp only [Bind.bind, Except.bind] at h
          cases hcell : getLiveCell r loc with
          | error _ => simp [hcell] at h
          | ok cell =>
              simp only [hcell] at h
              exact setCell_sameWorldTrace h
      | tagged _ => simp at h
  | usize _ | scalar _ | reuseToken _ => simp at h

private theorem retainOwnedValue_sameWorldTrace {r r' : RuntimeState} {v : Value}
    (h : retainOwnedValue r v = .ok r') : SameWorldTrace r r' := by
  unfold retainOwnedValue at h
  cases v with
  | object ref =>
      cases ref with
      | heap _ =>
          simp only at h
          exact incLocation_sameWorldTrace h
      | tagged _ =>
          simp only [Except.ok.injEq] at h
          subst h
          exact .refl
  | usize _ | scalar _ | erased | reuseToken _ =>
      simp only [Except.ok.injEq] at h
      subst h
      exact .refl

private theorem takeClosureApplication_sameWorldTrace {r r' : RuntimeState} {loc : Location}
    {name : Name} {arity : Nat} {fixed : Array Value}
    (h : takeClosureApplication r loc = .ok (r', name, arity, fixed)) :
    SameWorldTrace r r' := by
  unfold Fir.LeanIR.Impure.takeClosureApplication at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw] at h
  cases hcell : getLiveCell r loc with
  | error _ => simp [hcell] at h
  | ok cell =>
      simp only [hcell] at h
      cases hobj : cell.object with
      | closure _ _ fx =>
          simp only [hobj] at h
          split at h
          · cases h; exact .refl
          · split at h
            · cases h
            · split at h
              · split at h
                · cases h
                · rename_i _ hset
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _, _, _⟩
                  exact setCell_sameWorldTrace hset
              · split at h
                · cases h
                · rename_i _ hset
                  split at h
                  · cases h
                  · rename_i _ hfold
                    simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, _, _, _⟩
                    exact (setCell_sameWorldTrace hset).trans
                      (array_foldlM_sameWorldTrace (fun _ _ _ => retainOwnedValue_sameWorldTrace) fx hfold)
      | ctor _ | boxed _ _ | string _ | natural _ | integer _ | byteArray _ | array _ _ | «opaque» _ =>
          simp [hobj] at h

private theorem literal_sameWorldTrace (r : RuntimeState) (lit : LCNF.LitValue) :
    SameWorldTrace r (literal r lit).1 := by
  cases lit with
  | nat n =>
      by_cases h : n ≤ maxTaggedPayload
      · simp [literal, h, SameWorldTrace.refl]
      · simp [literal, h, alloc]
        exact ⟨rfl, rfl⟩
  | str _ => dsimp only [literal, alloc]; exact .refl
  | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ => exact .refl

private theorem allocCtor_sameWorldTrace {r r' : RuntimeState} {info : LCNF.CtorInfo}
    {args : Array Value} {v : Value}
    (h : allocCtor r info args = .ok (r', v)) : SameWorldTrace r r' := by
  unfold allocCtor at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw] at h
  split at h
  · cases h
  · split at h
    · cases h; exact .refl
    · cases h; exact .refl

private theorem modifyConstructor_sameWorldTrace {r r' : RuntimeState} {v : Value}
    {f : ConstructorObject → Except RuntimeFault ConstructorObject}
    (h : modifyConstructor r v f = .ok r') : SameWorldTrace r r' := by
  unfold modifyConstructor at h
  simp only [Bind.bind, Except.bind] at h
  cases hget : getConstructor r v with
  | error _ => simp [hget] at h
  | ok res =>
      rcases res with ⟨_, _, obj⟩
      simp only [hget] at h
      cases hmod : f obj with
      | error _ => simp [hmod] at h
      | ok _ =>
          simp only [hmod] at h
          exact setCell_sameWorldTrace h

private theorem box_sameWorldTrace {r r' : RuntimeState} {type : Expr} {v res : Value}
    (h : box r type v = .ok (r', res)) : SameWorldTrace r r' := by
  unfold box at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases v with
  | scalar _ | usize _ =>
      simp only at h
      split at h <;> (cases h; exact .refl)
  | object _ | erased | reuseToken _ => simp at h

private theorem releaseResetField_sameWorldTrace {r r' : RuntimeState} {v : Value}
    (h : releaseResetField r v = .ok r') : SameWorldTrace r r' := by
  unfold releaseResetField at h
  cases v with
  | erased =>
      simp only [Except.ok.injEq] at h
      subst h
      exact .refl
  | object _ | usize _ | scalar _ | reuseToken _ =>
      simp only at h
      exact decValueOnce_sameWorldTrace h

private theorem reset_sameWorldTrace {r r' : RuntimeState} {count : Nat} {v res : Value}
    (h : reset r count v = .ok (r', res)) : SameWorldTrace r r' := by
  unfold reset at h
  cases v with
  | object ref =>
      cases ref with
      | tagged _ =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact .refl
      | heap loc =>
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
            throw] at h
          cases hcell : getLiveCell r loc with
          | error _ => simp [hcell] at h
          | ok cell =>
              simp only [hcell] at h
              split at h
              · cases hdec : decLocation r loc with
                | error _ => simp [hdec] at h
                | ok _ =>
                    simp only [hdec, Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, _⟩
                    exact decLocation_sameWorldTrace hdec
              · cases hobj : cell.object with
                | ctor obj =>
                    simp only [hobj] at h
                    split at h
                    · cases h
                    · let cleared := obj.objectFields.mapIdx fun index field =>
                        if index < count then .object (.tagged 0) else field
                      cases hset : setCell r loc
                          { cell with object := .ctor { obj with objectFields := cleared } } with
                      | error _ => simp [cleared, hset] at h
                      | ok _ =>
                          simp only [cleared, hset] at h
                          split at h
                          · cases h
                          · rename_i _ hfold
                            simp only [Except.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, _⟩
                            exact (setCell_sameWorldTrace hset).trans
                              (array_foldlM_sameWorldTrace
                                (fun _ _ _ => releaseResetField_sameWorldTrace) _ hfold)
                | closure _ _ _ | boxed _ _ | string _ | natural _ | integer _ | byteArray _
                | array _ _ | «opaque» _ =>
                    simp [hobj] at h
  | usize _ | scalar _ | erased | reuseToken _ => simp at h

private theorem reuse_sameWorldTrace {r r' : RuntimeState} {token : Value} {info : LCNF.CtorInfo}
    {updateHeader : Bool} {args : Array Value} {res : Value}
    (h : reuse r token info updateHeader args = .ok (r', res)) : SameWorldTrace r r' := by
  unfold reuse at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw] at h
  cases token with
  | reuseToken loc? =>
      cases loc? with
      | none =>
          simp only at h
          exact allocCtor_sameWorldTrace h
      | some loc =>
          simp only at h
          split at h
          · cases h
          · cases hcell : getLiveCell r loc with
            | error _ => simp [hcell] at h
            | ok cell =>
                simp only [hcell] at h
                cases hobj : cell.object with
                | ctor old =>
                    simp only [hobj] at h
                    let newObj : ConstructorObject := {
                      tag := if updateHeader then info.cidx else old.tag
                      objectFields := args
                      usizeFields := Array.replicate info.usize 0
                      scalarFields := [] }
                    cases hset : setCell r loc { cell with object := .ctor newObj } with
                    | error _ => simp [newObj, hset] at h
                    | ok _ =>
                        simp only [newObj, hset, Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, _⟩
                        exact setCell_sameWorldTrace hset
                | closure _ _ _ | boxed _ _ | string _ | natural _ | integer _ | byteArray _
                | array _ _ | «opaque» _ =>
                    simp [hobj] at h
  | object _ | usize _ | scalar _ | erased => simp at h

private theorem evalLetValue_sameWorldTrace {s : MachineState} {decl : LCNF.LetDecl .impure}
    {r' : RuntimeState} {action : LetAction}
    (h : evalLetValue s decl = .ok (r', action)) : SameWorldTrace s.runtime r' := by
  unfold evalLetValue at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw] at h
  cases hv : decl.value with
  | lit litVal =>
      simp only [hv, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact literal_sameWorldTrace s.runtime litVal
  | erased =>
      simp only [hv, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact .refl
  | proj _ _ _ h' => exact nomatch h'
  | const _ _ _ h' => exact nomatch h'
  | fvar fvarId args =>
      simp only [hv] at h
      cases hlook : lookupValue s.env fvarId with
      | error _ => simp [hlook] at h
      | ok _ =>
          simp only [hlook] at h
          cases heval : evalArgs s.env args with
          | error _ => simp [heval] at h
          | ok _ =>
              simp only [heval] at h
              split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                exact .refl
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                exact .refl
  | ctor info args =>
      simp only [hv] at h
      cases heval : evalArgs s.env args with
      | error _ => simp [heval] at h
      | ok argVals =>
          simp only [heval] at h
          cases halloc : allocCtor s.runtime info argVals with
          | error _ => simp [halloc] at h
          | ok pair =>
              rcases pair with ⟨_, _⟩
              simp only [halloc, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact allocCtor_sameWorldTrace halloc
  | oproj index fvarId =>
      simp only [hv] at h
      cases hlook : lookupValue s.env fvarId with
      | error _ => simp [hlook] at h
      | ok obj =>
          simp only [hlook] at h
          cases hget : getObjectField s.runtime obj index with
          | error _ => simp [hget] at h
          | ok _ =>
              simp only [hget, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact .refl
  | uproj index fvarId =>
      simp only [hv] at h
      cases hlook : lookupValue s.env fvarId with
      | error _ => simp [hlook] at h
      | ok obj =>
          simp only [hlook] at h
          cases hget : getUSizeSlot s.runtime obj index with
          | error _ => simp [hget] at h
          | ok _ =>
              simp only [hget, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact .refl
  | sproj width offset fvarId =>
      simp only [hv] at h
      cases hlook : lookupValue s.env fvarId with
      | error _ => simp [hlook] at h
      | ok obj =>
          simp only [hlook] at h
          cases hget : getScalarField s.runtime obj width offset with
          | error _ => simp [hget] at h
          | ok _ =>
              simp only [hget, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact .refl
  | fap name args =>
      simp only [hv] at h
      cases heval : evalArgs s.env args with
      | error _ => simp [heval] at h
      | ok _ =>
          simp only [heval, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact .refl
  | pap name args =>
      simp only [hv] at h
      cases heval : evalArgs s.env args with
      | error _ => simp [heval] at h
      | ok _ =>
          simp only [heval] at h
          cases hdecl : s.program.findDecl? name with
          | none => simp [hdecl] at h
          | some _ =>
              simp only [hdecl] at h
              split at h
              · cases h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                exact alloc_sameWorldTrace _ _
  | reset count fvarId =>
      simp only [hv] at h
      cases hlook : lookupValue s.env fvarId with
      | error _ => simp [hlook] at h
      | ok obj =>
          simp only [hlook] at h
          cases hres : reset s.runtime count obj with
          | error _ => simp [hres] at h
          | ok pair =>
              rcases pair with ⟨_, _⟩
              simp only [hres, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact reset_sameWorldTrace hres
  | reuse fvarId info updateHeader args =>
      simp only [hv] at h
      cases hlook : lookupValue s.env fvarId with
      | error _ => simp [hlook] at h
      | ok tok =>
          simp only [hlook] at h
          cases heval : evalArgs s.env args with
          | error _ => simp [heval] at h
          | ok argVals =>
              simp only [heval] at h
              cases hres : reuse s.runtime tok info updateHeader argVals with
              | error _ => simp [hres] at h
              | ok pair =>
                  rcases pair with ⟨_, _⟩
                  simp only [hres, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩
                  exact reuse_sameWorldTrace hres
  | box type fvarId =>
      simp only [hv] at h
      cases hlook : lookupValue s.env fvarId with
      | error _ => simp [hlook] at h
      | ok scalar =>
          simp only [hlook] at h
          cases hbox : box s.runtime type scalar with
          | error _ => simp [hbox] at h
          | ok pair =>
              rcases pair with ⟨_, _⟩
              simp only [hbox, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact box_sameWorldTrace hbox
  | unbox fvarId =>
      simp only [hv] at h
      cases hlook : lookupValue s.env fvarId with
      | error _ => simp [hlook] at h
      | ok obj =>
          simp only [hlook] at h
          cases hunb : unbox s.runtime decl.type obj with
          | error _ => simp [hunb] at h
          | ok _ =>
              simp only [hunb, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact .refl
  | isShared fvarId =>
      simp only [hv] at h
      cases hlook : lookupValue s.env fvarId with
      | error _ => simp [hlook] at h
      | ok obj =>
          simp only [hlook] at h
          cases his : isShared s.runtime obj with
          | error _ => simp [his] at h
          | ok _ =>
              simp only [his, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact .refl

private def CoreResultPreserves (r : RuntimeState) : CoreResult → Prop
  | .next t => SameWorldTrace r t.runtime
  | .external _ waiting => SameWorldTrace r waiting.runtime
  | .done obs => obs.world = r.world ∧ obs.trace = r.trace

private theorem CoreResultPreserves.of_sameWorldTrace {r₁ r₂ : RuntimeState} {res : CoreResult}
    (h₁ : SameWorldTrace r₁ r₂) (h₂ : CoreResultPreserves r₂ res) :
    CoreResultPreserves r₁ res := by
  cases res with
  | next _ => exact h₁.trans h₂
  | external _ _ => exact h₁.trans h₂
  | done _ => exact ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

private theorem invokeDecl_preserves (s : MachineState) (name : Name) (args : Array Value) :
    CoreResultPreserves s.runtime (invokeDecl s name args) := by
  unfold invokeDecl
  cases s.program.findDecl? name with
  | none => exact ⟨rfl, rfl⟩
  | some decl =>
      simp only
      split
      · exact alloc_sameWorldTrace _ _
      · cases bindParams decl.params (args.extract 0 decl.params.size) with
        | error _ => exact ⟨rfl, rfl⟩
        | ok _ =>
            cases decl.value with
            | code _ => exact .refl
            | extern _ => exact .refl

private theorem invokeClosure_preserves (s : MachineState) (fn : Value) (args : Array Value) :
    CoreResultPreserves s.runtime (invokeClosure s fn args) := by
  unfold invokeClosure
  cases fn with
  | object ref =>
      cases ref with
      | heap loc =>
          simp only
          cases htake : Fir.LeanIR.Impure.takeClosureApplication s.runtime loc with
          | error _ => exact ⟨rfl, rfl⟩
          | ok res =>
              rcases res with ⟨runtime, name, _, fixed⟩
              exact (invokeDecl_preserves { s with runtime } name (fixed ++ args)).of_sameWorldTrace
                (takeClosureApplication_sameWorldTrace htake)
      | tagged _ => exact ⟨rfl, rfl⟩
  | usize _ | scalar _ | erased | reuseToken _ => exact ⟨rfl, rfl⟩

private theorem coreStep_preserves (s : MachineState) :
    CoreResultPreserves s.runtime (coreStep s) := by
  unfold coreStep
  cases s.control with
  | yielded val =>
      simp only
      cases s.frames with
      | nil => exact ⟨rfl, rfl⟩
      | cons frame _ =>
          cases frame with
          | bind _ _ _ _ => exact .refl
          | apply _ => exact .refl
          | cache name => exact setGlobal_sameWorldTrace s.runtime name val
  | invokeName name args =>
      simp only
      split
      · cases findGlobal? s.runtime.globals name with
        | some _ => exact .refl
        | none => exact invokeDecl_preserves s name args
      · exact invokeDecl_preserves s name args
  | invokeValue fn args =>
      simp only
      exact invokeClosure_preserves s fn args
  | code code =>
      simp only
      cases code with
      | «let» decl _ =>
          simp only
          cases heval : evalLetValue s decl with
          | error _ => exact ⟨rfl, rfl⟩
          | ok res =>
              rcases res with ⟨_, action⟩
              cases action <;> exact evalLetValue_sameWorldTrace heval
      | «fun» _ _ h => exact nomatch h
      | jp _ _ => exact .refl
      | jmp fvarId args =>
          simp only
          cases Fir.LeanIR.Impure.findJoinPoint? s.joins fvarId with
          | none => exact ⟨rfl, rfl⟩
          | some decl =>
              simp only
              cases evalArgs s.env args with
              | error _ => exact ⟨rfl, rfl⟩
              | ok argVals =>
                  simp only
                  cases bindParamsOver s.env decl.params argVals with
                  | error _ => exact ⟨rfl, rfl⟩
                  | ok _ => exact .refl
      | cases c =>
          simp only
          cases lookupValue s.env c.discr with
          | error _ => exact ⟨rfl, rfl⟩
          | ok discr =>
              simp only
              cases getTag s.runtime discr with
              | error _ => exact ⟨rfl, rfl⟩
              | ok tag =>
                  simp only
                  cases chooseAlt tag c.alts.toList with
                  | some _ => exact .refl
                  | none => exact ⟨rfl, rfl⟩
      | «return» fvarId =>
          simp only
          cases lookupValue s.env fvarId with
          | ok _ => exact .refl
          | error _ => exact ⟨rfl, rfl⟩
      | unreach _ => exact ⟨rfl, rfl⟩
      | oset fvarId index arg _ =>
          simp only
          cases lookupValue s.env fvarId with
          | error _ => exact ⟨rfl, rfl⟩
          | ok obj =>
              cases evalArg s.env arg with
              | error _ => exact ⟨rfl, rfl⟩
              | ok field =>
                  simp only
                  cases hset : setObjectField s.runtime obj index field with
                  | error _ => exact ⟨rfl, rfl⟩
                  | ok _ => exact modifyConstructor_sameWorldTrace hset
      | uset fvarId index fieldId _ =>
          simp only
          cases lookupValue s.env fvarId with
          | error _ => exact ⟨rfl, rfl⟩
          | ok obj =>
              cases lookupValue s.env fieldId with
              | error _ => exact ⟨rfl, rfl⟩
              | ok field =>
                  simp only
                  cases hset : setUSizeSlot s.runtime obj index field with
                  | error _ => exact ⟨rfl, rfl⟩
                  | ok _ =>
                      unfold setUSizeSlot at hset
                      cases field with
                      | usize _ => exact modifyConstructor_sameWorldTrace hset
                      | object _ | scalar _ | erased | reuseToken _ => simp at hset
      | sset fvarId width offset fieldId _ _ =>
          simp only
          cases lookupValue s.env fvarId with
          | error _ => exact ⟨rfl, rfl⟩
          | ok obj =>
              cases lookupValue s.env fieldId with
              | error _ => exact ⟨rfl, rfl⟩
              | ok field =>
                  simp only
                  cases hset : setScalarField s.runtime obj width offset field with
                  | error _ => exact ⟨rfl, rfl⟩
                  | ok _ =>
                      unfold setScalarField at hset
                      cases field with
                      | scalar _ => exact modifyConstructor_sameWorldTrace hset
                      | object _ | usize _ | erased | reuseToken _ => simp at hset
      | setTag fvarId tag _ =>
          simp only
          cases lookupValue s.env fvarId with
          | error _ => exact ⟨rfl, rfl⟩
          | ok obj =>
              simp only
              cases hset : setTag s.runtime obj tag with
              | error _ => exact ⟨rfl, rfl⟩
              | ok _ => exact modifyConstructor_sameWorldTrace hset
      | inc fvarId amount check _ _ =>
          simp only
          split
          · exact .refl
          · cases lookupValue s.env fvarId with
            | error _ => exact ⟨rfl, rfl⟩
            | ok val =>
                simp only
                cases hinc : incValue s.runtime val amount check with
                | error _ => exact ⟨rfl, rfl⟩
                | ok _ => exact incValue_sameWorldTrace hinc
      | dec fvarId amount check _ _ _ =>
          simp only
          split
          · exact .refl
          · cases lookupValue s.env fvarId with
            | error _ => exact ⟨rfl, rfl⟩
            | ok val =>
                simp only
                cases hdec : decValue s.runtime val amount check with
                | error _ => exact ⟨rfl, rfl⟩
                | ok _ => exact decValue_sameWorldTrace hdec
      | del fvarId _ =>
          simp only
          cases lookupValue s.env fvarId with
          | error _ => exact ⟨rfl, rfl⟩
          | ok val =>
              simp only
              cases hdel : deleteValue s.runtime val with
              | error _ => exact ⟨rfl, rfl⟩
              | ok _ => exact deleteValue_sameWorldTrace hdel

private theorem coreStep_external_preserves_world_trace {s waiting : MachineState}
    {request : ExternalRequest} (step : coreStep s = .external request waiting) :
    waiting.runtime.world = s.runtime.world ∧ waiting.runtime.trace = s.runtime.trace := by
  have hp := coreStep_preserves s
  rw [step] at hp
  exact hp

private theorem coreStep_done_preserves_world_trace {s : MachineState} {obs : Observation}
    (step : coreStep s = .done obs) :
    obs.world = s.runtime.world ∧ obs.trace = s.runtime.trace := by
  have hp := coreStep_preserves s
  rw [step] at hp
  exact hp

/-- Every core-only internal transition leaves both `runtime.world` and `runtime.trace` unchanged. -/
theorem coreStep_next_preserves_world_trace {s t : MachineState}
    (step : coreStep s = .next t) :
    t.runtime.world = s.runtime.world ∧ t.runtime.trace = s.runtime.trace := by
  have hp := coreStep_preserves s
  rw [step] at hp
  exact hp

/-- Resuming from an external core transition appends exactly one `ExternalEvent` to
`runtime.trace` and installs the response's `world` (without any monotonicity assumption). -/
theorem externalStep_appends_one_event
    {s waiting : MachineState} {request : ExternalRequest} {response : ExternalResponse}
    (step : coreStep s = .external request waiting) :
    let event : ExternalEvent :=
      { name := request.name, args := request.args, result := response.value }
    (resumeExternal request waiting response).runtime.trace = s.runtime.trace ++ #[event] ∧
    (resumeExternal request waiting response).runtime.trace.size = s.runtime.trace.size + 1 ∧
    (resumeExternal request waiting response).runtime.world = response.world := by
  have hwait := coreStep_external_preserves_world_trace step
  dsimp only
  have htrace :
      (resumeExternal request waiting response).runtime.trace =
        s.runtime.trace ++ #[{ name := request.name, args := request.args, result := response.value }] := by
    simp [resumeExternal, MachineState.withValue, hwait.2]
  refine ⟨htrace, ?_, rfl⟩
  simp [htrace]

/-- Every successful `executeStep` transition is either a core-only step preserving both `world`
and `trace`, or an external step appending exactly one event to `trace`. -/
theorem executeStep_next_trace_step
    {impl : ExternalImpl} {s t : MachineState}
    (step : executeStep impl s = .next t) :
    (t.runtime.world = s.runtime.world ∧ t.runtime.trace = s.runtime.trace) ∨
    (∃ request waiting response,
      coreStep s = .external request waiting ∧
      impl.call request waiting.runtime = .ok response ∧
      t = resumeExternal request waiting response ∧
      t.runtime.trace =
        s.runtime.trace ++ #[{ name := request.name, args := request.args, result := response.value }] ∧
      t.runtime.world = response.world) := by
  unfold executeStep at step
  generalize hcore : coreStep s = res at step
  cases res with
  | next _ =>
      simp only [ExecResult.next.injEq] at step
      subst step
      exact Or.inl (coreStep_next_preserves_world_trace hcore)
  | done _ =>
      simp at step
  | external request waiting =>
      simp only at step
      cases hcall : impl.call request waiting.runtime with
      | error _ => simp [hcall] at step
      | ok response =>
          simp only [hcall, ExecResult.next.injEq] at step
          subst step
          obtain ⟨htrace, _, hworld⟩ := externalStep_appends_one_event (response := response) hcore
          exact Or.inr ⟨request, waiting, response, rfl, hcall, rfl, htrace, hworld⟩

/-- Terminating at `executeStep impl s = .done obs` (whether returning or faulting) preserves
`world` and `trace` from `s.runtime`. -/
theorem executeStep_done_preserves_world_trace
    {impl : ExternalImpl} {s : MachineState} {obs : Observation}
    (done : executeStep impl s = .done obs) :
    obs.world = s.runtime.world ∧ obs.trace = s.runtime.trace := by
  unfold executeStep at done
  cases hcore : coreStep s with
  | next _ => simp [hcore] at done
  | done _ =>
      simp only [hcore, ExecResult.done.injEq] at done
      subst done
      exact coreStep_done_preserves_world_trace hcore
  | external request waiting =>
      simp only [hcore] at done
      cases hcall : impl.call request waiting.runtime with
      | ok _ => simp [hcall] at done
      | error _ =>
          simp only [hcall, ExecResult.done.injEq] at done
          subst done
          exact coreStep_external_preserves_world_trace hcore

/-- Arbitrary `ExecSteps` preserve the initial `runtime.trace` as an exact prefix, with a
decomposition `internalSteps + suffix.size = n` counting internal steps and external events.
When no external events occur (`suffix.size = 0`), `runtime.world` is unchanged; no monotonicity
assumption on external `world` transitions is needed. -/
theorem execSteps_trace_decomposition
    {impl : ExternalImpl} {n : Nat} {start final : MachineState}
    (steps : ExecSteps impl n start final) :
    ∃ (suffix : Array ExternalEvent) (internalSteps : Nat),
      internalSteps + suffix.size = n ∧
      suffix.size ≤ n ∧
      final.runtime.trace = start.runtime.trace ++ suffix ∧
      (suffix.size = 0 → final.runtime.world = start.runtime.world) := by
  induction steps with
  | refl _ =>
      refine ⟨#[], 0, by simp, by simp, by simp, fun _ => rfl⟩
  | @step _ _ _ _ head _ ih =>
      obtain ⟨tailSuffix, tailInternal, hsum, _, htrace, hworld⟩ := ih
      rcases executeStep_next_trace_step head with ⟨hw, ht⟩ | ⟨req, _, resp, _, _, _, ht, _⟩
      · refine ⟨tailSuffix, tailInternal + 1, by omega, by omega, ?_, ?_⟩
        · rw [htrace, ht]
        · intro hzero
          exact (hworld hzero).trans hw
      · let event : ExternalEvent :=
          { name := req.name, args := req.args, result := resp.value }
        refine ⟨#[event] ++ tailSuffix, tailInternal, ?_, ?_, ?_, ?_⟩
        · simp only [Array.size_append, List.size_toArray, List.length_singleton]
          omega
        · simp only [Array.size_append, List.size_toArray, List.length_singleton]
          omega
        · rw [htrace, ht, Array.append_assoc]
        · intro hzero
          simp only [Array.size_append, List.size_toArray, List.length_singleton] at hzero
          omega

/-- Prefix preservation and exact internal/external step decomposition lifted to `ExecEvaluates`
(covering all terminated observations without assuming `world` monotonicity). -/
theorem execEvaluates_trace_decomposition
    {impl : ExternalImpl} {start : MachineState} {obs : Observation}
    (eval : ExecEvaluates impl start obs) :
    ∃ (count internalSteps : Nat) (suffix : Array ExternalEvent),
      internalSteps + suffix.size = count ∧
      suffix.size ≤ count ∧
      obs.trace = start.runtime.trace ++ suffix ∧
      (suffix.size = 0 → obs.world = start.runtime.world) := by
  obtain ⟨count, final, steps, done⟩ := eval
  obtain ⟨suffix, internalSteps, hsum, hle, htrace, hworld⟩ := execSteps_trace_decomposition steps
  obtain ⟨hdw, hdt⟩ := executeStep_done_preserves_world_trace done
  refine ⟨count, internalSteps, suffix, hsum, hle, hdt.trans htrace, fun hzero =>
    hdw.trans (hworld hzero)⟩

/-- Prefix preservation and exact internal/external event decomposition lifted to fuelled
`run fuel impl start = .done obs`, with sharp step bound `internalSteps + suffix.size < fuel`
and no `world` monotonicity assumption. -/
theorem run_done_trace_decomposition
    {fuel : Nat} {impl : ExternalImpl} {start : MachineState} {obs : Observation}
    (ran : run fuel impl start = .done obs) :
    ∃ (internalSteps : Nat) (suffix : Array ExternalEvent),
      internalSteps + suffix.size < fuel ∧
      suffix.size ≤ fuel ∧
      obs.trace = start.runtime.trace ++ suffix ∧
      (suffix.size = 0 → obs.world = start.runtime.world) := by
  obtain ⟨count, hlt, final, steps, done⟩ := SourceFuel.done_iff.mp ran
  obtain ⟨suffix, internalSteps, hsum, _, htrace, hworld⟩ := execSteps_trace_decomposition steps
  obtain ⟨hdw, hdt⟩ := executeStep_done_preserves_world_trace done
  refine ⟨internalSteps, suffix, by omega, by omega, hdt.trans htrace, fun hzero =>
    hdw.trans (hworld hzero)⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
