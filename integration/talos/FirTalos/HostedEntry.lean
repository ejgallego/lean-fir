import FirTalos.HostedReturn
import FirTalos.HostedBackend

/-!
# Entry to a compiled regular declaration

The source binder records the parameter pairs in reverse order. The
lowering pass restores declaration order before emitting numeric local
slots. Match both traversals against the same related input arrays.
-/

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open private checkedParamRows addDeclarationParams_checkedRows from FirTalos.HostedBackend

variable {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code}
  {input : SourceInput} {init : TargetInit} {am : AddrMap}
  {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {rows : LocalKinds}

/-- Successful lowering puts every parameter in its original input slot. -/
theorem parameter_order
    (unique : (decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (ok : addDeclarationParams mod.program decl = .ok rows) :
    rows.reverse.map Prod.fst = decl.params.toList.map (·.fvarId) := by
  rw [addDeclarationParams_checkedRows unique] at ok
  cases mapped : checkedParamRows mod.program decl decl.params.toList with
  | error => simp [mapped, Except.map] at ok
  | ok params =>
    simp [mapped, Except.map] at ok
    subst rows
    rw [List.reverse_reverse]
    generalize decl.params.toList = ps at mapped ⊢
    clear unique
    induction ps generalizing params with
    | nil =>
      simp [checkedParamRows, pure, Except.pure] at mapped
      subst params
      rfl
    | cons p ps ih =>
      unfold checkedParamRows at mapped
      rw [List.mapM_cons] at mapped
      cases one : checkedDeclarationParamKind mod.program decl p with
      | error => simp [one, bind, Except.bind] at mapped
      | ok k =>
        rw [one] at mapped
        change (checkedParamRows mod.program decl ps).bind
          (fun xs => .ok ((p.fvarId,k) :: xs)) = .ok params at mapped
        cases more : checkedParamRows mod.program decl ps with
        | error =>
          rw [more] at mapped
          simp [Except.bind] at mapped
        | ok rest =>
          have tail := ih rest more
          rw [more] at mapped
          simp [Except.bind] at mapped
          subst params
          simp [tail]

private theorem argument_slot {ps : List Spec.Param} {vs : List (Spec.Value .bits32)}
    {x : FVarId} {v : Spec.Value .bits32} {extra : LocalKinds}
    (order : rows.map Prod.fst = ps.map (·.fvarId))
    (unique : (ps.map fun p => p.fvarId.name).Nodup)
    (mem : (x, v) ∈ Spec.RC.pairs ps vs) :
    x.name ∈ ps.map (fun p => p.fvarId.name) ∧
      ∃ i, findFVar? (rows ++ extra) x = some i ∧ vs[i]? = some v := by
  induction ps generalizing rows vs with
  | nil => simp [Spec.RC.pairs] at mem
  | cons p ps ih =>
    cases vs with
    | nil => simp [Spec.RC.pairs] at mem
    | cons a vs =>
      cases rows with
      | nil => simp at order
      | cons r rows =>
        obtain ⟨y,k⟩ := r
        simp only [List.map_cons, List.cons.injEq] at order
        obtain ⟨rfl,tail⟩ := order
        simp only [List.map_cons, List.nodup_cons] at unique
        change (x,v) ∈ (p.fvarId,a) :: Spec.RC.pairs ps vs at mem
        rcases List.mem_cons.mp mem with eq | mem
        · cases eq
          exact ⟨by simp, 0, by simp [findFVar?], rfl⟩
        · obtain ⟨m,i,loc,read⟩ := ih tail unique.2 mem
          have ne : p.fvarId.name ≠ x.name := fun e => unique.1 (e.symm ▸ m)
          exact ⟨List.mem_cons_of_mem _ m, i+1,
            by simp [findFVar?, beq_eq_false_iff_ne.mpr ne, loc], read⟩

variable {ty : ImpureType} {source : Fir.Wasm.Module} {f : Wasm.Function}

def entryScope (decl : Spec.Decl) (input : SourceInput) (ty : ImpureType) :
    Spec.Scope .bits32 :=
  { env := (Spec.RC.pairs decl.params.toList input.args.toList).reverse, result := some ty }

def entryLocals (f : Wasm.Function) (init : TargetInit) : Wasm.Locals :=
  f.toLocals (init.args.toList.map fun c => physicalOfLane c.toLaneValue)

/-- The Talos callee frame of the actual adapted function, including its
zero-initialized local slots, implements every successful source lookup. -/
theorem entry_locals
    (order : fn.params.toList.map Prod.fst = decl.params.toList.map (·.fvarId))
    (unique : (decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (inputs : Spec.RC.Inputs decl.params.toList input.args.toList)
    (args : TraceRel (SpecValueRel am) init.args input.args)
    (adapted : FirTalos.function source fn = .ok f) :
    Nonempty (LocalImage am (entryScope decl input ty) (fun _ => True) fn (entryLocals f init)) := by
  refine ⟨⟨fun x => (findFVar? (fn.params.toList ++ fn.locals.toList) x).bind
      (fun i => init.args[i]?), ?_, ?_, ?_⟩⟩
  · have len : f.locals.length = fn.locals.size := by
      unfold FirTalos.function at adapted
      cases program : instructions source fn [] fn.body <;>
        simp [program, bind, Except.bind, pure, Except.pure] at adapted
      subst f
      simp
    have count := congrArg List.length order
    have equal := inputs.length
    simp only [List.length_map, Array.length_toList] at count equal
    simp only [entryLocals, Wasm.Function.toLocals, List.length_map, Array.length_toList,
      len, count, equal, args.1]
  · intro x v _ get
    obtain ⟨l,r,look,_⟩ := List.lookup_eq_some_iff.mp (Spec.need_ok get)
    have mem : (x,v) ∈ Spec.RC.pairs decl.params.toList input.args.toList := by
      rw [← List.mem_reverse]
      change (x,v) ∈ (entryScope decl input ty).env
      rw [look]
      simp
    obtain ⟨_,i,slot,read⟩ := argument_slot (extra := fn.locals.toList) order unique mem
    rw [Array.getElem?_toList] at read
    obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp read
    have bound := args.1.symm ▸ hi
    exact ⟨init.args[i]'bound, by simp [slot, bound], args.2 i bound hi⟩
  · intro x c get
    obtain ⟨i,slot,read⟩ := Option.bind_eq_some_iff.mp get
    obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp read
    exact ⟨i,slot,by simp [entryLocals, Wasm.Function.toLocals, hi]⟩

variable {oracle : Spec.ExternalOracle .bits32}

/-- Acceptance supplies both static checks and an empty startup schedule. -/
theorem accepted_start (accepted : Accepted mod entry) :
    Spec.checkModule .bits32 mod = true ∧ mod.initOrder = [] := by
  obtain ⟨accepted, _⟩ := accepted
  unfold Spec.checkTier1Ownership Spec.checkWith at accepted
  split at accepted
  · contradiction
  next passed =>
    cases cert : Spec.RC.certify true .bits32 mod entry with
    | error => simp [cert] at accepted
    | ok result => exact ⟨by simpa using passed, result.down.init⟩

/-- A function that an accepted run calls directly has no refined parameter. -/
theorem accepted_callee_unrefined (accepted : Accepted mod entry)
    {xs : Array (Spec.Value .bits32)} {rt now : Spec.Runtime .bits32} {n : Nat}
    {policy : Spec.ExclusivityPolicy .bits32} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {tail : Spec.Code} {frames : List (Spec.Frame .bits32)}
    {callee : Name} {args : Array Spec.Arg} {target : Spec.Decl}
    (reached : Spec.atTime mod policy oracle (Spec.start mod entry xs rt) n =
      .inr ⟨.code sc (.let d tail), frames, now⟩)
    (value : d.value = .fap callee args) (found : mod.program.findDecl? callee = some target) :
    ∀ p ∈ target.params, Fir.Wasm.erasedOnlyParameter mod.program target p = false :=
  Unrefined.unrefined_param accepted.2
    (Unrefined.direct_entered (accepted_start accepted).2 reached value) found

theorem regular_start
    (accepted : Accepted mod entry) (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular) (isCode : decl.value = .code body)
    (inputs : Spec.RC.Inputs decl.params.toList input.args.toList) :
    ∃ ty, ImpureType.ofExpr? decl.type = some ty ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) 2 =
        .inr ⟨.code (entryScope decl input ty) body, [], input.rt⟩ := by
  obtain ⟨checked,noInit⟩ := accepted_start accepted
  have wf := Spec.checkModule_sound checked
  have mem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have name : decl.name = entry := by
    simpa [Program.findDecl?] using Array.find?_some found
  have arity : decl.params.isEmpty = false := by
    have ok := wf.metadata decl mem
    simp [Spec.Module.validDecl, name, regular] at ok
    split_ifs at ok <;> first | contradiction | simpa [noInit] using ok
  have size : decl.params.size = input.args.size := by simpa using inputs.length
  have nonempty : input.args.isEmpty = false := by
    simpa [Array.isEmpty, size] using arity
  obtain ⟨t,_,result,_⟩ := wf.typed.declarations decl mem
  refine ⟨t,result,?_⟩
  simp [Spec.atTime, Spec.step, Spec.start, Spec.advance, Spec.initNext, Spec.invoke,
    noInit, found, Spec.need, inputs.bind, result, regular, nonempty, Spec.ensure, isCode,
    entryScope, bind, Except.bind, pure, Except.pure]

variable {caches : Array Name} {targets : Option (Array Spec.Decl)}

def entryContext (mod : Spec.Module) (fn : Fir.Wasm.Function)
    (caches : Array Name) (targets : Option (Array Spec.Decl)) : Fir.Wasm.Context :=
  { program := mod.program, localKinds := fn.params.toList ++ fn.locals.toList,
    cachedDeclarations := caches, closureCandidates? := targets }

private theorem bind_success {α β ε : Type} {v : Except ε α} {k : α → Except ε β} {b : β}
    (ok : (v >>= k) = .ok b) : ∃ a, v = .ok a ∧ k a = .ok b := by
  cases v with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

theorem regular_lower
    (unique : (decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (isCode : decl.value = .code body)
    (lowered : lowerDeclWithClosureCandidates mod.program caches targets decl = .ok (some fn)) :
    fn.params.toList.map Prod.fst = decl.params.toList.map (·.fvarId) ∧
    compileCode (entryContext mod fn caches targets) body = .ok fn.body := by
  unfold lowerDeclWithClosureCandidates at lowered
  rw [isCode] at lowered
  obtain ⟨rows,added,lowered⟩ := bind_success lowered
  obtain ⟨locals,_,lowered⟩ := bind_success lowered
  obtain ⟨refined,_,lowered⟩ := bind_success lowered
  obtain ⟨code,compiled,lowered⟩ := bind_success lowered
  split at lowered
  · simp [bind, Except.bind, pure, Except.pure] at lowered
    subst fn
    simpa [entryContext] using And.intro (parameter_order unique added) compiled
  · split at lowered
    · simp [bind, Except.bind, pure, Except.pure] at lowered
      subst fn
      simpa [entryContext] using And.intro (parameter_order unique added) compiled
    · contradiction

open FirTalos.Simulation FirTalos.HostedTrace

variable {tables : ClosureTables} {store : Wasm.Store Host}
  {observe : ConcreteExternalEvent → Option Observed}

def entryFrame (store : Wasm.Store Host) (f : Wasm.Function) (init : TargetInit) :
    StructuredWasmState Host :=
  ⟨store, .running (entryLocals f init) f.body, []⟩

/-- Enter an internal regular declaration from the source startup state
and the adapted function's callee frame. No intermediate frame or local
simulation witness is an input. -/
theorem regular_entry
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular) (isCode : decl.value = .code body)
    (lowered : lowerDeclWithClosureCandidates mod.program caches targets decl = .ok (some fn))
    (translated : FirTalos.function source fn = .ok f)
    (fresh : input.rt.trace = #[]) (emptyTrace : store.host.runtime.trace = #[])
    (world : init.world = input.rt.world) (atWorld : store.host.runtime.world = init.world)
    (heap : store.host.runtime.heap = init.state.mem)
    (start : StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs)
    (args : TraceRel (SpecValueRel am) init.args input.args)
    (budget : WithinCharge init.state.mem input.rt.heap) :
    ∃ st, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) 2 = .inr st ∧
      st.frames = [] ∧ st.rt = input.rt ∧
      CodeImage mod tables am (entryContext mod fn caches targets) source fn [] []
        (functionTerminal source fn) [] id (fun e a => observe e = some a) st (entryFrame store f init) := by
  obtain ⟨d,declFound,inputs⟩ := entryArgs.params
  rw [found] at declFound
  cases declFound
  obtain ⟨t,_,entered⟩ := regular_start (oracle := oracle) accepted found regular isCode inputs
  have unique := checkedModule_declarationParams_nodup (accepted_start accepted).1 found
  obtain ⟨order,compiled⟩ := regular_lower unique isCode lowered
  have locs := entry_locals (ty := t) order unique inputs args translated
  obtain ⟨program,programEq,definition⟩ := bind_success translated
  refine ⟨_,entered,rfl,rfl,?_,atWorld.trans world,rfl,entryScope decl input t,
    body,fn.body,program,entryLocals f init,am,rfl,compiled,programEq,?_,rfl,?_,?_,?_,locs⟩
  · simp [entryFrame, emptyTrace, fresh, TraceRel, publicObservedTrace, Spec.publicTrace]
  · simp [pure, Except.pure] at definition
    subst f
    rfl
  · exact fun _ _ h => h
  · simpa only [entryFrame, heap] using start.heap
  · simpa only [entryFrame, heap] using budget

variable {last : Spec.State .bits32} {sc : Spec.Scope .bits32} {x : FVarId} {n : Nat}

/-- A scalar return cannot fail the result-shape guard. The ownership
checker rules out all other failing return lookups or type checks. -/
theorem scalar_return
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (final : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr last)
    (ctrl : last.control = .code sc (.return x)) {t : ScalarType}
    (result : sc.result = some (.scalar t)) :
    KeepsResult sc ∧ ∃ v, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle last =
      .inr {last with control := .ret v} ∧ v.loc? = none := by
  have safe : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle last ≠
      .inl (.goesWrong last.rt.trace) := by
    intro stop
    have guard := evidence.preserved.guard _ _ final _ stop
    cases guard <;> simp at ctrl
    obtain ⟨rfl,rfl⟩ := ctrl
    rename_i _ _ ty kind _ _
    rw [result] at ty
    cases ty
    simp at kind
  have kept : KeepsResult sc := by
    intro t' eq
    rw [result] at eq
    cases eq
    simp
  have unmasked : ((ImpureType.scalar t) == .erased || (ImpureType.scalar t) == .void) = false := rfl
  refine ⟨kept,?_⟩
  simp only [Spec.step, Spec.advance, ctrl, Spec.runCode, Spec.Scope.get, Spec.need,
    result, Spec.checkedValue, unmasked, Bool.false_eq_true, ↓reduceIte,
    Spec.ensure, bind, Except.bind, pure, Except.pure] at safe ⊢
  cases read : sc.env.lookup x with
  | none => simp [read] at safe
  | some v =>
    cases check : v.matchesType (.scalar t) with
    | false => simp [read, check] at safe
    | true =>
      refine ⟨v,by simp [check],?_⟩
      cases v with
      | scalar | erased => rfl
      | object obj =>
        cases obj with
        | tagged => rfl
        | heap => contradiction

variable {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {behavior : HostedOutcome}

/-- Full local scalar return, from an adapted regular function's callee
frame. The source may take any number of covered steps. The target clock,
all intermediate code images, and the final return transition are derived. -/
theorem regular_scalar_return_refines {count : Nat} {t : ScalarType}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (fresh : input.rt.trace = #[]) (empty : input.base = []) (uncached : input.rt.globals = [])
    (small : SmallRun mod oracle entry input)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular) (isCode : decl.value = .code body)
    (lowered : lowerDeclWithClosureCandidates mod.program caches targets decl = .ok (some fn))
    (translated : FirTalos.function source fn = .ok f)
    (emptyTrace : store.host.runtime.trace = #[])
    (world : init.world = input.rt.world) (atWorld : store.host.runtime.world = init.world)
    (heap : store.host.runtime.heap = init.state.mem)
    (start : StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs)
    (args : TraceRel (SpecValueRel am) init.args input.args)
    (budget : WithinCharge init.state.mem input.rt.heap)
    (final : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (2 + count) = .inr last)
    (domain : ∀ i, i < count → ∀ s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (2 + i) = .inr s → LocalControl s)
    (ctrl : last.control = .code sc (.return x)) (result : sc.result = some (.scalar t))
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (imported : ImportedCallObservationLaw target.wasmModule hosts.env)
    (run : TraceRuns (returnMachine (fun _ => []) trap target.wasmModule hosts.env)
      hostedTrace hostedWorld (entryFrame store f init) behavior)
    (cut : Array Observed → Nat → ExhaustionWitness → Prop) :
    ∃ b, SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input b ∧
      Behavior.Refines Eq (ResultRel mod oracle (HeapRel tables)) cut
        (keepHost init (filterMapEvents observe init.world behavior)) b := by
  obtain ⟨st,sourceAt,root,rt,current⟩ :=
    regular_entry (oracle := oracle) (observe := observe) accepted entryArgs found regular isCode
      lowered translated fresh emptyTrace world atWorld heap start args budget
  obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted.tier1 entryArgs owned admissible
  obtain ⟨kept,v,step,immediate⟩ := scalar_return evidence final ctrl result
  exact CodeImage.local_return_refines (time := 0) accepted admissible entryArgs owned fresh
    empty small start sourceAt root (rt.symm ▸ uncached) current final domain ctrl kept step
    immediate adapted resolved imported rfl run cut

open private hostedLookupExport_source_fields adapted_export_lookup_source list_mapM_getElem?
  from FirTalos.HostedBackend

variable {entries : Array Name} {externals : ConcreteExternalImpl}

/-- Fetch the actual function at the definition index selected by Talos.
The physical index counts imports and uses the backend's name spelling. -/
theorem compiled_function
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry) :
    art.artifact.adapted.wasmModule.findExport (Fir.Wasm.Symbol.spelling entry) =
      some art.exportSymbol.functionIndex ∧
    art.exportSymbol.functionIndex =
      art.artifact.adapted.wasmModule.imports.length + art.exportSymbol.sourceIndex ∧
    ∃ f, art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f ∧
      FirTalos.function art.artifact.symbolic art.exportSymbol.symbolicFunction = .ok f := by
  obtain ⟨index,lookup,atSource,physical,offset,_⟩ := hostedLookupExport_source_fields art.exported
  have adapted := art.artifact.adaptedFromSource
  obtain ⟨i,_,_,idx⟩ := adapted_export_lookup_source adapted lookup
  have count := adapt_preserves_import_count adapted
  refine ⟨by rw [physical]; exact lookup, by simp [physical, offset, count, idx], ?_⟩
  obtain ⟨functions,mapped,layout⟩ := adapt_preserves_module_layout adapted
  have atList : art.artifact.symbolic.functions.toList[art.exportSymbol.sourceIndex]? =
      some art.exportSymbol.symbolicFunction := by simpa using atSource
  obtain ⟨f,location,translated⟩ := list_mapM_getElem? mapped atList
  exact ⟨f,by rw [layout]; exact location,translated⟩

/-- No filled constant slots. Keep the declarations, descriptors and
dispatch tables of the production store, installing the concrete input
memory and world in the host. -/
def entryStore (art : HostedArtifact) (init : TargetInit)
    (externals : ConcreteExternalImpl) : Wasm.Store Host :=
  let s := FirTalos.Concrete.initialStore art.symbolic art.adapted.wasmModule externals
  { s with host.runtime.heap := init.state.mem, host.runtime.world := init.world }

def exportRuns (artifact : HostedArtifact) (f : Wasm.Function)
    (init : TargetInit) (externals : ConcreteExternalImpl) (hosts : FirTalos.Concrete.ResolvedHosts)
    (trap : Nat → Wasm.Store Host → HostedOutcome) (behavior : HostedOutcome) : Prop :=
  TraceRuns (returnMachine (fun _ => []) trap artifact.adapted.wasmModule hosts.env)
    hostedTrace hostedWorld (entryFrame (entryStore artifact init externals) f init) behavior

/-- Specialize to the actual compiled artifact. The selected row must
still be the direct lowering, so a transformed body requires a separate
preservation proof. For any legal small input in this fragment, a charged
start exists. All charged related starts have a run and refine, including
when the caller did not choose the packed witness. -/
theorem compiled_scalar_return {count : Nat} {t : ScalarType} {slots : List Name}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (legal : LegalInput mod entry slots oracle (HeapRel tables) HostedAbiMatches art.abi input)
    (empty : input.base = []) (uncached : input.rt.globals = [])
    (small : SmallRun mod oracle entry input)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular) (isCode : decl.value = .code body)
    (direct : lowerDeclWithClosureCandidates mod.program caches targets decl =
      .ok (some art.exportSymbol.symbolicFunction))
    (final : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (2 + count) = .inr last)
    (domain : ∀ i, i < count → ∀ s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (2 + i) = .inr s → LocalControl s)
    (ctrl : last.control = .code sc (.return x)) (result : sc.result = some (.scalar t))
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (imported : ImportedCallObservationLaw art.artifact.adapted.wasmModule hosts.env)
    (externals : ConcreteExternalImpl) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (observe : ConcreteExternalEvent → Option Observed)
    (cut : TargetInit → Array Observed → Nat → ExhaustionWitness → Prop) :
    (∃ init, RelatedStart (HeapRel tables) art input init ∧
       WithinCharge init.state.mem input.rt.heap) ∧
    ∃ f, art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f ∧
      ∀ init, RelatedStart (HeapRel tables) art input init →
        (∃ behavior, exportRuns art.artifact f init externals hosts trap behavior) ∧
        (WithinCharge init.state.mem input.rt.heap → ∀ behavior,
          exportRuns art.artifact f init externals hosts trap behavior →
          ∃ b, SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input b ∧
            Behavior.Refines Eq (ResultRel mod oracle (HeapRel tables)) (cut init)
              (keepHost init (filterMapEvents observe init.world behavior)) b) := by
  obtain ⟨i,related,budget,_⟩ := HeapRel.roomy_start art legal small
  obtain ⟨_,_,f,selected,translated⟩ := compiled_function art
  refine ⟨⟨i,related,budget⟩,f,selected,?_⟩
  rintro init ⟨world,am,start,args⟩
  constructor
  · exact hostedTraceRuns_total imported _
  · intro charged behavior run
    exact regular_scalar_return_refines (store := entryStore art.artifact init externals)
      (trap := trap) accepted admissible legal.args legal.owned legal.trace empty uncached small
      found regular isCode direct translated rfl world rfl rfl start args charged final domain
      ctrl result art.artifact.adaptedFromSource resolved imported run (cut init)

end FirTalos.HostedSteps
