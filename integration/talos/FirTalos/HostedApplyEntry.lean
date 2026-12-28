import Batteries.Tactic.OpenPrivate
import FirTalos.HostedApplyRows
import FirTalos.HostedGeneralClosureUnder

/-!
# The apply functions in the target

`ApplyEntry` collects what the target knows about the function `apply_n`.
`apply_enter` is the call: the closure and the arguments are on the stack, and
the function starts with them in its parameters.

An apply function has no source code. Its locals are described as the locals of
a declaration with the parameters `applyDecl n`, so the lemmas for closure sites
hold for its rows as well.
-/

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private split_program from FirTalos.HostedContinuation

/-- The parameters of `apply_n`: the closure and its arguments. -/
def applyIds (n : Nat) : List FVarId := applyClosureId :: (List.range n).map applyArgId

/-- A declaration with these parameters. It stands for the source view of the locals only. -/
def applyDecl (n : Nat) : Spec.Decl :=
  { name := applyName n, levelParams := [], type := LCNF.ImpureType.tobject, inlineAttr? := none
    params := ((applyIds n).map fun x => ⟨x, x.name, LCNF.ImpureType.tobject, false⟩).toArray
    value := .code (.unreach LCNF.ImpureType.tobject) }

/-- The locals of `apply_n` in terms of source values. -/
def applyScope (n : Nat) (f : Spec.Value .bits32) (args : Array (Spec.Value .bits32)) : Spec.Scope .bits32 :=
  { env := (Spec.RC.pairs (applyDecl n).params.toList (f :: args.toList)).reverse, result := some .tobject }

theorem applyArgId_inj {i j : Nat} (same : applyArgId i = applyArgId j) : i = j := by
  simpa [applyArgId] using same

theorem applyIds_nodup (n : Nat) : ((applyIds n).map (·.name)).Nodup := by
  unfold applyIds
  rw [List.map_cons, List.nodup_cons]
  constructor
  · simp [applyClosureId, applyArgId]
  · rw [List.map_map, List.nodup_map_iff (fun i j same => by simpa [applyArgId] using same)]
    exact List.nodup_range

private theorem ids_eq (n : Nat) : (applyDecl n).params.toList.map (·.fvarId) = applyIds n := by
  simp [applyDecl, Function.comp_def]

private theorem pairs_eq {n : Nat} {vs : List (Spec.Value .bits32)} :
    Spec.RC.pairs (applyDecl n).params.toList vs = (applyIds n).zip vs := by
  unfold Spec.RC.pairs
  rw [← ids_eq, List.zip_map_left]
  apply List.map_congr_left
  intro p _
  rfl

private theorem keys_sublist {α : Type} : ∀ (ids : List FVarId) (vs : List α), ((ids.zip vs).map Prod.fst).Sublist ids
  | [], _ => .slnil
  | _ :: _, [] => List.nil_sublist _
  | x :: ids, _ :: vs => (keys_sublist ids vs).cons_cons x

private theorem lookup_zip {α : Type} : ∀ {ids : List FVarId} {vs : List α} {i : Nat} {x : FVarId} {v : α},
    ids.Nodup → ids[i]? = some x → vs[i]? = some v → (ids.zip vs).reverse.lookup x = some v := by
  intro ids vs i x v unique atId atValue
  have mem : (x, v) ∈ (ids.zip vs).reverse := by
    rw [List.mem_reverse]
    exact List.mem_of_getElem? (i := i) (by rw [List.getElem?_zip_eq_some]; exact ⟨atId, atValue⟩)
  have keys : ((ids.zip vs).reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse, List.nodup_reverse]
    exact unique.sublist (keys_sublist _ _)
  generalize (ids.zip vs).reverse = l at mem keys
  induction l with
  | nil => cases mem
  | cons p l ih =>
    obtain ⟨y, w⟩ := p
    rw [List.map_cons, List.nodup_cons] at keys
    rcases List.mem_cons.mp mem with here | rest
    · cases here; simp
    · have ne : x ≠ y := by
        rintro rfl
        exact keys.1 (List.mem_map.mpr ⟨_, rest, rfl⟩)
      rw [List.lookup_cons]
      have : (x == y) = false := beq_eq_false_iff_ne.mpr ne
      rw [this]
      exact ih rest keys.2

private theorem ids_nodup (n : Nat) : (applyIds n).Nodup := (applyIds_nodup n).of_map _

theorem applyScope_closure {n : Nat} {f : Spec.Value .bits32} {args : Array (Spec.Value .bits32)} :
    (applyScope n f args).get applyClosureId = .ok f := by
  unfold Spec.Scope.get applyScope
  rw [pairs_eq, lookup_zip (i := 0) (ids_nodup n) (x := applyClosureId) (v := f) rfl rfl]
  rfl

theorem applyScope_arg {n i : Nat} {f v : Spec.Value .bits32} {args : Array (Spec.Value .bits32)}
    (inside : i < n) (at_ : args[i]? = some v) : (applyScope n f args).get (applyArgId i) = .ok v := by
  unfold Spec.Scope.get applyScope
  rw [pairs_eq, lookup_zip (i := i + 1) (ids_nodup n) (x := applyArgId i) (v := v)
    (by simp [applyIds, inside]) (by simpa using at_)]
  rfl

/-- The function `apply_n` in the target. -/
structure ApplyEntry (mod : Spec.Module) (art : HostedArtifact) (targets : Array Spec.Decl) (n : Nat) where
  idx : Nat
  fWasm : Wasm.Function
  prog : Wasm.Program
  symAt : art.symbolic.functions[idx]? = some (applyFunction mod.program targets n)
  noImport : findImportTarget? art.symbolic (.declaration (applyName n)) = none
  callId : callIndex? art.symbolic (.declaration (applyName n)) = some (art.symbolic.imports.size + idx)
  noWasmImport : art.adapted.wasmModule.imports[art.symbolic.imports.size + idx]? = none
  funcAt : art.adapted.wasmModule.funcs[idx]? = some fWasm
  adaptedFn : FirTalos.function art.symbolic (applyFunction mod.program targets n) = .ok fWasm
  emitted : instructions art.symbolic (applyFunction mod.program targets n) []
    (applyFunction mod.program targets n).body = .ok prog
  bodyEq : fWasm.body = prog ++ functionTerminal art.symbolic (applyFunction mod.program targets n)

theorem ApplyEntry.params {mod : Spec.Module} {art : HostedArtifact} {targets : Array Spec.Decl} {n : Nat}
    (e : ApplyEntry mod art targets n) : e.fWasm.numParams = n + 1 ∧ e.fWasm.results.length = 1 := by
  have adapted := e.adaptedFn
  unfold FirTalos.function at adapted
  rw [e.emitted] at adapted
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at adapted
  rw [← adapted]
  constructor
  · simp [Wasm.Function.numParams, applyFunction]
  · simp [applyFunction]

private theorem find_slot {α : Type} : ∀ {l : List (FVarId × α)} {i : Nat} {x : FVarId} {a : α},
    (l.map (·.1.name)).Nodup → l[i]? = some (x, a) → findFVar? l x = some i := by
  intro l
  induction l with
  | nil => intro i x a _ at_; cases at_
  | cons p l ih =>
    intro i x a unique at_
    obtain ⟨y, b⟩ := p
    rw [List.map_cons, List.nodup_cons] at unique
    cases i with
    | zero => cases at_; simp [findFVar?]
    | succ i =>
      have at_ : l[i]? = some (x, a) := by simpa using at_
      have ne : (y.name == x.name) = false := by
        rw [beq_eq_false_iff_ne]
        intro same
        exact unique.1 (List.mem_map.mpr ⟨_, List.mem_of_getElem? at_, same.symm⟩)
      simp [findFVar?, ne, ih unique.2 at_]

theorem ApplyEntry.locals {mod : Spec.Module} {art : HostedArtifact} {targets : Array Spec.Decl} {n : Nat}
    (e : ApplyEntry mod art targets n) : e.fWasm.locals.length = 2 := by
  have adapted := e.adaptedFn
  unfold FirTalos.function at adapted
  rw [e.emitted] at adapted
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at adapted
  rw [← adapted]
  simp [applyFunction]

/-- The slots of `apply_n`. -/
theorem apply_slots {program : ImpureProgram} {targets : Array Spec.Decl} (n : Nat) :
    findFVar? ((applyFunction program targets n).params.toList ++ (applyFunction program targets n).locals.toList)
      applyClosureId = some 0 ∧
    findFVar? ((applyFunction program targets n).params.toList ++ (applyFunction program targets n).locals.toList)
      applyResultId = some (n + 1) ∧
    findFVar? ((applyFunction program targets n).params.toList ++ (applyFunction program targets n).locals.toList)
      applyErasedId = some (n + 2) ∧
    ∀ i < n, findFVar? ((applyFunction program targets n).params.toList ++
      (applyFunction program targets n).locals.toList) (applyArgId i) = some (i + 1) := by
  have all : (applyFunction program targets n).params.toList ++ (applyFunction program targets n).locals.toList =
      (applyClosureId, .tobject) :: ((List.range n).map (fun i => (applyArgId i, AbiKind.tobject)) ++
        [(applyResultId, .tobject), (applyErasedId, .erased)]) := by
    simp [applyFunction, Array.toList_append]
  have unique : (((applyFunction program targets n).params.toList ++
      (applyFunction program targets n).locals.toList).map (·.1.name)).Nodup := by
    rw [all]
    have ids := applyIds_nodup n
    unfold applyIds at ids
    rw [List.map_cons, List.nodup_cons, List.map_map] at ids
    rw [List.map_cons, List.map_append, List.nodup_cons, List.nodup_append, List.map_map]
    refine ⟨?_, ids.2, by simp [applyResultId, applyErasedId], ?_⟩
    · simp [applyClosureId, applyArgId, applyResultId, applyErasedId]
    · simp [applyArgId, applyResultId, applyErasedId]
  refine ⟨find_slot (a := .tobject) unique ?_, find_slot (a := .tobject) unique ?_, find_slot (a := .erased) unique ?_,
    fun i lt => find_slot (a := .tobject) unique ?_⟩ <;> rw [all]
  · rfl
  · rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
  · rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
  · rw [List.getElem?_cons_succ, List.getElem?_append_left (by simpa using lt)]; simp [lt]

/-- **Calling `apply_n`.** -/
theorem apply_enter {mod : Spec.Module} {art : HostedArtifact} {targets : Array Spec.Decl} {n : Nat}
    (e : ApplyEntry mod art targets n)
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host} {ls : Wasm.Locals} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} {time : Nat} {a : Word32} {fields : List Word32} (count : fields.length = n)
    {am : AddrMap} {f : Spec.Value .bits32} {args : Array (Spec.Value .bits32)}
    (closure : SpecValueRel am (.word32 a) f)
    (values : TraceRel (SpecValueRel am) (fields.map ConcreteValue.word32).toArray args)
    (reached : atTime (returnMachine cache trap art.adapted.wasmModule env) initial time =
      .inr ⟨store, .running { ls with values := (fieldValues (a :: fields)).reverse }
        (.call (art.symbolic.imports.size + e.idx) :: rest), frames⟩) :
    ∃ out : Wasm.Locals, out.values = [] ∧ out.params.length + out.locals.length = n + 3 ∧
      out.get 0 = some (objectArg a) ∧ (∀ (i : Nat) (w : Word32), fields[i]? = some w → out.get (i + 1) = some (objectArg w)) ∧
      Nonempty (LocalImage am (applyScope n f args) (fun _ => True) (applyFunction mod.program targets n) out) ∧
      atTime (returnMachine cache trap art.adapted.wasmModule env) initial (time + 1) =
        .inr ⟨store, .running out (e.prog ++ functionTerminal art.symbolic (applyFunction mod.program targets n)),
          .call 1 [] { ls with values := (fieldValues (a :: fields)).reverse } rest :: frames⟩ := by
  have imports := adapt_preserves_import_count art.adaptedFromSource
  have index : art.symbolic.imports.size + e.idx - art.adapted.wasmModule.imports.length = e.idx := by
    rw [imports]; omega
  have len : (fieldValues (a :: fields)).reverse.length = e.fWasm.numParams := by
    simp [fieldValues, e.params.1, count]
  have take : ((fieldValues (a :: fields)).reverse.take e.fWasm.numParams).reverse = fieldValues (a :: fields) := by
    rw [← len, List.take_length, List.reverse_reverse]
  have drop : (fieldValues (a :: fields)).reverse.drop e.fWasm.numParams = [] := by rw [← len, List.drop_length]
  have argCount : args.size = n := by have := values.1; simp at this; omega
  have slot : ∀ (i : Nat) (w : Word32), (a :: fields)[i]? = some w →
      (e.fWasm.toLocals (fieldValues (a :: fields))).get i = some (objectArg w) := by
    intro i w at_
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    have at' : (fieldValues (a :: fields))[i]? = some (objectArg w) := by
      unfold fieldValues; rw [List.getElem?_map, at_]; rfl
    have inside' : i < (fieldValues (a :: fields)).length := by simpa [fieldValues] using inside
    simp only [Wasm.Function.toLocals, Wasm.Locals.get, inside', ↓reduceIte, at']
  refine ⟨e.fWasm.toLocals (fieldValues (a :: fields)), rfl, ?_, slot 0 a rfl,
    fun i w at_ => slot (i + 1) w (by simpa using at_), ?_, ?_⟩
  · have locals := e.locals
    simp [Wasm.Function.toLocals, fieldValues, count, locals]
  · have made := callee_entry_locals (am := am) (decl := applyDecl n) (ty := .tobject)
      (fn := applyFunction mod.program targets n) (cs := (a :: fields).map ConcreteValue.word32)
      (bs := f :: args.toList) (by
        rw [ids_eq]
        simp [applyFunction, applyIds, Array.toList_append, Function.comp_def]) (by
        have := applyIds_nodup n
        rw [← ids_eq, List.map_map] at this
        exact this) (by simp [applyDecl, applyIds, argCount]) (by
        refine ⟨by have := values.1; simpa using this, fun i left right => ?_⟩
        cases i with
        | zero => simpa using closure
        | succ i =>
          have := values.2 i (by simpa using left) (by simpa using right)
          simpa using this) e.adaptedFn
    have same : ((a :: fields).map ConcreteValue.word32).map (fun c => physicalOfLane c.toLaneValue) =
        fieldValues (a :: fields) := by rw [List.map_map]; rfl
    rw [same] at made
    exact made
  · rw [atTime_succ, reached]
    simp only [returnMachine, targetStepWithTerminal, e.noWasmImport, index, e.funcAt, take, drop, e.params.2, e.bodyEq]

end FirTalos.HostedSteps
