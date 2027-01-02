module

public import FirTalos.Binary.HostedCache
public import FirTalos.Binary.ReleaseInstalled
public import FirTalos.Binary.MarkerLoopRuns
public import FirTalos.Binary.MarkerStays
public import FirTalos.Binary.ImportlessLayout
import all FirTalos.Binary.LinkerCacheSet

/-!
# The helpers of the cache operation for objects in a compiled binary

The helper that the linker puts in the place of a cache operation calls two other functions: the one that reads the frontier,
and for an object the one that marks its graph. The first is in every binary as it was generated. The second is not: the linker
turns a call of the marker to itself at its end into a loop, and the marker has such a call when a closure of the program
captures an object. So the placed operation uses what the marker of the binary does (`Marking`), not which code it has. The
marker marks in every form in which the linker can ship it (`shipped_runs`), and the linker ships it when it replaces the
cache operation of an object (`MarkerResolved`).
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR
open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Concrete.ResidentAllocator FirTalos.ExecSteps FirTalos.ResidentMark
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open FirTalos.Binary.HelperStays (Resolved CacheSets IsCacheSet Moved Same Ship MarkerShips MarkerResolved)
open Fir.Wasm.Emit (TailCall.rewriteFunction)
open FirTalos.MarkerLoop (rewritten_same emitted_name mark_loop_kinds loop_runs resets_of_words)
open FirTalos.TailCallRefinement (wasmLocalInits wasmZeroValue)
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall)
open FirTalos.Linker (regl reglOne Rows HeapStart targets targetsOne targets_found defined_target instructions_cons)
open Fir.Wasm.Emit.ResidentAllocator (frontierName frontierFunction oomFrontierMark)
open Fir.Wasm.Emit.ResidentCache (cacheSetFunction markPersistentFunction markPersistentName
  objectParam)
open private adapted_body_eq cacheSetFunction_fields cacheSetFunction_body_object_adapted cacheSetFunction_body_object_floor_adapted
  from FirTalos.Binary.LinkerCacheSet

/-! ## The function that reads the frontier -/

/-- The function that reads the frontier is in every binary as it was generated, for the global that `HeapStart` names. -/
theorem frontier_ships {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) {g : Nat} (start : HeapStart art.linked g) :
    frontierFunction g ∈ art.linked.functions := by
  refine start.frontier ?_
  rw [(FirTalos.Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ success).2.2.1]
  simp [Fir.Wasm.Emit.ResidentLinker.allocatorExports]

/-- The same, in the form in which `stores_of_emitted` asks for it. -/
theorem frontier_installed {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact} {n : Wasm.Module}
    (success : compileBinaryArtifact program entries = .ok art) (r : Rows art.linked n) (closed : art.linked.imports = #[])
    {g : Nat} (start : HeapStart art.linked g) :
    ∃ front gFront, FirTalos.callIndex? art.linked (.declaration frontierName) = some front ∧
      FirTalos.function art.linked (frontierFunction g) = .ok gFront ∧ n.funcs[front]? = some gFront := by
  obtain ⟨i, f', index, found, made⟩ := found_by_name r closed (frontier_ships success start)
  exact ⟨i, f', index, made, found⟩

/-! ## The cache helper after linking -/

/-- Only a cache operation has a cache helper. -/
theorem cacheSet_operation {ordinal : Nat} {op : RuntimeOp} {floor : Option Nat} {f : Fir.Wasm.Function}
    (made : cacheSetFunction ordinal op floor = .ok f) : ∃ name kind, op = .cacheSet name kind := by
  unfold cacheSetFunction at made
  cases op <;> first
    | exact ⟨_, _, rfl⟩
    | (exfalso
       simp only [bind, Except.bind] at made
       repeat' split at made
       all_goals cases made)

/-- The cache helper in the output is the helper that is generated for the new place of the floor. It uses no other global. -/
theorem cacheSet_moved {ρ : Nat → Nat} {f h : Fir.Wasm.Function} {ordinal : Nat} {op : RuntimeOp} {floor : Option Nat}
    (moved : Moved ρ f h) (made : cacheSetFunction ordinal op floor = .ok f) : cacheSetFunction ordinal op (floor.map ρ) = .ok h := by
  obtain ⟨name, kind, rfl⟩ := cacheSet_operation made
  obtain ⟨_, params, results, locals, body⟩ := cacheSetFunction_fields made
  have named : f.name = Fir.Wasm.Emit.ResidentCache.cacheSetName ordinal := (FirTalos.Binary.HelperStays.cache_helper made).1
  have bare : h.locals = #[] := by
    have := moved.locals
    rw [locals] at this
    exact Array.toList_eq_nil_iff.mp (List.map_eq_nil_iff.mp this)
  have wf : (RuntimeOp.cacheSet name kind).abiWellFormed = true := by
    cases e : (RuntimeOp.cacheSet name kind).abiWellFormed with
    | true => rfl
    | false =>
      unfold cacheSetFunction at made
      simp [e, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at made
  obtain ⟨n₁, p₁, r₁, l₁, b₁⟩ := h
  have name' := moved.name
  have params' := moved.params
  have results' := moved.results
  have body' := moved.body
  dsimp only at name' params' results' body' bare
  subst bare
  rw [name', named, params', params, results', results, body', body]
  unfold cacheSetFunction
  simp only [wf, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Fir.Wasm.Function.mk.injEq]
  cases floor <;> cases kind.isObjectLike <;> simp [regl, reglOne]

/-! ## What the helper does -/

/-- The function that the cache helpers call for the graph of a constant does what was proved of the generated marker. -/
def Marking (out : Fir.Wasm.Module) (n : Wasm.Module) (ds : ClosureDescriptorTable) : Prop :=
  ∀ {tables : ClosureTables} {mark : Nat}, ds = tables.descriptors → FirTalos.callIndex? out (.declaration markPersistentName) = some mark →
    ∀ {st : Store Unit} {s t : MemoryState} {a : Word32}, Marks tables s a t → Visits n {} mark st s a t

/-- The generated helper does what `Stores` asks for when the function that it calls for the graph marks. This is
`stores_of_emitted` without the code of the marker. -/
theorem stores_of_visits {sm : Fir.Wasm.Module} {tables : ClosureTables} {n : Wasm.Module} {i g ordinal mark front : Nat} {name : Name}
    {kind : AbiKind} {floor : Option Nat} {f : Fir.Wasm.Function} {gf gFront : Wasm.Function} (object : kind.isObjectLike = true)
    (made : cacheSetFunction ordinal (.cacheSet name kind) floor = .ok f) (adapted : FirTalos.function sm f = .ok gf)
    (found : n.funcs[i]? = some gf) (closed : n.imports = [])
    (callMark : FirTalos.callIndex? sm (.declaration markPersistentName) = some mark)
    (visits : ∀ {st : Store Unit} {s t : MemoryState} {a : Word32}, Marks tables s a t → Visits n {} mark st s a t)
    (moves : floor ≠ none → FirTalos.callIndex? sm (.declaration frontierName) = some front ∧
      FirTalos.function sm (frontierFunction g) = .ok gFront ∧ n.funcs[front]? = some gFront) :
    Stores tables n i g floor := by
  intro s t b bits word tail at_ valid old res marks
  have outside (k : Nat) : n.imports[k]? = none := by rw [closed]; rfl
  have inside {k : Nat} {x : Wasm.Function} (h : n.funcs[k]? = some x) : n.funcs[k - n.imports.length]? = some x := by rw [closed]; exact h
  have marked := visits (st := b) marks b.mem [] ⟨res, .refl _⟩
  rw [show UInt32.ofNat (Word32.ofUInt32 bits).value = bits by simp [Word32.ofUInt32]] at marked
  obtain ⟨_, hP, hR, hL, _⟩ := cacheSetFunction_fields made
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hParams : gf.params.length = 1 := by rw [paramsEq, hP]; rfl
  have hLocals : gf.locals.map Wasm.ValueType.zero = [] := by rw [localsEq, hL]; rfl
  have hResults : gf.results.length = 1 := by rw [resultsEq, hR]; rfl
  cases floor with
  | none =>
    show TerminatesWith {} n i b (.i32 bits :: tail) fun final values => values = .i32 bits :: tail ∧
      ∃ mem, final = { b with mem := mem } ∧ Held b t mem
    have hBody : gf.body = [.localGet 0, .call mark, .localGet 0, .ret] ++ FirTalos.functionTerminal sm f :=
      adapted_body_eq adapted (cacheSetFunction_body_object_adapted object made callMark)
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at (outside i) (inside found)
    rw [hBody]
    simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw marked ?_
    rintro st' vs ⟨rfl, mem', rfl, held⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
      Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_ret_cons,
      FirTalos.Correctness.FunctionBodyPost, hResults, Wasm.Function.numParams, hParams,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    exact ⟨rfl, mem', rfl, held⟩
  | some x =>
    obtain ⟨callFront, adaptedFront, foundFront⟩ := moves (by simp)
    obtain ⟨oldFloor, floorAt⟩ := old x rfl
    show TerminatesWith {} n i b (.i32 bits :: tail) fun final values => values = .i32 bits :: tail ∧
      ∃ mem, final = { b with mem := mem, globals := { globals := b.globals.globals.set x (.i32 word) } } ∧ Held b t mem
    have hBody : gf.body =
        [.call front, .const oomFrontierMark, .eq,
          .iff 0 0
            [.localGet 0, .const 1, .and, .localGet 0, .eqz, .or, .iff 0 0 [] [.unreachable]]
            [.localGet 0, .call mark, .call front, .globalSet x],
          .localGet 0, .ret] ++ FirTalos.functionTerminal sm f :=
      adapted_body_eq adapted (cacheSetFunction_body_object_floor_adapted object made callMark callFront)
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at (outside i) (inside found)
    have hNeOom : word ≠ oomFrontierMark := validAlignedFrontier_ne_oomFrontierMark valid
    have first := frontier_runs (n := n) (b := b) (tail := []) adaptedFront (outside front) (inside foundFront) at_
    rw [hBody]
    simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    refine Wasm.wp_call_tw first ?_
    rintro st0 vs0 ⟨hSt0, rfl⟩
    rw [hSt0]
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hNeOom, ite_false]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
      Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw marked ?_
    rintro st' vs ⟨rfl, mem', rfl, held⟩
    have second := frontier_runs (n := n) (b := { b with mem := mem' }) (tail := []) adaptedFront (outside front) (inside foundFront) at_
    refine Wasm.wp_call_tw second ?_
    rintro st'' vs' ⟨hSt'', rfl⟩
    rw [hSt'']
    simp only [Wasm.wp_globalSet_cons, floorAt, Wasm.wp_nil, List.take_zero, List.drop_zero,
      List.nil_append, List.length_singleton, Nat.zero_lt_one, ↓reduceIte,
      List.getElem?_cons_zero, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
      hResults, Wasm.Function.numParams, hParams, List.take_succ_cons, List.drop_succ_cons]
    exact ⟨rfl, mem', rfl, held⟩

/-! ## The marker as it ships -/

/-- The adapter's function for a body that it reads. -/
theorem function_of_body {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {b : Wasm.Program}
    (ok : FirTalos.instructions sm f [] f.body = .ok b) :
    ∃ tf, FirTalos.function sm f = .ok tf ∧ tf.body = b ++ FirTalos.functionTerminal sm f := by
  have total : ∃ tf, FirTalos.function sm f = .ok tf := by
    unfold FirTalos.function
    rw [ok]
    exact ⟨_, rfl⟩
  obtain ⟨tf, made⟩ := total
  obtain ⟨b', ok', whole⟩ := function_preserves_body made
  cases ok.symm.trans ok'
  exact ⟨tf, made, whole⟩

/-- What ships has the signature of the function, and locals of the same types. -/
theorem ship_signature {f e : Fir.Wasm.Function} (ships : Ship f e) :
    e.name = f.name ∧ e.params = f.params ∧ e.results = f.results ∧ Linker.slots e.locals = Linker.slots f.locals := by
  rcases ships with same | ⟨f', one, two⟩
  · exact ⟨same.name, same.params, same.results, same.locals⟩
  · obtain ⟨name, params, results, locals⟩ := Fir.Wasm.Emit.TailCall.rewriteFunction_preservesHeader f'
    exact ⟨(two.name.trans name).trans one.name, (two.params.trans params).trans one.params,
      (two.results.trans results).trans one.results, (two.locals.trans (congrArg Linker.slots locals)).trans one.locals⟩

/-- The frame of a function that has the signature of the marker and locals of the same types. -/
theorem marker_frame {sm : Fir.Wasm.Module} {f e : Fir.Wasm.Function} {te : Wasm.Function} {ds : ClosureDescriptorTable}
    (emitted : markPersistentFunction ds = .ok f) (params : e.params = f.params) (results : e.results = f.results)
    (locals : Linker.slots e.locals = Linker.slots f.locals) (adapted : FirTalos.function sm e = .ok te) :
    te.params.length = 1 ∧ te.results.length = 0 ∧ te.locals.map Wasm.ValueType.zero = List.replicate 10 (.i32 0) := by
  obtain ⟨_, _, _, _, p, r, l⟩ := emitted_shape emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := function_preserves_signature adapted
  have kinds : e.locals.toList.map (fun x => FirTalos.abiKind x.2) = f.locals.toList.map (fun x => FirTalos.abiKind x.2) := by
    have := congrArg (List.map fun x : FVarId × Fir.Wasm.ValueType => FirTalos.valueType x.2) locals
    simpa [Linker.slots, Function.comp_def, FirTalos.abiKind] using this
  refine ⟨by rw [paramsEq, params]; simpa using p, by rw [resultsEq, results]; simpa using r, ?_⟩
  rw [localsEq, show e.locals.toList.map (FirTalos.abiKind ∘ Prod.snd) = f.locals.toList.map (fun x => FirTalos.abiKind x.2) from kinds,
    show f.locals.toList.map (fun x => FirTalos.abiKind x.2) = (f.locals.toList.map (·.2)).map FirTalos.abiKind by
      rw [List.map_map]; rfl, l]
  rfl

/-- The marker marks when its locals have other kinds of the same types. Its code can end in a call of itself. -/
theorem same_runs {host : Type} {module : Wasm.Module} {env : HostEnv host} {st : Store host} {sm : Fir.Wasm.Module}
    {f e : Fir.Wasm.Function} {te : Wasm.Function} {self : Nat} {tables : ClosureTables} {s t : MemoryState} {a : Word32}
    (emitted : markPersistentFunction tables.descriptors = .ok f) (same : Same f e)
    (adapted : FirTalos.function sm e = .ok te)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self)
    (notImport : module.imports[self]? = none) (found : module.funcs[self - module.imports.length]? = some te)
    (marks : Marks tables s a t) : Visits module env self st s a t := by
  obtain ⟨b, bOk, whole⟩ := function_preserves_body adapted
  rw [same.body, adapted_same same] at bOk
  obtain ⟨tr, made, wholeR⟩ := function_of_body bOk
  obtain ⟨params, results, locals_⟩ := marker_frame emitted same.params same.results same.locals adapted
  obtain ⟨dead, body⟩ := mark_adapted emitted made call
  have eq := List.append_cancel_right (wholeR.symm.trans body)
  exact generated_runs notImport found params results locals_ (by rw [whole, eq]) marks

/-- **The marker marks in every form in which it can ship**: as it was generated or after the linker's last pass, with or
without the loop, and with any kinds of its locals before and after that pass. -/
theorem shipped_runs {host : Type} {module : Wasm.Module} {env : HostEnv host} {st : Store host} {sm : Fir.Wasm.Module}
    {f e : Fir.Wasm.Function} {te : Wasm.Function} {self : Nat} {tables : ClosureTables} {s t : MemoryState} {a : Word32}
    (emitted : markPersistentFunction tables.descriptors = .ok f) (ships : Ship f e)
    (adapted : FirTalos.function sm e = .ok te)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self)
    (notImport : module.imports[self]? = none) (found : module.funcs[self - module.imports.length]? = some te)
    (marks : Marks tables s a t) : Visits module env self st s a t := by
  obtain ⟨_, sameParams, sameResults, sameLocals⟩ := ship_signature ships
  rcases ships with same | ⟨f', one, two⟩
  · exact same_runs emitted same adapted call notImport found marks
  cases tail : containsDirectSelfTailCall f' f'.body with
  | false =>
    rw [rewritten_same tail] at two
    exact same_runs emitted (one.trans two) adapted call notImport found marks
  | true =>
    obtain ⟨b, bOk, whole⟩ := function_preserves_body adapted
    rw [two.body, adapted_same two] at bOk
    obtain ⟨tr, made, wholeR⟩ := function_of_body bOk
    obtain ⟨params, results, locals_⟩ := marker_frame emitted sameParams sameResults sameLocals adapted
    obtain ⟨_, _, _, _, p, _, l⟩ := emitted_shape emitted
    have firsts : f'.locals.toList.map (·.1) = f.locals.toList.map (·.1) := by
      have := congrArg (List.map fun x : FVarId × Fir.Wasm.ValueType => x.1) one.locals
      simpa [Linker.slots, Function.comp_def] using this
    obtain ⟨dead, extra, body⟩ := mark_loop_kinds emitted one.name one.params one.body firsts tail made call
    have eq : b = [.loop 0 0 (FirTalos.MarkerLoop.markLoop self (wasmLocalInits f') tables.descriptors.toList dead ++ extra)] :=
      List.append_cancel_right (wholeR.symm.trans body)
    have ten : f'.locals.size = 10 := by
      have := congrArg List.length one.locals
      have size : f.locals.size = 10 := by simpa using congrArg List.length l
      simpa [Linker.slots, size] using this
    have reset := resets_of_words f' (by rw [one.params]; exact p) ten fun j fvar kind look => by
      have here : (Linker.slots f'.locals)[j]? = some (fvar, kind.valueType) := by simp [Linker.slots, look]
      rw [one.locals] at here
      obtain ⟨⟨x, k⟩, there, eq⟩ : ∃ y, f.locals[j]? = some y ∧ (y.1, y.2.valueType) = (fvar, kind.valueType) := by
        simpa [Linker.slots] using here
      have mem : k ∈ f.locals.toList.map (·.2) :=
        List.mem_map.mpr ⟨(x, k), Array.mem_toList_iff.mpr (Array.mem_of_getElem? there), rfl⟩
      rw [l] at mem
      cases List.eq_of_mem_replicate mem
      have word : kind.valueType = .i32 := (congrArg Prod.snd eq).symm
      cases kind <;> first | rfl | cases word
    exact loop_runs reset notImport found params results locals_ (by rw [whole, eq]; rfl) marks

/-- A module whose marker ships has a marker that marks. -/
theorem marking_of_ships {out : Fir.Wasm.Module} {n : Wasm.Module} {ds : ClosureDescriptorTable} (r : Rows out n)
    (closed : out.imports = #[]) (ships : MarkerShips out ds) : Marking out n ds := by
  obtain ⟨fm, e, made, mem, ship⟩ := ships
  obtain ⟨i, te, index, here, adapted⟩ := found_by_name r closed mem
  rw [ship.name, emitted_name made] at index
  have empty : n.imports = [] := by rw [r.imports, closed]; rfl
  intro tables mark eq index' st s t a marks
  cases index.symm.trans index'
  subst eq
  exact shipped_runs made ship adapted index (by rw [empty]; rfl) (by rw [empty]; exact here) marks

/-! ## The placed operation -/

/-- A row of the table of a module without imports is not the call of an operation. -/
theorem hit_replaced {s out : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (closed : out.imports = #[])
    {op : RuntimeOp} {j k : Nat} {q : Wasm.Program} (target : FirTalos.callIndex? s (.runtime op) = some k)
    (hit : (FirTalos.Linker.table s out c ρ).code j k q) : c (.runtime op) ≠ [.call (.runtime op)] := by
  intro same
  obtain ⟨_, g, t, L, _, _, _, index, _, code⟩ := hit
  cases target_operation target index
  rw [same] at code
  simp only [regl, reglOne] at code
  obtain ⟨a, as, one, _, rfl⟩ := instructions_cons code
  rw [FirTalos.instruction] at one
  split at one
  · next i there => simp [FirTalos.callIndex?, FirTalos.findImportTarget?, closed] at there
  · cases one

/-- **Every compiled binary**: there is one code of the linker for which the cache operations are replaced by the calls of
their helpers, and for which the marker ships when the cache operation of an object is replaced. -/
theorem compiled_marker_resolved {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) :
    ∃ (c : FirTalos.Linker.Code) (ρ : Nat → Nat), Resolved CacheSets IsCacheSet art.linked c ρ ∧ MarkerResolved art.linked c := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link success
  obtain ⟨_, _, _, _, c, ρ, _, _, _, caches, marker⟩ := FirTalos.Binary.HelperStays.link_counts_caches_marked rfl link
  exact ⟨c, ρ, caches, marker⟩

/-- **The marker is in every compiled binary that stores an object constant**, in a form in which the linker ships it: a row
of the table for the cache operation of an object is the call of a helper, and the helper calls the marker. -/
theorem marker_shipped {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rs : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rs decoded)
    {s : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (resolved : Resolved CacheSets IsCacheSet art.linked c ρ)
    (marked : MarkerResolved art.linked c) {j k : Nat} {name : Name} {kind : AbiKind} {q : Wasm.Program}
    (object : kind.isObjectLike = true) (target : FirTalos.callIndex? s (.runtime (.cacheSet name kind)) = some k)
    (hit : (FirTalos.Linker.table s art.linked c ρ).code j k q) : MarkerShips art.linked art.source.closureDescriptors := by
  have r := decoded_rows d
  obtain ⟨i, f, e, rfl, ⟨ordinal, floor, _, _, eq, _, made, _⟩, found, moved⟩ :=
    operation_hit r d.closed resolved ⟨name, kind, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, _, _, call⟩; exact call) target hit
  cases eq
  have made := cacheSet_moved moved made
  obtain ⟨gf, _, adapted⟩ := r.row i e found
  obtain ⟨mark, callMark⟩ : ∃ mark, FirTalos.callIndex? art.linked (.declaration markPersistentName) = some mark := by
    have code := adapted
    unfold FirTalos.function at code
    obtain ⟨p, code, _⟩ := FirTalos.Linker.bind_ok code
    refine targets_found _ _ _ code _ ?_
    rw [(cacheSetFunction_fields made).2.2.2.2]
    cases floor <;> simp [object, targets, targetsOne]
  obtain ⟨n, lt, eq, _⟩ := defined_target callMark (by simp [d.closed])
  injection eq with named
  rcases marked (.cacheSet name kind) object with same | ships
  · exact absurd same (hit_replaced d.closed target hit)
  · rw [← (FirTalos.Binary.ClosureTables.compiled success).1]
    exact ships ⟨_, Array.getElem_mem lt, named.symm⟩

/-- **The cache operation of every compiled binary, for a constant that is an object.** The linker puts the call of a generated
helper in its place, and the helper calls the marker that the linker ships. `marked` is not a premise about the program:
`link_counts_caches_marked` gives it together with `resolved`, for the same code `c`. Of the module there remains to be shown
that the relation leaves the floor of the helper that the code calls free (`floating`). `compiled_cacheSet_object` shows it.
The binary may have another name `name'` for the constant than the host. -/
theorem operation_cacheSet_object_placed {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rs : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rs decoded)
    {s : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (resolved : Resolved CacheSets IsCacheSet art.linked c ρ)
    (marked : MarkerResolved art.linked c)
    {V : Type} {m : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {z : Shape} {j k start g : Nat} {imp : ImportDecl} {name name' : Name} {kind : AbiKind}
    {q : Wasm.Program} (object : kind.isObjectLike = true) (heap : HeapStart art.linked g)
    (writing : Writing R HostedExhausted start g) (recording : Recording R)
    (low : ∀ {a b}, R a b → heapBase ≤ a.host.runtime.heap.heapCursor)
    (table : ∀ {a b}, R a b → a.host.closureDescriptors = art.source.closureDescriptors)
    (floating : ∀ {x ordinal : Nat} {h : Fir.Wasm.Function}, h ∈ art.linked.functions →
      cacheSetFunction ordinal (.cacheSet name' kind) (some x) = .ok h →
      c (.runtime (.cacheSet name' kind)) = [.call (.declaration h.name)] → Floating R (some x))
    (target : FirTalos.callIndex? s (.runtime (.cacheSet name' kind)) = some k)
    (hit : (FirTalos.Linker.table s art.linked c ρ).code j k q)
    (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.cacheSet name kind) (cacheSetFn name kind))) :
    Operation m (FirTalos.Binary.CompiledTransport.translated art.linked rs) env R view full HostedExhausted z k q := by
  have r := decoded_rows d
  have marker : Marking art.linked (FirTalos.Binary.CompiledTransport.translated art.linked rs) art.source.closureDescriptors :=
    marking_of_ships r d.closed (marker_shipped success d resolved marked object target hit)
  obtain ⟨i, f, e, rfl, ⟨ordinal, floor, _, _, eq, _, made, _⟩, found, moved, code⟩ :=
    operation_hit_calls r d.closed resolved ⟨name', kind, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, _, _, call⟩; exact call) target hit
  cases eq
  have made := cacheSet_moved moved made
  obtain ⟨gf, here, adapted⟩ := r.row i e found
  have empty : (FirTalos.Binary.CompiledTransport.translated art.linked rs).imports = [] := by rw [r.imports, d.closed]; rfl
  obtain ⟨mark, callMark⟩ : ∃ mark, FirTalos.callIndex? art.linked (.declaration markPersistentName) = some mark := by
    have code := adapted
    unfold FirTalos.function at code
    obtain ⟨p, code, _⟩ := FirTalos.Linker.bind_ok code
    refine targets_found _ _ _ code _ ?_
    rw [(cacheSetFunction_fields made).2.2.2.2]
    cases floor <;> simp [object, targets, targetsOne]
  obtain ⟨front, gFront, callFront, adaptedFront, foundFront⟩ := frontier_installed success r d.closed heap
  refine operation_cacheSet_object_linked (floor := floor.map ρ) object writing recording ?_ low (fun rel => table rel) ?_ empty
    (FirTalos.Binary.BinaryModel.translated_emitted d) here imported one host
  · cases floor with
    | none => exact ⟨fun _ h => (nomatch h), fun _ rel => rel⟩
    | some x => exact floating (Array.mem_of_getElem? found) made (by rw [moved.name]; exact code)
  · intro tables eq
    exact stores_of_visits object made adapted here empty callMark (marker eq callMark) fun _ => ⟨callFront, adaptedFront, foundFront⟩

end FirTalos.Linking
