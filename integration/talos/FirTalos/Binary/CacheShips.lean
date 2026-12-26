import FirTalos.Binary.HostedCache
import FirTalos.Binary.ReleaseInstalled

/-!
# The helpers of the cache operation for objects in a compiled binary

The helper that the linker puts in the place of a cache operation calls two other functions: the one that reads the frontier,
and for an object the one that marks its graph. The first is in every binary as it was generated. The second is not: the linker
turns a call of the marker to itself at its end into a loop, and the marker has such a call when a closure of the program
captures an object. So the placed operation asks what the marker of the binary does (`Marking`), not which code it has.
-/

set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR
open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Concrete.ResidentAllocator FirTalos.ExecSteps FirTalos.ResidentMark
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open FirTalos.Binary.HelperStays (Resolved CacheSets IsCacheSet Moved)
open FirTalos.Linker (regl reglOne Rows HeapStart targets targetsOne targets_found)
open Fir.Wasm.Emit.ResidentAllocator (frontierName frontierFunction oomFrontierMark)
open private cacheSetFunction markPersistentFunction markPersistentName objectParam from Fir.Wasm.Emit.ResidentCache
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

/-- A module that has the generated marker marks. -/
theorem marking_of_generated {out : Fir.Wasm.Module} {n : Wasm.Module} {ds : ClosureDescriptorTable} {mark : Nat}
    {fm : Fir.Wasm.Function} {gm : Wasm.Function} (closed : n.imports = []) (made : markPersistentFunction ds = .ok fm)
    (adapted : FirTalos.function out fm = .ok gm) (index : FirTalos.callIndex? out (.declaration markPersistentName) = some mark)
    (found : n.funcs[mark]? = some gm) : Marking out n ds := by
  intro tables mark' eq index' st s t a marks
  cases index.symm.trans index'
  subst eq
  exact mark_runs made adapted index (by rw [closed]; rfl) (by rw [closed]; exact found) marks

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

/-! ## The placed operation -/

/-- **The cache operation of every compiled binary, for a constant that is an object.** The linker puts the call of a generated
helper in its place. Of the module there remain to be shown that its marker marks (`marker`) and that the relation leaves the
floor of the helper free (`floating`). -/
theorem operation_cacheSet_object_placed {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rs : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rs decoded)
    {s : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (resolved : Resolved CacheSets IsCacheSet art.linked c ρ)
    {V : Type} {m : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {z : Shape} {j k start g : Nat} {imp : ImportDecl} {name : Name} {kind : AbiKind}
    {q : Wasm.Program} (object : kind.isObjectLike = true) (heap : HeapStart art.linked g)
    (writing : Writing R HostedExhausted start g) (recording : Recording R)
    (low : ∀ {a b}, R a b → heapBase ≤ a.host.runtime.heap.heapCursor)
    (table : ∀ {a b}, R a b → a.host.closureDescriptors = art.source.closureDescriptors)
    (marker : Marking art.linked (FirTalos.Binary.CompiledTransport.translated art.linked rs) art.source.closureDescriptors)
    (floating : ∀ {x ordinal : Nat} {h : Fir.Wasm.Function}, h ∈ art.linked.functions →
      cacheSetFunction ordinal (.cacheSet name kind) (some x) = .ok h → Floating R (some x))
    (target : FirTalos.callIndex? s (.runtime (.cacheSet name kind)) = some k)
    (hit : (FirTalos.Linker.table s art.linked c ρ).code j k q)
    (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.cacheSet name kind) (cacheSetFn name kind))) :
    Operation m (FirTalos.Binary.CompiledTransport.translated art.linked rs) env R view full HostedExhausted z k q := by
  have r := decoded_rows d
  obtain ⟨i, f, e, rfl, ⟨ordinal, floor, _, _, eq, _, made, _⟩, found, moved⟩ :=
    operation_hit r d.closed resolved ⟨name, kind, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, _, _, call⟩; exact call) target hit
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
    | some x => exact floating (Array.mem_of_getElem? found) made
  · intro tables eq
    exact stores_of_visits object made adapted here empty callMark (marker eq callMark) fun _ => ⟨callFront, adaptedFront, foundFront⟩

end FirTalos.Linking
