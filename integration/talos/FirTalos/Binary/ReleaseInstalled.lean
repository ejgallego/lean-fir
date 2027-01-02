module

public import FirTalos.Binary.HostedDecrement
public import FirTalos.Binary.DecrementPlaced
public import FirTalos.Binary.OperationHit
public import FirTalos.Binary.LinkerStart
public import FirTalos.Binary.LinkerTable
public import FirTalos.Binary.BinaryModel
import all FirTalos.HostedBackend
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentAllocator

/-!
# The release helpers in every compiled binary

`release_installed` gives, for every program that compiles to a module without imports, what
`operation_decrement_linked` asks of the module: the decrement helper runs the code that was proved right, with the
closure table of the lowered program, and recycles through the global that holds the heap frontier.
Nothing is assumed of the program.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Lean Wasm
open Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentAllocator (recycleName recycleFunction setFrontierName setFrontierFunction)
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open FirTalos.Binary.HelperStays (Same)
open FirTalos.Linker (Rows rows find_name defined_target targets targetsOne targets_found HeapStart compiled_heapStart)

/-- The terminal after a function that ends in a return is empty. -/
theorem terminal_ret {m : Fir.Wasm.Module} {f : Fir.Wasm.Function} (last : f.body.getLast? = some .ret) : FirTalos.functionTerminal m f = [] := by
  unfold FirTalos.functionTerminal
  dsimp only
  split
  · rw [last]; simp
  · rfl

/-- The adapter gives the same function when only the kinds of locals differ. -/
theorem function_same {m : Fir.Wasm.Module} {d e : Fir.Wasm.Function} (same : Same d e) (last : d.body.getLast? = some .ret) :
    FirTalos.function m e = FirTalos.function m d := by
  have kinds : e.locals.toList.map (fun x => FirTalos.abiKind x.2) = d.locals.toList.map (fun x => FirTalos.abiKind x.2) := by
    have := congrArg (List.map fun x : FVarId × Fir.Wasm.ValueType => FirTalos.valueType x.2) same.locals
    simpa [Linker.slots, Function.comp_def, FirTalos.abiKind] using this
  unfold FirTalos.function
  rw [adapted_same same, same.body, terminal_ret last, terminal_ret (same.body ▸ last), same.params, same.results]
  simp only [kinds]

/-- A function of a module without imports is found by its name. -/
theorem found_by_name {m : Fir.Wasm.Module} {w : Wasm.Module} (r : Rows m w) (closed : m.imports = #[]) {f : Fir.Wasm.Function} (mem : f ∈ m.functions) :
    ∃ i f', FirTalos.callIndex? m (.declaration f.name) = some i ∧ w.funcs[i]? = some f' ∧ FirTalos.function m f = .ok f' := by
  obtain ⟨i, index, at_, _⟩ := find_name r.valid mem
  obtain ⟨f', here, made⟩ := r.row i f at_
  refine ⟨i, f', ?_, here, made⟩
  simp [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?, closed, index]

theorem targets_append (p q : List Fir.Wasm.Instruction) : targets (p ++ q) = targets p ++ targets q := by
  induction p with
  | nil => simp [targets]
  | cons i p ih => rw [List.cons_append, targets, targets, ih, List.append_assoc]

/-- The decrement helper calls the other two. -/
theorem release_calls {ds : Array (Array Fir.Wasm.AbiKind)} {df : Fir.Wasm.Function} (made : decrementOnceFunction ds true = .ok df) :
    .declaration releaseHeaderName ∈ targets df.body ∧ .declaration recycleName ∈ targets df.body := by
  unfold decrementOnceFunction at made
  split at made
  · cases made
  obtain ⟨body, ok, made⟩ := FirTalos.Linker.bind_ok made
  cases made
  unfold decrementOnceBody alignedReleaseBody liveReleaseBody ordinaryReleaseBody lastReferenceReleaseBody ownedReleaseBody at ok
  simp only [bind_assoc, pure_bind] at ok
  obtain ⟨closure, _, ok⟩ := FirTalos.Linker.bind_ok ok
  cases ok
  simp only [targets_append, targets, targetsOne, finishReleaseBody, ite_true, List.mem_append, List.mem_cons, List.append_assoc]
  simp

open private list_mapM_getElem? from FirTalos.HostedBackend in
/-- The functions of a decoded binary, in the order of the linked module. -/
theorem decoded_rows {m : Fir.Wasm.Module} {bytes : ByteArray} {rs : List Function} {decoded : Wasm.Module}
    (d : FirTalos.Binary.CompiledDecode.Decoded m bytes rs decoded) : Rows m (FirTalos.Binary.CompiledTransport.translated m rs) := by
  refine ⟨d.valid, rfl, fun i f at_ => list_mapM_getElem? d.translated (by simpa using at_), ?_⟩
  have len : ∀ {xs : List Fir.Wasm.Function} {ys : List Function}, xs.mapM (FirTalos.function m) = .ok ys → ys.length = xs.length := by
    intro xs
    induction xs with
    | nil => intro ys h; cases h; rfl
    | cons x xs ih =>
      intro ys h
      rw [List.mapM_cons] at h
      obtain ⟨y, _, h⟩ := FirTalos.Linker.bind_ok h
      obtain ⟨zs, hz, h⟩ := FirTalos.Linker.bind_ok h
      cases h; simp [ih hz]
  simpa [FirTalos.Binary.CompiledTransport.translated] using len d.translated

/-- **The decrement helper of every binary is the one that was proved right.** It recycles through any global
that `HeapStart` names. -/
theorem release_installed {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact} {n : Wasm.Module}
    (success : compileBinaryArtifact program entries = .ok art) (r : Rows art.linked n) (closed : art.linked.imports = #[])
    {self k : Nat} (own : FirTalos.callIndex? art.linked (.declaration decrementOnceName) = some self) (start : HeapStart art.linked k) :
    art.source.closureDescriptors.size ≤ UInt32.size ∧ ∃ release recycle,
      Installed n self release recycle k (closureProgram self recycle art.source.closureDescriptors.toList 0) := by
  obtain ⟨g, df, made, kept⟩ := FirTalos.Binary.HelperStays.compiled_ships success
  have empty : n.imports = [] := by rw [r.imports, closed]; rfl
  have name := (FirTalos.Binary.HelperStays.release_group (g := g) made).2.1
  have there : ∀ {n : Name} {i : Nat}, FirTalos.callIndex? art.linked (.declaration n) = some i → ∃ f ∈ art.linked.functions, f.name = n := by
    intro n i index
    obtain ⟨j, lt, eq, _⟩ := defined_target index (by simp [closed])
    injection eq with eq
    exact ⟨_, Array.getElem_mem lt, eq.symm⟩
  -- the frontier
  have exported : setFrontierName ∈ art.linked.exports := by
    rw [(FirTalos.Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ success).2.2.1]
    simp [Fir.Wasm.Emit.ResidentLinker.allocatorExports]
  have setter := start.setFrontier exported
  obtain ⟨s, memS, sameS⟩ := kept (setFrontierFunction g) (by simp) ⟨_, setter, rfl⟩
  have same : g = k := by
    obtain ⟨_, _, _, one⟩ := find_name r.valid memS
    obtain ⟨_, _, _, two⟩ := find_name r.valid setter
    have names : s.name = (setFrontierFunction k).name := sameS.name
    rw [names, two] at one
    have body := sameS.body
    rw [← Option.some.inj one] at body
    simp only [setFrontierFunction, List.cons_append] at body
    injection body with head _
    injection head with head
    exact head.symm
  subst same
  -- the decrement
  obtain ⟨e, memE, sameE⟩ := kept df (by simp) (by rw [name]; exact there own)
  obtain ⟨i, gd, index, found, code⟩ := found_by_name r closed memE
  rw [sameE.name, name, own] at index
  cases index
  have targets_ : ∀ t ∈ targets df.body, ∃ i, FirTalos.callIndex? art.linked t = some i := by
    unfold FirTalos.function at code
    obtain ⟨q, code, _⟩ := FirTalos.Linker.bind_ok code
    rw [← sameE.body]
    exact targets_found _ _ _ code
  obtain ⟨one, two⟩ := release_calls made
  obtain ⟨release, one⟩ := targets_ _ one
  obtain ⟨recycle, two⟩ := targets_ _ two
  obtain ⟨h, memH, sameH⟩ := kept releaseHeaderFunction (by simp) (there one)
  obtain ⟨c, memC, sameC⟩ := kept (recycleFunction g) (by simp) (there two)
  obtain ⟨_, rf, index, foundH, codeH⟩ := found_by_name r closed memH
  rw [sameH.name, show releaseHeaderFunction.name = releaseHeaderName from rfl, one] at index
  cases index
  obtain ⟨_, cf, index, foundC, codeC⟩ := found_by_name r closed memC
  rw [sameC.name, show (recycleFunction g).name = recycleName from rfl, two] at index
  cases index
  rw [function_same sameH (by simp [releaseHeaderFunction, releaseHeaderBody])] at codeH
  rw [function_same sameC (by simp only [recycleFunction, List.getLast?_append]; rfl)] at codeC
  refine ⟨?_, release, recycle, installed empty made sameE own one two code found codeH foundH codeC foundC⟩
  unfold decrementOnceFunction at made
  split at made
  · cases made
  · omega

section
open Fir.Wasm.Concrete FirTalos.Concrete FirTalos.HostedSteps
open private decrementOnceCall checkedDecrementCalls from Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentRelease (decrementWrapper)

/-- Installation of the generated wrapper and its recursive callee. This
applies to a decrement called by another helper as well as a direct import. -/
theorem decrement_wrapper_installed {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rs : List Function} {decoded : Wasm.Module}
    (success : compileBinaryArtifact program entries = .ok art)
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rs decoded)
    {g i ordinal : Nat} {check : Bool} {f : Fir.Wasm.Function} (heap : HeapStart art.linked g)
    (wrapper : decrementWrapper ordinal 1 check = .ok f) (found : art.linked.functions[i]? = some f) :
    let n := FirTalos.Binary.CompiledTransport.translated art.linked rs
    n.imports = [] ∧ art.source.closureDescriptors.size ≤ UInt32.size ∧
      ∃ gf self release recycle,
        FirTalos.function art.linked f = .ok gf ∧ n.funcs[i]? = some gf ∧
        FirTalos.callIndex? art.linked (.declaration decrementOnceName) = some self ∧
        Installed n self release recycle g
          (closureProgram self recycle art.source.closureDescriptors.toList 0) := by
  have r := decoded_rows d
  have empty : (FirTalos.Binary.CompiledTransport.translated art.linked rs).imports = [] := by rw [r.imports, d.closed]; rfl
  obtain ⟨gf, here, adapted⟩ := r.row i f found
  have called : .declaration decrementOnceName ∈ targets f.body := by
    cases check <;> (cases wrapper; simp [targets, targetsOne, decrementOnceCall, checkedDecrementCalls])
  obtain ⟨self, own⟩ : ∃ self, FirTalos.callIndex? art.linked (.declaration decrementOnceName) = some self := by
    have code := adapted
    unfold FirTalos.function at code
    obtain ⟨q, code, _⟩ := FirTalos.Linker.bind_ok code
    exact targets_found _ _ _ code _ called
  obtain ⟨small, release, recycle, functions⟩ := release_installed success r d.closed own heap
  exact ⟨empty, small, gf, self, release, recycle, adapted, here, own, functions⟩

/-- The decrement in a decoded binary does what the hosted decrement does. Of the module there remain to be shown that the
wrapper is in it (`found`), and that the hosts use the closure table of the lowered program (`table`). -/
theorem operation_decrement_decoded {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rs : List Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rs decoded)
    {V : Type} {m : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {k start g i ordinal : Nat} {imp : ImportDecl} {check : Bool}
    {known : Option Nat} {f : Fir.Wasm.Function} (heap : HeapStart art.linked g) (writing : Writing R ends start g)
    (table : ∀ {a b}, R a b → a.host.closureDescriptors = art.source.closureDescriptors)
    (wrapper : decrementWrapper ordinal 1 check = .ok f) (found : art.linked.functions[i]? = some f)
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.dec 1 check known)
      { decrementFn 1 check known with invoke := decrementReuse 1 check })) :
    Operation m (FirTalos.Binary.CompiledTransport.translated art.linked rs) env R view full ends z k [.call i] := by
  obtain ⟨empty, small, _, _, _, _, adapted, here, own, functions⟩ :=
    decrement_wrapper_installed success d heap wrapper found
  exact operation_decrement_linked writing table empty (FirTalos.Binary.BinaryModel.translated_emitted d) wrapper adapted here small own functions imported host

open FirTalos.Binary.HelperStays (Resolved Decrements IsDecrement Moved wrapper_name)
open FirTalos.Linker (regl reglOne)

theorem wrapper_moves {ordinal : Nat} {check : Bool} {f : Fir.Wasm.Function} (made : decrementWrapper ordinal 1 check = .ok f) (ρ : Nat → Nat) :
    regl ρ f.body = f.body ∧ f.locals = #[] := by
  cases check <;> cases made <;> simp [decrementOnceCall, checkedDecrementCalls, regl, reglOne]

/-- What stands for a decrement in the output is the call of its wrapper, and the wrapper is there. -/
theorem decrement_hit {s out : Fir.Wasm.Module} {w : Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (r : Rows out w) (closed : out.imports = #[])
    (resolved : Resolved Decrements IsDecrement out c ρ) {check : Bool} {known : Option Nat} {j k : Nat} {q : Wasm.Program}
    (target : FirTalos.callIndex? s (.runtime (.dec 1 check known)) = some k) (hit : (FirTalos.Linker.table s out c ρ).code j k q) :
    ∃ ordinal i f, q = [.call i] ∧ decrementWrapper ordinal 1 check = .ok f ∧ out.functions[i]? = some f := by
  obtain ⟨i, f, h, rfl, ⟨ordinal, _, _, eq, made, _⟩, found, moved⟩ :=
    operation_hit r closed resolved ⟨check, known, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, call⟩; exact call) target hit
  cases eq
  refine ⟨ordinal, i, f, rfl, made, ?_⟩
  rw [found, moved_same moved (wrapper_moves made ρ).1 (wrapper_moves made ρ).2]

/-- **The decrement of every compiled binary**, in the form in which the linking theorem asks for it. Of the module nothing is
left to show: the linker puts the call of a wrapper there, and the wrapper and its helpers are the generated ones. -/
theorem operation_decrement_placed {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rs : List Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rs decoded)
    {s : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (resolved : Resolved Decrements IsDecrement art.linked c ρ)
    {V : Type} {m : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {j k start g : Nat} {imp : ImportDecl} {check : Bool}
    {known : Option Nat} {q : Wasm.Program} (heap : HeapStart art.linked g) (writing : Writing R ends start g)
    (table : ∀ {a b}, R a b → a.host.closureDescriptors = art.source.closureDescriptors)
    (target : FirTalos.callIndex? s (.runtime (.dec 1 check known)) = some k)
    (hit : (FirTalos.Linker.table s art.linked c ρ).code j k q)
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.dec 1 check known)
      { decrementFn 1 check known with invoke := decrementReuse 1 check })) :
    Operation m (FirTalos.Binary.CompiledTransport.translated art.linked rs) env R view full ends z k q := by
  obtain ⟨ordinal, i, f, rfl, wrapper, found⟩ := decrement_hit (decoded_rows d) d.closed resolved target hit
  exact operation_decrement_decoded success d heap writing table wrapper found imported host
end

end FirTalos.Linking
