import FirTalos.Binary.HostedDecrement
import FirTalos.Binary.DecrementPlaced
import FirTalos.Binary.LinkerStart
import FirTalos.Binary.LinkerTable
import FirTalos.Binary.BinaryModel

/-!
# The release helpers in every compiled binary

`release_installed` gives, for every program that compiles to a module without imports, what
`operation_decrement_linked` asks of the module: the decrement helper runs the code that was proved right, with the
closure table of the lowered program, and recycles through the global that holds the heap frontier.
Nothing is assumed of the program.
-/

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
open private decrementWrapper decrementOnceCall checkedDecrementCalls from Fir.Wasm.Emit.ResidentRelease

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
  exact operation_decrement_linked writing table empty (FirTalos.Binary.BinaryModel.translated_emitted d) wrapper adapted here small own functions imported host

open FirTalos.Binary.HelperStays (Resolved Decrements IsDecrement Moved wrapper_name)
open FirTalos.Linker (regl reglOne instructions_cons)

theorem wrapper_moves {ordinal : Nat} {check : Bool} {f : Fir.Wasm.Function} (made : decrementWrapper ordinal 1 check = .ok f) (ρ : Nat → Nat) :
    regl ρ f.body = f.body ∧ f.locals = #[] := by
  cases check <;> cases made <;> simp [decrementOnceCall, checkedDecrementCalls, regl, reglOne]

/-- What stands for a decrement in the output is the call of its wrapper, and the wrapper is there. -/
theorem decrement_code {out : Fir.Wasm.Module} {w : Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (r : Rows out w) (closed : out.imports = #[])
    (resolved : Resolved Decrements IsDecrement out c ρ) {check : Bool} {known : Option Nat} {g : Fir.Wasm.Function} {L : FirTalos.LabelContext}
    {q : Wasm.Program} (code : FirTalos.instructions out g L (regl ρ (c (.runtime (.dec 1 check known)))) = .ok q) :
    ∃ ordinal i f, q = [.call i] ∧ decrementWrapper ordinal 1 check = .ok f ∧ out.functions[i]? = some f := by
  have single : ∀ t, FirTalos.instructions out g L (regl ρ [.call t]) = .ok q → ∃ i, q = [.call i] ∧ FirTalos.callIndex? out t = some i := by
    intro t code
    simp only [regl, reglOne] at code
    obtain ⟨a, as, one, none_, rfl⟩ := instructions_cons code
    rw [FirTalos.instructions] at none_; cases none_
    rw [FirTalos.instruction] at one
    split at one
    · next i there => cases one; exact ⟨i, rfl, there⟩
    · cases one
  rcases resolved _ ⟨check, known, rfl⟩ with same | ⟨f, ⟨ordinal, check', known', eq, made, call⟩, _, there⟩
  · rw [same] at code
    obtain ⟨i, _, found⟩ := single _ code
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, closed] at found
  · cases eq
    rw [call] at code
    obtain ⟨i, rfl, found⟩ := single _ code
    obtain ⟨j, lt, eq, index⟩ := defined_target found (by simp [closed])
    rw [closed] at index
    have index : i = j := by simpa using index
    subst index
    injection eq with name
    obtain ⟨h, mem, moved⟩ := there ⟨_, Array.getElem_mem lt, name.symm⟩
    obtain ⟨_, _, _, one⟩ := find_name r.valid mem
    obtain ⟨_, _, _, two⟩ := find_name r.valid (Array.getElem_mem lt)
    rw [moved.name, name, two] at one
    refine ⟨ordinal, i, f, rfl, made, ?_⟩
    rw [Array.getElem?_eq_getElem lt, Option.some.inj one]
    obtain ⟨still, bare⟩ := wrapper_moves made ρ
    have locals : h.locals = f.locals := by
      have := moved.locals
      rw [bare] at this ⊢
      exact Array.toList_eq_nil_iff.mp (List.map_eq_nil_iff.mp this)
    obtain ⟨n₁, p₁, r₁, l₁, b₁⟩ := h
    obtain ⟨n₂, p₂, r₂, l₂, b₂⟩ := f
    obtain ⟨name, params, results, _, body⟩ := moved
    dsimp only at name params results locals body still
    rw [name, params, results, locals, body, still]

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
  obtain ⟨_, g', t, L, _, _, _, index, code⟩ := hit
  have same : t = .runtime (.dec 1 check known) := by
    simp only [FirTalos.callIndex?, FirTalos.findImportTarget?] at target
    obtain ⟨lt, here, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp target
    cases t with
    | runtime op =>
      simp only [FirTalos.callIndex?, FirTalos.findImportTarget?] at index
      obtain ⟨_, there, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp index
      have := (beq_iff_eq.mp there).symm.trans (beq_iff_eq.mp here)
      cases this; rfl
    | declaration n =>
      rw [FirTalos.callIndex?] at index
      cases e : FirTalos.findImportTarget? s (.declaration n) with
      | none =>
        rw [e] at index
        have index : FirTalos.findFunctionTarget? s n = some k := index
        rw [FirTalos.findFunctionTarget?] at index
        obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp index
        omega
      | some i =>
        rw [e] at index; cases index
        rw [FirTalos.findImportTarget?] at e
        obtain ⟨_, there, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp e
        have one := beq_iff_eq.mp there
        have two := beq_iff_eq.mp here
        unfold Fir.Wasm.Import.declaration? at one
        unfold Fir.Wasm.Import.operation? at two
        split at one
        · cases one
        · next key => rw [key] at two; cases two
  subst same
  obtain ⟨ordinal, i, f, rfl, wrapper, found⟩ := decrement_code (decoded_rows d) d.closed resolved code
  exact operation_decrement_decoded success d heap writing table wrapper found imported host
end

end FirTalos.Linking
