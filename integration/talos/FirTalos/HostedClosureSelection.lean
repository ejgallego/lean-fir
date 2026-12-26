import FirTalos.ConcreteClosureDispatch
import FirTalos.HostedClosureExtension

/-!
# The matching branch in a lowered indirect call

The lowerer enumerates the possible numbers of captured arguments.
The current closure gives a witness in this range. A repeated occurrence of
the same declaration produces the same body, so the first matching branch
has the desired code even if declarations are repeated in the candidate list.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {source : Fir.Wasm.Module} {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {d : LCNF.LetDecl .impure} {x : FVarId} {raw : Array Spec.Arg}
  {tail : Spec.Code} {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
  {saved : List (Spec.Frame .bits32)} {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
  {policy : Spec.ExclusivityPolicy .bits32} {pending next : Spec.State .bits32}
  {seed m : AddrMap} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
  {table : ClosureTables} {code : List Fir.Wasm.Instruction} {program : Wasm.Program}
  {site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before}
  {kinds : Array AbiKind}


abbrev ClosureBranch := List Fir.Wasm.Instruction × List Fir.Wasm.Instruction

def ClosureSite.targets (_site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before) :=
  (ctx.closureCandidates?.getD ctx.program.decls).toList

def ClosureSite.branches (site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before) : List ClosureBranch :=
  site.targets.flatMap (compileClosureCandidatesForTarget ctx.program d.fvarId x
    site.resultKind site.argCode site.argKinds)

/-- The code that runs when no row of the site matches. -/
def ClosureSite.fallback (site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before) : List Fir.Wasm.Instruction :=
  compileClosureFallback ctx d.fvarId x site.resultKind site.argCode site.argKinds

theorem ClosureSite.adaptedBranches (site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before) :
    instructions source fn labels (compileClosureCandidateChainFrom site.fallback site.branches) =
      .ok site.chain := by
  have eq := site.dispatch
  have chain : compileClosureCandidateChainFrom site.fallback site.branches =
      compileClosureCandidateChainFrom site.fallback site.candidates := by
    apply List.append_cancel_right (bs := [.localGet d.fvarId])
    simpa only [ClosureSite.branches,ClosureSite.targets,ClosureSite.fallback,
      compileClosureDispatch,FirTalos.Concrete.closureTargets_eq] using eq
  rw [chain]
  exact site.emitted

theorem ClosureTransfer.nameEq (t : ClosureTransfer site mod next) : t.decl.name = t.f :=
  eq_of_beq (Array.find?_some (xs := mod.program.decls) (p := fun q : Spec.Decl => q.name == t.f) t.lookup)

theorem ClosureTransfer.argCount (t : ClosureTransfer site mod next)
    (within : t.fixed.size + site.args.size ≤ t.arity) :
    site.argKinds.size = site.args.size := by
  have count := ((site.image.arguments (raw := raw) (fun _ _ => trivial)).fields
    site.mapped (t.objects within)).1
  exact (compileArgs_shape site.compiled).2.trans count.symm

private theorem first_such {α : Type} (key : α → Prop) {row : α} {rows : List α}
    (present : row ∈ rows) (hit : key row)
    (unique : ∀ b ∈ rows, key b → b = row) :
    ∃ pre post, rows = pre ++ row :: post ∧ ∀ b ∈ pre, ¬ key b := by
  induction rows with
  | nil => contradiction
  | cons a rest ih =>
    by_cases yes : key a
    · exact ⟨[],rest,by simp [unique a (by simp) yes],by simp⟩
    have next : row ∈ rest := (List.mem_cons.mp present).resolve_left (by
      intro e
      exact yes (e ▸ hit))
    obtain ⟨pre,post,rfl,miss⟩ := ih next (fun b h => unique b (by simp [h]))
    refine ⟨a :: pre,post,rfl,?_⟩
    intro b mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact yes
    · exact miss b h

private theorem matcher_eq {decl : Spec.Decl} {kinds : Array AbiKind} {fixed : Nat}
    {row : ClosureBranch} {ac : List Fir.Wasm.Instruction} {aks : Array AbiKind}
    {rk : AbiKind} {binder closure : FVarId}
    (made : compileClosureCandidateAt binder closure rk ac aks decl kinds fixed = some row) :
    row.1 = [.localGet closure,.call (.runtime (.closureMatches decl.name kinds.size fixed))] := by
  unfold compileClosureCandidateAt at made
  simp only [bind,Option.bind] at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made
  · split at made <;> cases made
    rfl
  · split at made <;> try contradiction
    dsimp only at made
    split at made <;> cases made
    rfl

/-- Only the rows *before* the selected row need to miss. No ordering
assumption on other functions or on later candidates is needed. -/
theorem ClosureTransfer.select (t : ClosureTransfer site mod next)
    (within : t.fixed.size + site.args.size ≤ t.arity)
    (nonempty : raw.isEmpty = false)
    (included : t.decl ∈ site.targets)
    (unique : ∀ q ∈ site.targets, q.name = t.f → q = t.decl)
    (params : declarationParameterKinds? ctx.program t.decl = some kinds)
    (count : kinds.size = t.arity)
    {body : List Fir.Wasm.Instruction}
    (emits : compileClosureCandidateAt d.fvarId x site.resultKind site.argCode site.argKinds
      t.decl kinds t.fixed.size = some
        ([.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))],body)) :
    ∃ pre post, site.branches = pre ++
      ([.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))],body) :: post ∧
      ∀ b ∈ pre, b.1 ≠ [.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))] := by
  let test : List Fir.Wasm.Instruction :=
    [.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))]
  apply first_such (fun b : ClosureBranch => b.1 = test) _ rfl
  · intro b mem same
    obtain ⟨q,inList,inRows⟩ := List.mem_flatMap.mp mem
    unfold compileClosureCandidatesForTarget at inRows
    split at inRows <;> try contradiction
    rename_i ks kp
    split at inRows <;> try contradiction
    obtain ⟨n,_,ok⟩ := List.mem_filterMap.mp inRows
    have key := (matcher_eq ok).symm.trans same
    simp only [test,List.cons.injEq,Fir.Wasm.Instruction.call.injEq,
      CallTarget.runtime.injEq,RuntimeOp.closureMatches.injEq,true_and,and_true] at key
    obtain ⟨nm,_,e⟩ := key
    have qeq := unique q inList nm
    subst q
    rw [params] at kp
    cases kp
    subst n
    exact Option.some.inj (ok.symm.trans emits)
  · apply List.mem_flatMap.mpr
    refine ⟨t.decl,included,?_⟩
    have len := t.argCount within
    have non : site.argKinds.isEmpty = false := by
      simpa [Array.isEmpty,(compileArgs_shape site.compiled).2] using nonempty
    have small : ¬ site.argKinds.size > kinds.size := by omega
    simp only [compileClosureCandidatesForTarget,params,non,decide_eq_false small,
      Bool.or_false,Bool.false_eq_true,↓reduceIte]
    exact List.mem_filterMap.mpr ⟨t.fixed.size,List.mem_range.mpr (by omega),emits⟩

/-- The ABI facts used to choose a generated candidate. They only mention
the source declaration, the actual operand kinds and the lowering context. -/
structure ClosureTransfer.Eligible (t : ClosureTransfer site mod next) (kinds : Array AbiKind) :
    Prop where
  nonempty : raw.isEmpty = false
  included : t.decl ∈ site.targets
  unique : ∀ q ∈ site.targets, q.name = t.f → q = t.decl
  params : declarationParameterKinds? ctx.program t.decl = some kinds
  count : kinds.size = t.arity
  compatible : kindsLeanCompatible site.argKinds
    (kinds.extract t.fixed.size (t.fixed.size + site.args.size)) = true

theorem ClosureTransfer.underBranch (t : ClosureTransfer site mod next)
    (abi : t.Eligible kinds) (less : t.fixed.size + site.args.size < t.arity)
    (obj : site.resultKind.isObjectLike = true) :
    let total := t.fixed.size + site.args.size
    let body := compileFixedClosureFields x t.decl t.arity t.fixed.size kinds ++ site.argCode ++
      [.call (.runtime (.partialApply t.f t.arity total (kinds.extract 0 total) site.resultKind)),
       .localSet d.fvarId]
    ∃ pre post, site.branches = pre ++
      ([.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))],body) :: post ∧
      ∀ b ∈ pre, b.1 ≠ [.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))] := by
  have within := Nat.le_of_lt less
  apply t.select within abi.nonempty abi.included abi.unique abi.params abi.count
  simp [compileClosureCandidateAt,t.argCount within,abi.count,
    Nat.not_le_of_lt t.shorter,Nat.not_lt_of_ge within,abi.compatible,less,obj,t.nameEq]

theorem ClosureTransfer.saturatedBranch (t : ClosureTransfer site mod next)
    (abi : t.Eligible kinds) (full : t.fixed.size + site.args.size = t.arity)
    {output : AbiKind} (result : effectiveDeclarationResultKind? t.decl = some output)
    (compatible : output.leanCompatible site.resultKind = true) :
    let body := compileFixedClosureFields x t.decl t.arity t.fixed.size kinds ++ site.argCode ++
      [.call (.declaration t.f),.localSet d.fvarId]
    ∃ pre post, site.branches = pre ++
      ([.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))],body) :: post ∧
      ∀ b ∈ pre, b.1 ≠ [.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))] := by
  have within := Nat.le_of_eq full
  apply t.select within abi.nonempty abi.included abi.unique abi.params abi.count
  have args := abi.compatible
  rw [full] at args
  simp [compileClosureCandidateAt,t.argCount within,abi.count,
    Nat.not_le_of_lt t.shorter,full,args,result,compatible,t.nameEq]

end FirTalos.HostedSteps
