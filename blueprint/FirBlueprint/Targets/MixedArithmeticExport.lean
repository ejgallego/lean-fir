import FirBlueprint.Targets.MixedArithmeticPredict

/-! A decidable single-depth test for generated sequences of reads, imports and local writes. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts
open private validationExternals from Fir.Validation.LCNF

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.TaggedCalls

namespace FirBlueprint.Targets.MixedArithmetic

variable {ctx : Fir.Wasm.Context} {a b : Nat}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts}

open private Flat Flat.cons Flat.imported NoTail NoTail.get NoTail.callSet
  from FirBlueprint.Targets.NatFragmentFuel
open FirBlueprint.Targets.NatFragment

def singleDepth (m : Wasm.Module) : Wasm.Program → Bool
  | [.ret] => true
  | .localGet _ :: tail => singleDepth m tail
  | .call idx :: .localSet _ :: tail => (m.imports[idx]?).isSome && singleDepth m tail
  | _ => false

private theorem depth {m : Wasm.Module} {p : Wasm.Program} (h : singleDepth m p = true) :
    Flat m p ∧ NoTail m p := by
  induction p using singleDepth.induct with
  | case1 =>
    constructor
    · apply Flat.cons (by intros; simp only [Wasm.execOne.eq_def])
      intro st ls env fuel
      simp [Wasm.exec]
    · unfold NoTail
      intros
      simp [Wasm.exec, Wasm.execOne.eq_def]
  | case2 _ _ ih =>
    rw [singleDepth] at h
    exact ⟨Flat.cons (by intros; simp only [Wasm.execOne.eq_def]) (ih h).1,NoTail.get (ih h).2⟩
  | case3 idx _ _ ih =>
    rw [singleDepth, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨imp,found⟩,next⟩ := h
    exact ⟨Flat.imported found (Flat.cons (by intros; simp only [Wasm.execOne.eq_def]) (ih next).1),
      NoTail.callSet (ih next).2⟩
  | case4 => simp_all [singleDepth]

theorem singleDepth_run {m : Wasm.Module} {idx : Nat} {f : Wasm.Function}
    (absent : m.imports[idx]? = none) (defined : m.funcs[idx - m.imports.length]? = some f)
    (test : singleDepth m f.body = true) (st : Wasm.Store Host) (args : List Wasm.Value)
    (env : Wasm.HostEnv Host) (fuel : Nat) :
    Wasm.run (fuel+1) m idx st args env = Wasm.run 1 m idx st args env ∧
    Wasm.run 0 m idx st args env = .OutOfFuel := by
  obtain ⟨flat,tail⟩ := depth test
  unfold Flat at flat
  constructor
  · rw [Wasm.run_eq absent,Wasm.run_eq absent,defined]
    simp only [flat]
    cases run : Wasm.exec 1 m st
      (f.toLocals (List.take f.numParams args).reverse) f.body env <;> try rfl
    · rename_i depth _ _
      cases depth <;> rfl
    · exact (tail _ _ _ _ _ _ run).elim
  · rw [Wasm.run_eq absent,defined]
    cases h : f.body with
    | nil => simp [h,singleDepth] at test
    | cons i rest => simp [h,Wasm.exec,Wasm.execOne.eq_def]

theorem atOne (st : Wasm.Store Host) (args : List Wasm.Value) (env : Wasm.HostEnv Host)
    (fuel : Nat) :
    Wasm.run (fuel+1) physical 5 st args env = Wasm.run 1 physical 5 st args env ∧
    Wasm.run 0 physical 5 st args env = .OutOfFuel :=
  singleDepth_run (f := raw) rfl rfl (by cbv) st args env fuel

end FirBlueprint.Targets.MixedArithmetic

/-! The same generated module handles every pair of 32-bit natural payloads. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts
open private validationExternals from Fir.Validation.LCNF

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.TaggedCalls

namespace FirBlueprint.Targets.MixedArithmetic

variable {ctx : Fir.Wasm.Context} {a b : Nat}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts}

def parameters (a b : Nat) := #[input a,input b]

theorem enough (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    heapBase + (naturalAllocationBytes a + naturalAllocationBytes b + cost (a+b)) ≤
      wordModulus := by
  have small {n : Nat} (h : n ≤ 4294967295) : naturalAllocationBytes n ≤ 40 := by
    have le : n ≤ maxTaggedPayload := by unfold maxTaggedPayload; omega
    rw [naturalAllocationBytes, ite_eq_left le]
    split <;> decide
  have := small ha
  have := small hb
  unfold heapBase wordModulus cost
  split_ifs <;> omega

theorem decoded {st : Wasm.Store Host} {vs : List Wasm.Value}
    (post : RefinedReturnPost (prediction a b).runtime (prediction a b).value .tobject [] st vs) :
    read? .add st vs = some (-↑(a+b)) := by
  obtain ⟨w, lane, rel, _, repr, rfl⟩ := post
  cases repr with
  | word32 repr =>
    have ok := Signed.read_refines rel.heap repr (value a b)
    simp only [read?,Word32.ofUInt32_ofNat_value,ok]
    rfl
  | word64 repr | float32Bits repr | float64Bits repr => cases repr

def Invocation (spec : Compiled ctx fn target hosts) (a b : Nat) : Prop :=
  let start := initialStore symbolic target.wasmModule NumericBody.provider
  let result := prediction a b
  named? prog name (parameters a b) {} = some result ∧
  (∀ fuel, runProgram fuel validationExternals prog name (parameters a b) {} =
    runProgram fuel NumericBody.source prog name (parameters a b) {}) ∧
  (∀ fuel obs, runProgram fuel validationExternals prog name (parameters a b) {} = .done obs ↔
    18 ≤ fuel ∧ obs = ReturnedObservation result.runtime result.value) ∧
  ∃ middle heap l r w,
    let st := replaceHeap start heap
    allocateNatural start.host.runtime.heap a = .ok (middle,l) ∧
    allocateNatural middle b = .ok (heap,r) ∧
    heap.heapCursor = heapBase + naturalAllocationBytes a + naturalAllocationBytes b ∧
    LCNFEntryCondition spec NumericBody.source [] 0 {} (inputs a b) st w (params l r) ∧
    Wasm.run 0 target.wasmModule 5 st (params l r) hosts.env = .OutOfFuel ∧
    ∀ gas, ∃ vs last,
      Wasm.run (gas+1) target.wasmModule 5 st (params l r) hosts.env = .Success vs last ∧
      result.post .tobject st last vs ∧
      read? .add last vs = some (-↑(a+b))

theorem invocation (layout : target.wasmModule = physical)
    (row : Generated ctx fn target) (spec : Compiled ctx fn target hosts)
    (same : spec.targetFunction = row.targetFunction) (root : spec.sourceResultKind = .tobject)
    (decl : spec.sourceDeclaration = mainDecl)
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) : Invocation spec a b := by
  have noCache : symbolic.initializers = #[] ∧ LazyCacheValidationFacts symbolic := by
    refine ⟨rfl,?_,?_⟩
    · rfl
    · intro _ h; contradiction
  obtain ⟨middle,heap,l,r,w,first,second,cursor,_,_,ready⟩ :=
    preparePair (impl := NumericBody.source) (provider := NumericBody.provider)
      row spec same static.2.1 rfl noCache
      ⟨NumericBody.integer,NumericBody.natural,NumericBody.scalar⟩ (enough ha hb) ha hb
  have bound : bindParams spec.sourceDeclaration.params (parameters a b) = .ok (inputs a b) := by
    rw [decl]; rfl
  have predicted := (readEntry spec.toConcreteSupportedFunction bound).trans (calculated ha hb)
  have budget := ready.2.cacheFrame.budget
  have zero := (reprice spec ready).mpr (budget.weaken (Nat.zero_le _)).2
  obtain ⟨agree,source,run⟩ := plan.agreement spec row.contextCaches root zero rfl bound predicted budget.2
  rw [decl] at predicted agree source
  rw [static.2.2.2] at source
  rw [layout,root] at run
  obtain ⟨idx,found,N,terminates⟩ := run
  have index : physical.findExport name.toString = some 5 := by simp [physical,Wasm.Module.findExport]
  cases Option.some.inj (index.symm.trans found)
  refine ⟨predicted,agree,source,middle,heap,l,r,w,first,second,cursor,zero,?_⟩
  rw [layout]
  obtain ⟨vs,last,success,post⟩ := terminates (N+1) (by omega)
  rw [(atOne _ _ _ N).1] at success
  refine ⟨(atOne _ _ _ 0).2,fun gas => ⟨vs,last,?_,post,decoded post.1⟩⟩
  rwa [(atOne _ _ _ gas).1]

theorem generated :
    ∃ target hosts ctx fn,
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      target.wasmModule = physical ∧
      ∃ spec : Compiled ctx fn target hosts,
        ∀ a b, a ≤ 4294967295 → b ≤ 4294967295 → Invocation spec a b := by
  obtain ⟨target,hosts,ctx,fn,ad,res,layout,row,spec,same,root,decl⟩ := compiled
  exact ⟨_,_,_,_,ad,res,layout,spec,fun _ _ => invocation layout row spec same root decl⟩

end FirBlueprint.Targets.MixedArithmetic
