import FirBlueprint.Targets.UnifiedScalarFlowLine

/-! Initial facts come from the physical argument relation. Parameter
binding is left to right, so a later name hides an earlier binding even
when its ABI carries no scalar evidence. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open private boxedScalarKind? from FirTalos.ConcreteResolver

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

abbrev Seeds := List (FVarId × BoxedScalarKind)

def addParam (seeds : Seeds) (param : LCNF.Param .impure × AbiKind) : Seeds :=
  let id := param.1.fvarId
  let rest := seeds.filter fun pair => id.name != pair.1.name
  match boxedScalarKind? param.2 with
  | none => rest
  | some kind => (id, kind) :: rest

def seeds (params : Array (LCNF.Param .impure)) (kinds : Array AbiKind) : Seeds :=
  (params.toList.zip kinds.toList).foldl addParam []

def checkEntry (params : Array (LCNF.Param .impure)) (kinds : Array AbiKind)
    (code : LCNF.Code .impure) : Bool :=
  straight code && (checkBody .unknown code ||
    (seeds params kinds).any fun pair => checkBody (.scalar pair.1 pair.2) code)

private def Valid (rt : RuntimeState) (env : Env) (facts : Seeds) : Prop :=
  ∀ pair ∈ facts, Holds rt env (.scalar pair.1 pair.2)

variable {rt : RuntimeState} {w : RefinementWitness} {env : Env} {facts : Seeds}

private theorem Valid.add {kind : AbiKind} {v : Value} {word : Wasm.Value}
    (valid : Valid rt env facts) (param : LCNF.Param .impure)
    (rel : PhysicalValueRel w kind word v) :
    Valid rt (bind env param.fvarId v) (addParam facts (param, kind)) := by
  intro pair mem
  have old (keep : pair ∈ facts.filter (fun p => param.fvarId.name != p.1.name)) :
      Holds rt (bind env param.fvarId v) (.scalar pair.1 pair.2) := by
    obtain ⟨prior, other⟩ := List.mem_filter.mp keep
    obtain ⟨s, found, same⟩ := valid pair prior
    exact ⟨s, by simp only [Fir.LeanIR.Impure.bind, Fir.LeanIR.Impure.lookup, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp other),
      Bool.false_eq_true, ↓reduceIte, found], same⟩
  simp only [addParam] at mem
  split at mem
  · exact old mem
  · rename_i k parsed
    rcases List.mem_cons.mp mem with rfl | keep
    · have eq : kind = k.abiKind := by
        cases kind <;> cases parsed <;> rfl
      subst kind
      obtain ⟨s, same, rfl, _⟩ := PhysicalValueRel.boxedScalar_of_kind rel
      exact ⟨s, lookup_bind_self .., same⟩
    · exact old keep

private theorem Valid.fold {ks words vs}
    (rel : ConstructorArgumentsRelated w ks words vs)
    (ps : List (LCNF.Param .impure)) (valid : Valid rt env facts) :
    Valid rt ((ps.zip vs).foldl (fun e p => bind e p.1.fvarId p.2) env)
      ((ps.zip ks).foldl addParam facts) := by
  induction rel generalizing ps env facts with
  | nil => simpa
  | cons head _ ih =>
    cases ps with
    | nil => exact valid
    | cons p ps => exact ih ps (valid.add p head)

variable {params : Array (LCNF.Param .impure)} {kinds : Array AbiKind}
  {args : Array Value} {words : List Wasm.Value} {body : LCNF.Code .impure}

theorem seeds_hold (bound : bindParams params args = .ok env)
    (related : ConstructorArgumentsRelated w kinds.toList words args.toList)
    (rt : RuntimeState) :
    ∀ pair ∈ seeds params kinds, Holds rt env (.scalar pair.1 pair.2) := by
  unfold bindParams at bound
  split at bound <;> try contradiction
  cases bound
  exact Valid.fold related params.toList (env := []) (facts := []) (by intro _ h; contradiction)

theorem entry_guards {p : ImpureProgram} {entry : Name} {decl : LCNF.Decl .impure}
    (found : p.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size) (bound : bindParams decl.params args = .ok env)
    (related : ConstructorArgumentsRelated w kinds.toList words args.toList)
    (checked : checkEntry decl.params kinds body = true) (rt : RuntimeState) :
    GuardsHold (initialState p entry args rt) := by
  rw [checkEntry, Bool.and_eq_true, Bool.or_eq_true] at checked
  apply straight_guards found code positive bound checked.1
  rcases checked.2 with unknown | seeded
  · exact ⟨.unknown, trivial, unknown⟩
  · obtain ⟨pair, mem, pass⟩ := List.any_eq_true.mp seeded
    exact ⟨_, seeds_hold bound related rt pair mem, pass⟩

open FirBlueprint.Targets.SourceSafety

/-- Fix one compiled module. The argument relation supplies both arity
and all scalar facts needed to replay a raw return from the entry. -/
theorem entry_preservation {p : ImpureProgram} {entry : Name} {decl : LCNF.Decl .impure}
    {resultKind : AbiKind}
    (source : UnifiedProgram p entry) (found : p.findDecl? entry = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (parameters : declarationParameterKinds? p decl = some kinds)
    (result : effectiveDeclarationResultKind? decl = some resultKind)
    (checked : checkEntry decl.params kinds body = true) :
    ∃ symbolic target hosts, lowerSupported p = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ∀ {runtime args fuel obs value w} {physical : List Wasm.Value},
        ConstructorArgumentsRelated w kinds.toList physical.reverse args.toList →
        runProgram fuel validationExternals p entry args runtime = .done obs →
        obs.outcome = .returned value →
        ∃ final bytes, obs = ReturnedObservation final value ∧
          measuredProgram fuel p entry args runtime = some (.done obs, bytes) ∧
          (∀ reserve, SafeInvocation fuel reserve p entry args runtime ↔ bytes ≤ reserve) ∧
          ∀ {initial}, ExecutionState unifiedProvider runtime initial w bytes →
            ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial physical
              (RefinedReturnPost final value resultKind []) := by
  obtain ⟨sym, target, hosts, lowered, validated, adapted, resolved, replay⟩ :=
    unifiedGuardedPreservation source found code positive parameters result
  refine ⟨sym, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime inputs fuel obs value witness physical related ran returned
  have arity : decl.params.size = inputs.size := by
    rw [← declarationParameterKinds?_size_of_some parameters]
    simpa using related.semanticLength.symm
  obtain ⟨env, bound⟩ := bindParams_exists_of_size_eq _ _ arity
  obtain ⟨final, bytes, same, measured, safe, invoke⟩ :=
    replay bound (entry_guards found code positive bound related checked runtime) ran returned
  exact ⟨final, bytes, same, measured, safe, fun state => invoke state related⟩


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow
