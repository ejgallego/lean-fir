import FirBlueprint.Targets.PapTypedEntry
import FirBlueprint.Targets.PapSnapshotField
import FirBlueprint.Targets.DispatchTargetIdentity
import FirBlueprint.Targets.PapPathReachable
import FirBlueprint.Targets.PapResumeIndex

/-!
# Dispatch in independently lowered modules

Each side starts from its own related store and the numeric code adapted for
that module. A declaration name is shared. The matcher import, direct-call
index, closure address, physical header and number of preceding tests may
all differ. The path ends at the start of the direct-call body.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open private findImportTarget?_eq_none_of_lowerWithClosureTargetFilter
  from FirBlueprint.Targets.PapResumeIndex

variable {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}

private theorem decode_hit
    {heap : MemoryState} {table : ClosureDispatchTable} {descs : ClosureDescriptorTable}
    {addr : Word32} {fn : Name} {arity fixed : Nat}
    (hit : closureMatches heap table descs addr fn arity fixed = .ok 1) :
    ∃ h, readClosureHeader heap addr = .ok h ∧ table.lookup? h.aux0 = some fn ∧
      h.aux1.toNat = arity ∧ h.aux2.toNat = fixed := by
  unfold closureMatches at hit
  cases decoded : readClosureMetadata heap table descs addr with
  | error _ => simp [decoded, Bind.bind, Except.bind] at hit
  | ok m =>
    simp only [decoded, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hit
    split at hit
    · rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      unfold readClosureMetadata at decoded
      cases header : readClosureHeader heap addr with
      | error _ => simp [header, Bind.bind, Except.bind] at decoded
      | ok h =>
        rw [header] at decoded
        simp only [Bind.bind, Except.bind] at decoded
        split at decoded <;> try contradiction
        rename_i name lookup
        split at decoded <;> try contradiction
        split at decoded <;> try contradiction
        cases Except.ok.inj decoded
        exact ⟨h, rfl, lookup.trans (congrArg some ok.1.1), ok.1.2, ok.2⟩
    · contradiction

/-- The matcher keeps a snapshot even when the last reference is consumed.
The witness may have grown during the receiver's operand evaluation. -/
def Matched (rt : RuntimeState) (loc : Location) (fn : Name) (arity : Nat)
    (caps : Array Value) (addr : Word32) (w : RefinementWitness) (after : Wasm.Store Host) : Prop :=
  ∃ next consumed app kinds, w.Extends next ∧
    Fir.LeanIR.Impure.takeClosureApplication rt loc = .ok (consumed, fn, arity, caps) ∧
    after.host.closureApplication? = some app ∧
    ClosureApplicationRel next app addr fn arity kinds caps ∧
    ConcreteRuntimeRel after.host.runtime next consumed ∧ clearFailure after = after

/-- The numeric locations of the matcher, capture reads and callee come
from this module's adapter. Only the source declaration and argument split
are fixed before choosing the module. -/
def DispatchFrom (site : SaturatedClosureCallSite ctx decl env)
    (filter : Option (Array Name)) (stores : ConcreteRuntimeState → RefinementWitness → Prop)
    (runtime : RuntimeState) (loc : Location)
    (d : LCNF.Decl .impure) (ks : Array AbiKind) (caps : Array Value) : Prop :=
  ∀ {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {labels : LabelContext}
    {m : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts} {code : Wasm.Program}
    {st : Wasm.Store Host} {w : RefinementWitness} {locals : Wasm.Locals}
    {addr : Word32} {ci ri : Nat},
    lowerWithClosureTargetFilter ctx.program filter = .ok sm →
    FirTalos.adapt sm = .ok m → FirTalos.Concrete.resolveHosts sm = .ok hosts →
    instructions sm sf labels (compileClosureDispatch ctx decl.fvarId site.closureId
      site.resultKind site.argumentCode site.argumentKinds) = .ok code →
    stores st.host.runtime w →
    w.closureDispatch = st.host.closureDispatch →
    w.closureDescriptors = st.host.closureDescriptors →
    st.host.closureDispatch = sm.closureDispatch →
    st.host.closureDescriptors = sm.closureDescriptors →
    w.locations.lookup? loc = some addr →
    findFVar? (functionBindings sf) site.closureId = some ci →
    findFVar? (functionBindings sf) decl.fvarId = some ri →
    locals.get ci = some (.i32 (UInt32.ofNat addr.value)) →
    clearFailure st = st →
    ∃ h mi fi args after n,
      readClosureHeader st.host.runtime.heap addr = .ok h ∧
      ClosureDispatchTable.lookup? sm.closureDispatch h.aux0 = some d.name ∧
      h.aux1.toNat = ks.size ∧ h.aux2.toNat = caps.size ∧
      callIndex? sm (.runtime (.closureMatches d.name ks.size caps.size)) = some mi ∧
      hosts.spec.contracts[mi]? = some (closureMatchesContract d.name ks.size caps.size) ∧
      findFunctionTarget? sm d.name = some fi ∧
      instructions sm sf labels (compileFixedClosureFields site.closureId d ks.size caps.size ks ++
        site.argumentCode) = .ok args ∧
      closureMatchesStep d.name ks.size caps.size st [.i32 (UInt32.ofNat addr.value)] =
        .Return [.i32 1] after ∧
      Matched runtime loc d.name ks.size caps addr w after ∧
      ∀ (tail : List Wasm.Value) (rest : Wasm.Program) (frames : List StructuredWasmFrame),
        FinitePath (StructuredWasmStep m.wasmModule hosts.env) (3 * (n + 1))
          ⟨st, .running { locals with values := tail } (code ++ rest), frames⟩
          ⟨after, .running { locals with values := tail } (args ++ [.call fi, .localSet ri]),
            List.replicate n (.label 0 tail []) ++ .label 0 tail (.localGet ri :: rest) :: frames⟩

/-- Start the numeric dispatch with the runtime relation already established. -/
def EntersDirectBody (site : SaturatedClosureCallSite ctx decl env)
    (filter : Option (Array Name)) (runtime : RuntimeState) (loc : Location)
    (d : LCNF.Decl .impure) (ks : Array AbiKind) (caps : Array Value) : Prop :=
  DispatchFrom site filter (fun concrete w => ConcreteRuntimeRel concrete w runtime) runtime loc d ks caps

private theorem numeric_body
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {labels : LabelContext}
    {args : List Instruction} {fn : Name} {out : FVarId} {code : Wasm.Program} {ri : Nat}
    (adapted : instructions sm sf labels (args ++ [.call (.declaration fn), .localSet out]) =
      .ok code)
    (internal : findImportTarget? sm (.declaration fn) = none)
    (result : findFVar? (functionBindings sf) out = some ri) :
    ∃ operands fi, instructions sm sf labels args = .ok operands ∧
      findFunctionTarget? sm fn = some fi ∧ code = operands ++ [.call fi, .localSet ri] := by
  obtain ⟨operands, tail, compiled, rest, rfl⟩ := instructions_append_eq_ok adapted
  change findFVar? (sf.params.toList ++ sf.locals.toList) out = some ri at result
  cases h : findFunctionTarget? sm fn with
  | none => simp [instructions, instruction, callIndex?, internal, h, Bind.bind, Except.bind] at rest
  | some fi =>
    refine ⟨operands, fi, compiled, rfl, ?_⟩
    simp [instructions, instruction, callIndex?, internal, h, result,
      Bind.bind, Except.bind, pure, Except.pure] at rest
    rw [← rest]

private theorem run_direct_row (site : SaturatedClosureCallSite ctx decl env)
    (filter : Option (Array Name))
    {rt consumed : RuntimeState} {loc : Location} {caps : Array Value}
    {d : LCNF.Decl .impure} {ks : Array AbiKind} {body : LCNF.Code .impure}
    (unique : ctx.program.NamesUnique)
    (take : takeClosureApplication rt loc = .ok (consumed, d.name, ks.size, caps))
    (found : ctx.program.findDecl? d.name = some d)
    (internal : d.value = .code body)
    (params : declarationParameterKinds? ctx.program d = some ks)
    (selected : d ∈ (ctx.closureCandidates?.getD ctx.program.decls).toList)
    (row : directRow site d ks caps.size ∈ compileClosureCandidatesForTarget
      ctx.program decl.fvarId site.closureId site.resultKind site.argumentCode site.argumentKinds d)
    (space : ∀ l c, findCell? rt.heap l = some c → c.live = true →
      c.rc + caps.toList.countP (fun v => match v with
        | .object (.heap x) => x == l | _ => false) < UInt32.size) :
    EntersDirectBody site filter rt loc d ks caps := by
  intro sm sf labels m hosts code st w locals addr ci ri lowered adapted resolved numeric
    related dispatch descriptors installed layouts mapped closure result read clear
  obtain ⟨cell, hit, live, obj, _⟩ := takeClosure_invert take
  have room := saturated_capture_capacity hit live space
  obtain ⟨cs, rows, tape⟩ := closureDispatch_executableCandidates_of_adaptedDispatch site
    (saturatedClosureCandidateAdapterResolver_of_pipeline adapted resolved) numeric
    related dispatch descriptors mapped hit live obj room take closure result
  have member : directRow site d ks caps.size ∈ cs.map (·.source) := by
    rw [rows]
    exact List.mem_flatMap.mpr ⟨d, selected, row⟩
  obtain ⟨c, mem, eq⟩ := List.mem_map.mp member
  have nonzero := (closureCandidate_matched_ne_zero_iff_sourceMatcher c related dispatch
    descriptors mapped hit live obj).mpr (congrArg Prod.fst eq)
  have keep : (#[d.name]).contains d.name = true := by simp
  rcases closureCandidates_filter_selection_of_refines cs related dispatch descriptors
      mapped hit live obj keep with ⟨miss, _⟩ | ⟨before, chosen, suffix, split, zero, one,
        name, arity, fixed, _, _⟩
  · exact False.elim (nonzero (miss c mem))
  have chosenMem : chosen.source ∈ cs.map (·.source) :=
    List.mem_map.mpr ⟨chosen, by rw [split]; simp, rfl⟩
  rw [rows] at chosenMem
  have guard := chosen.sourceMatcher
  rw [name, arity, fixed] at guard
  rw [← Prod.eta chosen.source, guard] at chosenMem
  have atTarget := (dispatch_matcher_pair_mem_iff site unique selected).mp chosenMem
  have bodyEq := (targetRow_branch_unique_of_matcher params atTarget row).1
  have chosenBody := chosen.bodyAdapted
  rw [bodyEq] at chosenBody
  have noImport := findImportTarget?_eq_none_of_lowerWithClosureTargetFilter
    unique lowered found internal
  obtain ⟨operands, fi, fields, callee, direct⟩ := numeric_body chosenBody noImport result
  have matcher := chosen.matcherFound
  have contract := chosen.contractFound
  have paid := chosen.operation
  rw [name, arity, fixed] at matcher contract paid
  rw [one] at paid
  obtain ⟨post, app, kinds, step, saved, snapshot, runtime, _, _, frame⟩ :=
    closureMatchesStep_hit_of_refines (expectedFunction := d.name)
      (expectedArity := ks.size) (expectedFixed := caps.size) related dispatch descriptors
      mapped hit live obj (by simp) room take
  have same : post = chosen.nextStore := (Wasm.HostResult.Return.inj (step.symm.trans paid)).2
  subst post
  have test := related.heap.closureMatches_refines mapped hit live obj d.name ks.size caps.size
  rw [dispatch, descriptors, installed, layouts] at test
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at test
  obtain ⟨h, header, lookup, size, count⟩ := decode_hit test
  refine ⟨h, chosen.matcherIndex, fi, operands, chosen.nextStore, before.length,
    header, lookup, size, count,
    matcher, contract, callee, fields, paid,
    ⟨w, consumed, app, kinds, .refl _, take, saved, snapshot, runtime,
      clearFailure_of_none frame.failureClear⟩, ?_⟩
  intro tail rest frames
  have run := structuredWasmResolvedClosureCandidateChainSelectedPrefixFinitePath
    (tail := tail) (rest := .localGet ri :: rest) (frames := frames)
    before chosen suffix read (resolveHosts_satisfy_of_adapt adapted resolved)
      clear zero (by rw [one]; decide)
  have codeEq := Except.ok.inj (numeric.symm.trans tape)
  rw [codeEq, split, List.append_assoc, ← direct]
  exact run

/-- For the same typed source entry, independently follow the ordinary
and closed dispatches to their first matching direct-call bodies. Each
module supplies its own adaptation, store, bindings, and continuation.
Only the selected declaration and the source split are shared. -/
theorem typed_dispatch_both (site : SaturatedClosureCallSite ctx decl env)
    {s t : MachineState} {body : LCNF.Code .impure} {loc : Location}
    {consumed : RuntimeState} {fn : Name} {arity : Nat} {caps : Array Value}
    {d : LCNF.Decl .impure} {ks : Array AbiKind} {result : AbiKind}
    (ordinary : ctx.closureCandidates? = none) (unique : ctx.program.NamesUnique)
    (program : s.program = ctx.program)
    (closure : site.sourceClosure = .object (.heap loc))
    (take : Fir.LeanIR.Impure.takeClosureApplication s.runtime loc =
      .ok (consumed, fn, arity, caps))
    (source : invokeClosure s site.sourceClosure site.semanticArgs = .next t)
    (entered : t.control = .code body) (same : t.frames = s.frames)
    (origin : ClosureOrigin ctx.program (targets ctx.program) fn arity caps)
    (found : ctx.program.findDecl? fn = some d)
    (distinct : (d.params.map (·.fvarId)).toList.Nodup)
    (params : declarationParameterKinds? ctx.program d = some ks)
    (caller : SemanticEnvAtLocalKinds ctx.localKinds env)
    (callee : ∀ (i : Nat) (hi : i < d.params.size) (hk : i < ks.size),
      SemanticBindingAtAbi t.env d.params[i].fvarId ks[i])
    (output : effectiveDeclarationResultKind? d = some result)
    (produces : result.isObjectLike = true)
    (expects : site.resultKind.isObjectLike = true)
    (space : ∀ l c, findCell? s.runtime.heap l = some c → c.live = true →
      c.rc + caps.toList.countP (fun v => match v with
        | .object (.heap x) => x == l | _ => false) < UInt32.size) :
    EntersDirectBody site none s.runtime loc d ks caps ∧
    EntersDirectBody (selectSite (targets ctx.program) site) (some (targets ctx.program))
      s.runtime loc d ks caps := by
  obtain ⟨rfl, internal, rfl, _, retained, row⟩ :=
    typed_saturated_branch site program closure take source entered same origin found distinct
      params caller callee output produces expects
  have all : d ∈ (ctx.closureCandidates?.getD ctx.program.decls).toList := by
    rw [ordinary, Option.getD_none, Array.mem_toList_iff]
    exact Array.mem_of_find?_eq_some found
  exact ⟨run_direct_row site none unique take found internal params all row space,
    run_direct_row (selectSite (targets ctx.program) site) _ unique take found internal
      params (Array.mem_toList_iff.mpr retained) row space⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
