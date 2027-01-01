import Fir.Compiler.LinkCoverage.ExtMisc

/-!
# Shared String providers for Hash and Name

The last two external slots may encounter a full, partial, or absent
String installation. Both use the same dependency selection and reuse
proof. The call rewrites and the checks on the actual tables are specific
to the two linker steps.
-/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean Lean.Compiler
open Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage
open Internal

namespace HashNameCoverage

open FlatCoverage StringCoverage

open Lean Elab Command in
local elab "open_priv_hn " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

open_priv_hn Fir.Wasm.Emit.ResidentHash Fir.Wasm.Emit.ResidentHash.rewriteInstruction as hashInstr
open_priv_hn Fir.Wasm.Emit.ResidentHash Fir.Wasm.Emit.ResidentHash.functionSignature as hashSig
open_priv_hn Fir.Wasm.Emit.ResidentName Fir.Wasm.Emit.ResidentName.rewriteInstruction as nameInstr
open_priv_hn Fir.Wasm.Emit.ResidentName Fir.Wasm.Emit.ResidentName.compareCurrentComponent as nameCompare
open_priv_hn Fir.Wasm.Emit.ResidentString Fir.Wasm.Emit.ResidentString.stringDecisionFunction as stringDecision

inductive Kind where
  | hash
  | name

def step : Kind → ResidentLinker.Step
  | .hash => .hashAvailable
  | .name => .nameAvailable

def declarations : Kind → Array Name
  | .hash => ResidentHash.externalDeclarations
  | .name => #[ResidentName.declaration]

def trigger : Kind → Name
  | .hash => `String.hash
  | .name => ResidentName.declaration

def dependencies : Kind → Array Name
  | .hash => #[]
  | .name => #[`String.decEq]

def provider : Kind → Name → Function
  | .hash => fun d => if d == `String.hash then ResidentHash.stringHashFunction else ResidentHash.mixHashFunction
  | .name => fun _ => ResidentName.beqFunction

def helper : Kind → Name → Name
  | .hash => ResidentHash.externalName
  | .name => fun _ => ResidentName.helperName

def owned (k : Kind) (n : Name) : Bool :=
  ((declarations k).map (helper k)).contains n || ResidentString.helperNames.contains n

private def primaryNames : Kind → Array Name
  | .hash => #[`fir_ext_String_hash, `fir_ext_mixHash]
  | .name => #[`fir_ext_Lean_Name_beq]

private theorem hashName : ResidentHash.externalName `String.hash = `fir_ext_String_hash := by
  exact (rendered (d := `String.hash) (by decide +kernel)).trans (by decide +kernel)

private theorem mixName : ResidentHash.externalName `mixHash = `fir_ext_mixHash := by
  exact (rendered (d := `mixHash) (by decide +kernel)).trans (by decide +kernel)

private theorem beqName : ResidentName.helperName = `fir_ext_Lean_Name_beq := by
  exact (rendered (d := `Lean.Name.beq) (by decide +kernel)).trans (by decide +kernel)

private theorem decEqName : ResidentString.externalName `String.decEq = `fir_ext_String_decEq := by
  exact (rendered (d := `String.decEq) (by decide +kernel)).trans (by decide +kernel)

private theorem natDecEqName : ResidentBigNumeric.externalName `Nat.decEq = `fir_big_ext_Nat_decEq := by
  unfold ResidentBigNumeric.externalName
  rw [ExtNames.name_toString_twoPart (a := "Nat") (b := "decEq") (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    ExtNames.string_replace_dot_underscore]
  rfl

private theorem names (k : Kind) : (declarations k).map (helper k) = primaryNames k := by
  apply Array.ext'
  cases k <;> simp [declarations, primaryNames, ResidentHash.externalDeclarations, helper, hashName, mixName, beqName]

private theorem supported {k : Kind} {d : Name} (hd : d ∈ (declarations k).toList) :
    (k = .hash ∧ d = `String.hash) ∨ (k = .hash ∧ d = `mixHash) ∨
    (k = .name ∧ d = ResidentName.declaration) := by
  cases k <;> simp [declarations, ResidentHash.externalDeclarations] at hd ⊢ <;> exact hd

private theorem helper_in {k : Kind} {d : Name} (hd : d ∈ (declarations k).toList) :
    helper k d ∈ (primaryNames k).toList := by
  rw [← names, Array.toList_map]; exact List.mem_map.mpr ⟨_, hd, rfl⟩

private theorem nonstring {k : Kind} {n : Name} (hn : n ∈ (primaryNames k).toList) :
    ResidentString.helperNames.contains n = false := by
  rw [str_helperNames_eq_plain]
  have ok : ((primaryNames k).toList.all fun n => !strPlainHelperNames.contains n) = true :=
    by cases k <;> decide +kernel
  simpa using List.all_eq_true.mp ok n hn

private theorem provider_name {k : Kind} {d : Name} (hd : d ∈ (declarations k).toList) :
    (provider k d).name = helper k d := by
  rcases supported hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem decl_facts {k : Kind} {d : Name} (hd : d ∈ (declarations k).toList) :
    SafePlan1ExtName d ∧ isFirSimpleName d = false ∧
    ResidentLinker.residentSignature? d = some (provider k d).signature ∧
    (provider k d).signature.params ≠ #[] ∧ helper k d ≠ d := by
  rcases supported hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [SafePlan1ExtName, helper, hashName, mixName, beqName] <;>
    refine ⟨by decide +kernel, by decide +kernel, optSig_eq_of_beq _ _ (by decide +kernel),
      by decide +kernel, by decide +kernel⟩

private def inputs (k : Kind) (d : Name) : Array Function :=
  if d == trigger k then
    match k with
    | .hash => ResidentString.internalFunctions
    | .name => #[ResidentString.stringDecEqFunction]
  else #[]

private def reference (k : Kind) (d : Name) : Fir.Wasm.Module :=
  { coreExtRefMod with functions := coreExtRefMod.functions ++ inputs k d }

private theorem checked {k : Kind} {d : Name} (hd : d ∈ (declarations k).toList) :
    let f := provider k d
    f.body.all noRuntimeOpBool = true ∧ f.body.all noGlobalAccessBool = true ∧
    callsAllFirInstr.callsAllFirList f.body = true ∧
    ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup ∧
    ((collectLabels f.body).map (·.name)).Nodup ∧ checkFnOk (reference k d) f = true := by
  rcases supported hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [provider, ResidentHash.stringHashFunction, hashName]; decide +kernel
  · simp only [provider, ResidentHash.mixHashFunction, mixName]; decide +kernel
  · simp only [provider, ResidentName.beqFunction, nameCompare, beqName,
      reference, inputs, ResidentString.stringDecEqFunction, stringDecision, natDecEqName, decEqName]
    decide +kernel

private theorem required_in {k : Kind} {d : Name}
    {f : Function} (hf : f ∈ (inputs k d).toList) :
    d = trigger k ∧ f ∈ (Support.required (dependencies k)).toList := by
  unfold inputs at hf
  split at hf
  · rename_i h
    refine ⟨beq_iff_eq.mp h, ?_⟩
    cases k with
    | hash => exact Support.internal hf
    | name =>
      simp only [List.mem_singleton] at hf
      subst f; exact Support.decEq_required
  · cases hf

private theorem primary_valid {k : Kind} {d : Name} (hd : d ∈ (declarations k).toList)
    (dst : Fir.Wasm.Module) (core : CoreHelpersInModule dst)
    (sig : ∀ g ∈ dst.functions.toList, dst.checkIndex.callSignature? (.declaration g.name) = some g.signature)
    (need : d = trigger k → ∀ g ∈ (Support.required (dependencies k)).toList, g ∈ dst.functions.toList) :
    validateFunctionWithIndex dst.checkIndex dst (provider k d) = .ok () := by
  obtain ⟨_, _, _, locals, labels, check⟩ := checked hd
  refine validateFunction_of_checkFnOk (reference k d) dst (provider k d) locals labels
    (fun _ => by simp [core.mem]) (fun idx ty hg => by
      simp [reference, coreExtRefMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hg)
    (refMod_calls_of_fns (reference k d) dst rfl ?_) check
  intro g hg
  rw [reference, Array.toList_append] at hg
  rcases List.mem_append.mp hg with h | h
  · exact coreExtRefMod_calls dst core g h
  · obtain ⟨triggered, belongs⟩ := required_in h
    exact sig g (need triggered g belongs)

/-- Helpers that have to be installed in this step, excluding ones
that earlier steps already made available. -/
def supplement (k : Kind) (m : Fir.Wasm.Module) (ds : Array Name) : Array Function :=
  if ds.contains (trigger k) then Support.added m (dependencies k) else #[]

def prepared (k : Kind) (m : Fir.Wasm.Module) (ds : Array Name) : Fir.Wasm.Module :=
  if ds.contains (trigger k) then Support.result m (dependencies k) else m

def active (k : Kind) (m : Fir.Wasm.Module) : Array Name :=
  (declarations k).filter (hits m)

def added (k : Kind) (m : Fir.Wasm.Module) (ds : Array Name) : Array Function :=
  supplement k m ds ++ ds.map (provider k)

def result (k : Kind) (m : Fir.Wasm.Module) (ds : Array Name) : Fir.Wasm.Module :=
  let base := prepared k m ds
  let fns := base.functions.map (FlatCoverage.replace ds (helper k)) ++ ds.map (provider k)
  { base with
    imports := m.imports.filter (fun i => match i.declaration? with
      | some d => !ds.contains d | none => true)
    functions := fns
    exports := (ds.map (helper k)).foldl Fir.Wasm.addUnique base.exports
    runtimeOperations := collectRuntimeOps fns }

private theorem active_iff {k : Kind} {m : Fir.Wasm.Module} {d : Name} :
    d ∈ (active k m).toList ↔ d ∈ (declarations k).toList ∧ hits m d = true := by
  rw [active, Array.toList_filter, List.mem_filter]

private theorem supplement_sub {m : Fir.Wasm.Module} {k : Kind} {ds : Array Name} {f : Function}
    (h : f ∈ (supplement k m ds).toList) :
    ds.contains (trigger k) = true ∧ f ∈ (Support.added m (dependencies k)).toList := by
  unfold supplement at h; split at h
  · exact ⟨by assumption, h⟩
  · cases h

private theorem prepared_shape (k : Kind) (m : Fir.Wasm.Module) (ds : Array Name) :
    (prepared k m ds).functions = m.functions ++ supplement k m ds ∧
    (prepared k m ds).exports = ((supplement k m ds).map (·.name)).foldl Fir.Wasm.addUnique m.exports ∧
    (prepared k m ds).imports = m.imports := by
  unfold prepared supplement
  cases h : ds.contains (trigger k) <;> simp [Support.result]

private theorem no_primary {k : Kind} {m : Fir.Wasm.Module} {pre : Array Function}
    (state : Support.Ready m pre) (ds : Array Name) (n : Name) (hn : n ∈ (primaryNames k).toList)
    (noFn : m.functions.any (·.name == n) = false) (noExp : m.exports.contains n = false) :
    (prepared k m ds).functions.any (·.name == n) = false ∧
    (prepared k m ds).exports.contains n = false := by
  have separate (f : Function) (hf : f ∈ (supplement k m ds).toList) (he : f.name = n) : False := by
    have hh := (Support.facts state (supplement_sub hf).2).1
    rw [he, nonstring hn] at hh; cases hh
  rw [(prepared_shape k m ds).1, (prepared_shape k m ds).2.1]
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨g, hg, he⟩ := Array.any_eq_true'.mp hit
    rcases Array.mem_append.mp hg with h | h
    · rw [Array.any_eq_true'.mpr ⟨g, h, he⟩] at noFn; cases noFn
    · exact separate _ (Array.mem_toList_iff.mpr h) (beq_iff_eq.mp he)
  · apply Bool.eq_false_iff.mpr
    intro hit
    rcases foldl_addUnique_mem _ _ _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hit)) with h | h
    · rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp h)] at noExp; cases noExp
    · rw [Array.toList_map] at h
      obtain ⟨g, hg, he⟩ := List.mem_map.mp h
      exact separate g hg he

private structure Conditions (k : Kind) (m : Fir.Wasm.Module) (pre : Array Function) : Prop where
  ready : Support.Ready m pre
  memory : m.memory = some ResidentRuntime.residentMemory
  unreserved : ∀ n ∈ (primaryNames k).toList,
    m.functions.any (·.name == n) = false ∧ m.exports.contains n = false
  one : ∀ d ∈ (active k m).toList,
    ∃ imp, m.imports.filter (·.declaration? == some d) = #[imp] ∧
      imp.signature = (provider k d).signature
  nat : m.functions.any (·.name == ResidentBigNumeric.externalName `Nat.decEq) = true

private theorem Conditions.free {k : Kind} {m : Fir.Wasm.Module} {pre : Array Function}
    (c : Conditions k m pre) (ds : Array Name) (d : Name) (hd : d ∈ (declarations k).toList) :
    (prepared k m ds).functions.any (·.name == helper k d) = false ∧
    (prepared k m ds).exports.contains (helper k d) = false := by
  obtain ⟨fn, exp⟩ := c.unreserved _ (helper_in hd)
  exact no_primary c.ready ds _ (helper_in hd) fn exp

private theorem hash_functions (m : Fir.Wasm.Module) :
    let ds := active .hash m
    ResidentHash.functions.filter (fun f => (ds.map ResidentHash.externalName).contains f.name) =
      ds.map (provider .hash) := by
  have ne : ResidentHash.externalName `String.hash ≠ ResidentHash.externalName `mixHash := by
    rw [hashName, mixName]; decide +kernel
  apply Array.ext'
  cases hs : hits m `String.hash <;> cases hm : hits m `mixHash <;>
    simp [active, declarations, ResidentHash.externalDeclarations, ResidentHash.functions,
      hs, hm,
      provider, show ResidentHash.stringHashFunction.name = ResidentHash.externalName `String.hash from rfl,
      show ResidentHash.mixHashFunction.name = ResidentHash.externalName `mixHash from rfl, ne, Ne.symm ne]

private theorem hash_lookup (d : Name) (hd : d ∈ (declarations .hash).toList) :
    ResidentHash.expectedSignature? d = some (provider .hash d).signature ∧
    ResidentHash.functions.find? (·.name == ResidentHash.externalName d) = some (provider .hash d) ∧
    ((provider .hash d).signature == (provider .hash d).signature) = true ∧
    (hashSig (provider .hash d) == (provider .hash d).signature) = true := by
  simp only [declarations, ResidentHash.externalDeclarations, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> refine ⟨optSig_eq_of_beq _ _ (by decide +kernel), ?_, by decide +kernel, by decide +kernel⟩
  · simp [ResidentHash.functions, ← Array.find?_toList, provider,
      show ResidentHash.stringHashFunction.name = ResidentHash.externalName `String.hash from rfl]
  · simp [ResidentHash.functions, ← Array.find?_toList, provider,
      show ResidentHash.stringHashFunction.name = ResidentHash.externalName `String.hash from rfl,
      show ResidentHash.mixHashFunction.name = ResidentHash.externalName `mixHash from rfl, hashName, mixName]

private theorem apply_hash {m : Fir.Wasm.Module} {pre : Array Function}
    (c : Conditions .hash m pre) (activeH : (active .hash m).isEmpty = false) :
    rlApplyStep false .hashAvailable m = .ok (result .hash m (active .hash m)) := by
  let ds := active .hash m
  have memory : (m.memory == some ResidentRuntime.residentMemory) = true := by
    rw [c.memory]; decide +kernel
  suffices run : ResidentHash.internalizeAvailable m false = .ok (result .hash m ds) by
    unfold rlApplyStep rlTransform; dsimp only; rw [run]; rfl
  unfold ResidentHash.internalizeAvailable
  have ds_eq : ResidentHash.externalDeclarations.filter
      (fun d => m.imports.any (·.declaration? == some d)) = ds := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, memory, ds_eq,
    show ds.isEmpty = false from activeH, Bind.bind, Except.bind, pure, Except.pure]
  cases hs : ds.contains `String.hash <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Support.ensure c.ready #[] (by decide +kernel),
      Except.mapError]
  all_goals
    rw [forIn_array_unit_ok ds _ (fun d hd => by
      have mem := (active_iff.mp hd).1
      obtain ⟨i, one, sig⟩ := c.one d hd
      obtain ⟨exp, find, test1, test2⟩ := hash_lookup d mem
      have eq := provider_name mem
      have free := c.free ds d mem
      change (provider .hash d).name = ResidentHash.externalName d at eq
      change (prepared .hash m ds).functions.any (·.name == ResidentHash.externalName d) = false ∧
        (prepared .hash m ds).exports.contains (ResidentHash.externalName d) = false at free
      simp only [prepared, trigger, hs, Bool.false_eq_true, ↓reduceIte, dependencies] at free
      simp only [show (Support.result m #[]).imports = m.imports from rfl, one, exp, find, List.size_toArray, List.length_singleton,
        getElem!_pos #[i] 0 (by simp), List.getElem_toArray, List.getElem_cons_zero, sig, test1,
        test2, beq_self_eq_true, Bool.and_self, ↓reduceIte, eq, free.1, free.2, Bool.or_self, Bool.false_eq_true]
      rfl)]
    have sel : ResidentHash.functions.filter (fun f => (ds.map ResidentHash.externalName).contains f.name) =
        ds.map (provider .hash) := hash_functions m
    dsimp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [sel]
    simp only [result, prepared, trigger, hs, Bool.false_eq_true, ↓reduceIte, dependencies]; rfl

private theorem name_active (m : Fir.Wasm.Module) :
    active .name m = if hits m ResidentName.declaration then #[ResidentName.declaration] else #[] := by
  apply Array.ext'
  cases h : hits m ResidentName.declaration <;> simp [active, declarations, h]

private theorem apply_name {m : Fir.Wasm.Module} {pre : Array Function}
    (c : Conditions .name m pre) (activeN : (active .name m).isEmpty = false) :
    rlApplyStep false .nameAvailable m = .ok (result .name m (active .name m)) := by
  have ds : active .name m = #[ResidentName.declaration] := by
    rw [name_active] at activeN ⊢
    split <;> first | rfl | (rename_i hn; simp [hn] at activeN)
  let d := ResidentName.declaration
  let ds' := #[d]
  let base := prepared .name m ds'
  have present : d ∈ (active .name m).toList := by rw [ds]; simp [d]
  obtain ⟨i, one, sig⟩ := c.one _ present
  have memory : (m.memory == some ResidentRuntime.residentMemory) = true := by
    rw [c.memory]; decide +kernel
  have same : (i.signature == ResidentName.signature) = true := by rw [sig]; decide +kernel
  have ensure : (ResidentString.ensureHelpers m #[`String.decEq]).mapError ResidentName.LinkError.stringHelpers =
      .ok base := by
    rw [Support.ensure c.ready _ (by decide +kernel)]
    simp [base, prepared, trigger, dependencies, ds', d, Except.mapError]
  have nat : base.functions.any (·.name == ResidentBigNumeric.externalName `Nat.decEq) = true := by
    rw [show base.functions = m.functions ++ supplement .name m ds' from (prepared_shape _ _ _).1]
    obtain ⟨g, hg, eq⟩ := Array.any_eq_true'.mp c.nat
    exact Array.any_eq_true'.mpr ⟨_, Array.mem_append.mpr (.inl hg), eq⟩
  have free : base.functions.any (·.name == ResidentName.helperName) = false ∧
      base.exports.contains ResidentName.helperName = false := c.free ds' d (active_iff.mp present).1
  have rename : (fun n => if n == d then ResidentName.helperName else n) =
      fun n => if ds'.contains n then helper .name n else n := by
    funext n; simp [helper, ds']
  have filt : m.imports.filter (·.declaration? != some d) = m.imports.filter (fun imp =>
      match imp.declaration? with | some n => !ds'.contains n | none => true) := by
    apply Array.ext'; rw [Array.toList_filter, Array.toList_filter]
    apply List.filter_congr
    intro imp _
    cases imp.declaration? <;> apply Bool.eq_iff_iff.mpr <;> simp [bne_iff_ne, ds']
  dsimp only [d] at one rename filt
  have run : ResidentName.internalizeAvailable m false = .ok (result .name m ds') := by
    unfold ResidentName.internalizeAvailable
    simp only [Bool.false_eq_true, ↓reduceIte, memory, one, getElem!_pos #[i] 0 (by simp),
      List.size_toArray, List.length_singleton, List.getElem_toArray, List.getElem_cons_zero,
      show (#[i]).isEmpty = false from rfl, same, beq_self_eq_true, Bool.and_self, ensure, Bind.bind, Except.bind, pure, Except.pure,
      nat, free.1, free.2, Bool.or_self, nameInstr, rename,
      show base.imports = m.imports from (prepared_shape _ _ _).2.2, filt]
    simp only [result, Array.push_eq_append, show ds'.map (provider .name) = #[ResidentName.beqFunction]
      by simp [ds', provider], show ds'.map (helper .name) = #[ResidentName.helperName]
      by simp [ds', helper]]
    rfl
  unfold rlApplyStep rlTransform
  dsimp only; rw [ds, run]; rfl

private theorem apply_empty {k : Kind} {m : Fir.Wasm.Module} {pre : Array Function}
    (c : Conditions k m pre) (empty : (active k m).isEmpty = true) :
    rlApplyStep false (step k) m = .ok m := by
  have memory : (m.memory == some ResidentRuntime.residentMemory) = true := by
    rw [c.memory]; decide +kernel
  cases k with
  | hash =>
    unfold active declarations hits at empty
    unfold rlApplyStep step rlTransform ResidentHash.internalizeAvailable
    simp only [Bool.false_eq_true, ↓reduceIte, memory, empty,
      pure, Except.pure, Except.mapError]
  | name =>
    have absent : hits m ResidentName.declaration = false := by
      rw [name_active] at empty
      cases h : hits m ResidentName.declaration <;> simp [h] at empty ⊢
    have none : m.imports.filter (·.declaration? == some ResidentName.declaration) = #[] := by
      rw [Array.filter_eq_empty_iff]
      intro i hi he
      have hh : m.imports.any (·.declaration? == some ResidentName.declaration) = true :=
        Array.any_eq_true'.mpr ⟨i, hi, he⟩
      unfold hits at absent; rw [absent] at hh; cases hh
    unfold rlApplyStep step rlTransform ResidentName.internalizeAvailable
    simp only [Bool.false_eq_true, ↓reduceIte, memory, none, Array.isEmpty_empty,
      pure, Except.pure, Except.mapError]

private theorem clear {k : Kind} {b : Bool} {P : Prop} (h : SlotClear (step k) b P) :
    b = false ∨ P := by cases k <;> exact h

private theorem conditions (k : Kind) (m : Fir.Wasm.Module) (pre : Array Function)
    (rem : Array Fir.Wasm.Import) (imps : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ rem)
    (col : collectRuntimeOps m.functions = m.runtimeOperations)
    (mem : m.memory = some ResidentRuntime.residentMemory)
    (valid : ValidExtImps rem)
    (sig : ∀ i ∈ rem.toList, ∀ d, i.declaration? = some d → (declarations k).contains d = true →
      some (provider k d).signature = some i.signature)
    (inPre : ∀ f ∈ pre.toList, f ∈ m.functions.toList)
    (noFn : ∀ f ∈ m.functions.toList, SlotClear (step k) (owned k f.name) (EarlierString pre f))
    (noExp : ∀ e ∈ m.exports.toList, SlotClear (step k) (owned k e) (∃ f ∈ pre.toList, f.name = e))
    (noImp : ∀ i ∈ rem.toList, ∀ d, i.declaration? = some d → owned k d = false)
    (dec : m.functions.any (·.name == ResidentRelease.decrementOnceName) = true)
    (num : ∀ n ∈ ResidentNumeric.helperNames.toList, m.functions.any (·.name == n) = true)
    (big : ∀ n ∈ ResidentBigNumeric.helperNames.toList, m.functions.any (·.name == n) = true) :
    Conditions k m pre := by
  have outside (n : Name) (h : ResidentString.helperNames.contains n = true) :
      owned k n = true := by simp only [owned, h, Bool.or_true]
  have present (f : Function) (hf : f ∈ m.functions.toList) (h : owned k f.name = true) :
      EarlierString pre f := (clear (k := k) (noFn f hf)).resolve_left (by rw [h]; decide)
  have exported (n : Name) (hn : n ∈ m.exports.toList) (h : owned k n = true) :
      ∃ f ∈ pre.toList, f.name = n := (clear (k := k) (noExp n hn)).resolve_left (by rw [h]; decide)
  have ready : Support.Ready m pre := by
    refine ⟨fun f hf ho => present f hf (outside _ ho), fun n hn ho => exported n hn (outside _ ho),
      ?_, inPre, num, dec, col⟩
    intro n hn
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨i, hi, he⟩ := (hits_iff imps n).mp hh
    have eq := noImp i hi n he
    rw [outside _ hn] at eq; cases eq
  refine ⟨ready, mem, ?_, ?_, ?_⟩
  · intro n hn
    have ho : owned k n = true := by
      rw [owned, names, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hn)]
      rfl
    have fresh : m.functions.any (·.name == n) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨f, hf, he⟩ := Array.any_eq_true'.mp h
      have eq := beq_iff_eq.mp he
      have str := (present f (Array.mem_toList_iff.mpr hf) (eq.symm ▸ ho)).name
      rw [eq, nonstring hn] at str; cases str
    refine ⟨fresh, ?_⟩
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨f, hf, heq⟩ := exported n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp he)) ho
    have yes : m.functions.any (·.name == n) = true :=
      Array.any_eq_true'.mpr ⟨f, Array.mem_toList_iff.mp (inPre _ hf), beq_iff_eq.mpr heq⟩
    rw [yes] at fresh; cases fresh
  · intro d hd
    obtain ⟨h, has⟩ := active_iff.mp hd
    obtain ⟨i, hi, he⟩ := (hits_iff imps d).mp has
    exact ⟨i, imp_filter_single_of_valid m rem imps valid d i hi he,
      (Option.some.inj (sig i hi d he (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp h)))).symm⟩
  · apply big
    rw [ResidentBigNumeric.helperNames, Array.toList_append, List.mem_append,
      ResidentBigNumeric.externalHelperNames, Array.toList_map]
    exact .inr (List.mem_map.mpr ⟨`Nat.decEq, by decide +kernel, rfl⟩)

private theorem cases_added {k : Kind} {m : Fir.Wasm.Module} {f : Function}
    (h : f ∈ (added k m (active k m)).toList) :
    f ∈ (supplement k m (active k m)).toList ∨
      ∃ d ∈ (active k m).toList, provider k d = f := by
  rwa [added, Array.toList_append, List.mem_append, Array.toList_map, List.mem_map] at h

private theorem specs {k : Kind} {m : Fir.Wasm.Module} {pre : Array Function}
    (c : Conditions k m pre) {f : Function} (h : f ∈ (added k m (active k m)).toList) :
    owned k f.name = true ∧ (∀ i ∈ f.body, NoRuntimeOpInstr i) ∧
    f.body.all noGlobalAccessBool = true ∧ callsAllFirInstr.callsAllFirList f.body = true := by
  rcases cases_added h with hf | ⟨d, hd, rfl⟩
  · obtain ⟨name, rest⟩ := Support.facts c.ready (supplement_sub hf).2
    exact ⟨by simp only [owned, name, Bool.or_true], rest⟩
  · have mem := (active_iff.mp hd).1
    obtain ⟨nr, ng, cf, _⟩ := checked mem
    refine ⟨?_, fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp nr i hi), ng, cf⟩
    rw [owned, names, provider_name mem, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (helper_in mem))]
    rfl

private theorem disjoint {k : Kind} {m : Fir.Wasm.Module} {pre : Array Function}
    (c : Conditions k m pre) {f : Function} (h : f ∈ (added k m (active k m)).toList) :
    ∀ g ∈ m.functions.toList, f.name ≠ g.name := by
  rcases cases_added h with hf | ⟨d, hd, rfl⟩
  · exact Support.disjoint c.ready (supplement_sub hf).2
  · intro g hg he
    have mem := (active_iff.mp hd).1
    rw [provider_name mem] at he
    have absent := (c.unreserved _ (helper_in mem)).1
    have present : m.functions.any (·.name == helper k d) = true :=
      Array.any_eq_true'.mpr ⟨g, Array.mem_toList_iff.mp hg, beq_iff_eq.mpr he.symm⟩
    rw [present] at absent; cases absent

private theorem origin {k : Kind} {m : Fir.Wasm.Module} {pre : Array Function}
    (c : Conditions k m pre) : ProviderOrigin (step k) (added k m (active k m)) := by
  cases k with
  | name => intro eq; cases eq
  | hash =>
    intro f hf hn
    rcases cases_added hf with h | ⟨d, hd, rfl⟩
    · obtain ⟨on, sub⟩ := supplement_sub h
      obtain ⟨real, closed⟩ := Support.batch c.ready _ _ sub hn
      refine ⟨real, fun hi g hg => ?_⟩
      simp only [added, supplement, on, ↓reduceIte, Array.toList_append, List.mem_append]
      exact .inl (closed hi _ hg)
    · have h := (active_iff.mp hd).1
      rw [provider_name h, nonstring (helper_in h)] at hn; cases hn

private theorem map_names {k : Kind} {m : Fir.Wasm.Module} :
    ((active k m).map (provider k)).map (·.name) = (active k m).map (helper k) := by
  apply Array.ext'
  simp only [Array.toList_map, List.map_map]
  apply List.map_congr_left
  intro d hd
  exact provider_name (active_iff.mp hd).1

private theorem added_nodup {k : Kind} {m : Fir.Wasm.Module} {pre : Array Function}
    (c : Conditions k m pre) : ((added k m (active k m)).map (·.name)).toList.Nodup := by
  rw [added, Array.map_append, map_names, Array.toList_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · unfold supplement
    split
    · exact Support.nodup m _
    · simp
  · have nd : ((declarations k).map (helper k)).toList.Nodup := by
      rw [names]; cases k <;> decide +kernel
    rw [Array.toList_map] at nd
    rw [active, Array.toList_map, Array.toList_filter]
    exact nd.sublist (List.filter_sublist.map _)
  · intro a ha b hb eq
    rw [Array.toList_map] at ha hb
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
    have h := (Support.facts c.ready (supplement_sub hf).2).1
    rw [eq, nonstring (helper_in (active_iff.mp hd).1)] at h; cases h

private theorem validate {k : Kind} {m : Fir.Wasm.Module} {pre : Array Function}
    (c : Conditions k m pre)
    (dst : Fir.Wasm.Module) (core : CoreHelpersInModule dst)
    (sig : ∀ g ∈ dst.functions.toList, dst.checkIndex.callSignature? (.declaration g.name) = some g.signature)
    (prior : ∀ g ∈ pre.toList, g ∈ dst.functions.toList)
    (new : ∀ g ∈ (added k m (active k m)).toList, g ∈ dst.functions.toList)
    (f : Function) (hf : f ∈ (added k m (active k m)).toList) :
    validateFunctionWithIndex dst.checkIndex dst f = .ok () := by
  have aux (on : (active k m).contains (trigger k) = true) :
      ∀ g ∈ (Support.added m (dependencies k)).toList, g ∈ dst.functions.toList := by
    intro g hg
    apply new
    simp only [added, supplement, on, ↓reduceIte, Array.toList_append, List.mem_append]
    exact .inl hg
  rcases cases_added hf with hs | ⟨d, hd, rfl⟩
  · obtain ⟨on, sub⟩ := supplement_sub hs
    have allowed (n : Name) (hn : n ∈ (dependencies k).toList) :
        ResidentString.availableExternalDeclarations.contains n = true := by
      cases k <;> simp [dependencies] at hn
      subst n; decide +kernel
    exact Support.valid c.ready allowed (by cases k <;> decide +kernel) dst core sig prior (aux on) f sub
  · apply primary_valid (active_iff.mp hd).1 dst core sig
    intro he g hg
    rw [he] at hd
    exact (Support.complete c.ready hg).elim (prior g)
      (aux (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hd)) g)

private theorem exports (k : Kind) (m : Fir.Wasm.Module) :
    (result k m (active k m)).exports =
      ((added k m (active k m)).map (·.name)).foldl Fir.Wasm.addUnique m.exports := by
  simp only [result, added, Array.map_append, map_names, (prepared_shape k m (active k m)).2.1,
    Array.foldl_append]

private theorem shape {k : Kind} {m : Fir.Wasm.Module} {pre : Array Function}
    (c : Conditions k m pre) (sk : Array Function) (ops : Array RuntimeOp) (decls : Array Name)
    (rt : RuntimeOp → Option Name) (ext : Name → Option Name)
    (form : m.functions = sk ++ #[plan2ExtProbe ops decls rt ext] ++ pre)
    (empty : ∀ f ∈ sk.toList, f.body = [])
    (nr : ∀ f ∈ pre.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (fir : ∀ f ∈ pre.toList, callsAllFirInstr.callsAllFirList f.body = true)
    (complete : ∀ d ∈ decls.toList, (declarations k).contains d = true →
      d ∈ (active k m).toList ∧ ext d = none)
    (rtFir : ∀ op nm, rt op = some nm → isFirSimpleName nm = true)
    (extFir : ∀ d nm, ext d = some nm → isFirSimpleName nm = true) :
    let ds := active k m
    let next := fun d => if (declarations k).contains d then some (helper k d) else ext d
    (result k m ds).functions = sk ++ #[plan2ExtProbe ops decls rt next] ++ pre ++ added k m ds ∧
    (result k m ds).runtimeOperations = m.runtimeOperations := by
  intro ds next
  have sub (d : Name) (hd : d ∈ ds.toList) : (declarations k).contains d = true :=
    Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (active_iff.mp hd).1)
  have fns : (result k m ds).functions = sk ++ #[plan2ExtProbe ops decls rt next] ++ pre ++
      added k m ds := by
    have mapped := rewrite_all ds (helper k) (declarations k).contains ops decls rt ext sk
      (pre ++ supplement k m ds) empty (by
        intro f hf; rw [Array.toList_append] at hf
        rcases List.mem_append.mp hf with h | h
        · exact nr f h
        · exact (Support.facts c.ready (supplement_sub h).2).2.1) (by
        intro f hf; rw [Array.toList_append] at hf
        rcases List.mem_append.mp hf with h | h
        · exact fir f h
        · exact (Support.facts c.ready (supplement_sub h).2).2.2.2)
      sub complete (fun d hd => (decl_facts (active_iff.mp hd).1).2.1) rtFir extFir
      (by cases k <;> decide +kernel)
    simp only [result, (prepared_shape k m ds).1, form]
    rw [Array.append_assoc (xs := sk ++ #[plan2ExtProbe ops decls rt ext]), mapped]
    simp only [next, added, Array.append_assoc]
  refine ⟨fns, ?_⟩
  change collectRuntimeOps (result k m ds).functions = _
  rw [fns, FlatCoverage.runtime _ _ _ ops decls rt ext next empty nr
    (fun f hf => (specs c hf).2.1), ← form, c.ready.collected]

private theorem disjoint_names (k : Kind) (n : Name) (h : owned k n = true) :
    helperCheck n = true := by
  have ok : ((primaryNames k ++ strPlainHelperNames).toList.all helperCheck) = true :=
    by cases k <;> decide +kernel
  apply List.all_eq_true.mp ok
  rw [owned, names, str_helperNames_eq_plain, Bool.or_eq_true] at h
  rw [Array.toList_append, List.mem_append]
  exact h.imp (fun m => Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp m))
    (fun m => Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp m))

/-- The two passes differ in their external imports, trigger and helper
tables. They share the proof that a prior String installation is reused
and that only missing helpers are appended and exported. -/
def family (k : Kind) : OutOfLineExternalFamily where
  step := step k
  ownsDecl := (declarations k).contains
  expectedSig := fun d => some (provider k d).signature
  helperNameOf := helper k
  ownsHelper := owned k
  declSafe := by
    intro d hd
    exact (decl_facts (k := k) (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd))).1
  sigAgrees := by
    intro d sig hd hi
    have facts := decl_facts (k := k) (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd))
    exact facts.2.2.1.symm.trans (optSig_eq_of_beq _ _ hi)
  paramsNonEmpty := by
    intro d sig hd eq
    cases eq
    exact (decl_facts (k := k) (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd))).2.2.2.1
  helperOfOwned := by
    intro d hd
    have h : d ∈ (declarations k).toList := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd)
    refine ⟨?_, (decl_facts h).2.2.2.2⟩
    rw [owned, names, Bool.or_eq_true]
    exact .inl (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (helper_in h)))
  helperDisjoint := fun n hn => helper_facts _ (disjoint_names k n hn)
  step_ok := by
    intro m sk ops decls rt ext pre rem _ form empty nr fir imps col mem valid hRem hOrig
      noFn noExp noImp _ _ _ _ _ _ _ _ _ dec num big _ _ rtFir extFir _
    have c := conditions k m pre rem imps col mem valid (fun i hi d he => (hRem i hi d he).2.2)
      (fun f hf => by rw [form, Array.toList_append]; exact List.mem_append_right _ hf)
      noFn noExp noImp dec num big
    have active_of (i : Fir.Wasm.Import) (hi : i ∈ rem.toList) (d : Name)
        (he : i.declaration? = some d) (ho : (declarations k).contains d = true) :
        d ∈ (active k m).toList :=
      active_iff.mpr ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ho),
        (hits_iff imps d).mpr ⟨i, hi, he⟩⟩
    have complete (d : Name) (hd : d ∈ decls.toList) (ho : (declarations k).contains d = true) :
        d ∈ (active k m).toList ∧ ext d = none := by
      obtain ⟨absent, i, hi, he⟩ := hOrig d hd ho
      exact ⟨active_of _ hi _ he ho, absent⟩
    let ds := active k m
    cases test : ds.isEmpty with
    | true =>
      have missing (d : Name) (hd : d ∈ decls.toList) : (declarations k).contains d = false := by
        apply Bool.eq_false_iff.mpr
        intro ho
        have h : d ∈ ds.toList := (complete d hd ho).1
        rw [Array.isEmpty_iff.mp test] at h; cases h
      have same : plan2ExtProbe ops decls rt
          (fun d => if (declarations k).contains d then some (helper k d) else ext d) =
          plan2ExtProbe ops decls rt ext := by
        apply plan2ExtProbe_congr
        intro d hd; simp only [missing d hd, Bool.false_eq_true, ↓reduceIte]
      have filt : rem.filter (fun i => match i.declaration? with
          | some d => !(declarations k).contains d | none => true) = rem := by
        apply Array.filter_eq_self.mpr
        intro i hi
        cases he : i.declaration? with
        | none => rfl
        | some d =>
          simp only [missing d (hRem i (Array.mem_toList_iff.mpr hi) d he).1, Bool.not_false]
      have orig : ProviderOrigin (step k) #[] := by
        cases k with
        | hash => intro f hf; cases hf
        | name => intro h; cases h
      refine ⟨m, #[], apply_empty c test, ?_, rfl, imps.trans (congrArg (_ ++ ·) filt.symm),
        mem, rfl, rfl, rfl, rfl, rfl, id, fun _ h => h, fun _ h => .inl h, by simp, by simp,
        by simp, ?_, orig, by simp⟩
      · rw [form, Array.append_empty, same]
      · intro i hi d he ho
        rw [missing d (hRem i hi d he).1] at ho; cases ho
    | false =>
      have run : rlApplyStep false (step k) m = .ok (result k m ds) := by
        cases k with
        | hash => exact apply_hash c test
        | name => exact apply_name c test
      have add := shape c sk ops decls rt ext form empty nr fir complete rtFir extFir
      have fields : (result k m ds).memory = some ResidentRuntime.residentMemory ∧
          (result k m ds).globals = m.globals ∧ (result k m ds).initializers = m.initializers ∧
          (result k m ds).closureDispatch = m.closureDispatch ∧
          (result k m ds).closureDescriptors = m.closureDescriptors ∧
          (result k m ds).dataSegments = m.dataSegments := by
        cases h : ds.contains (trigger k) <;> simp only [result, prepared, h, Bool.false_eq_true,
          ↓reduceIte, Support.result, mem, and_self]
      obtain ⟨memory, globals, init, dispatch, descr, data⟩ := fields
      refine ⟨result k m ds, added k m ds, run, add.1, add.2,
        imp_filter_drop_owned m rem imps (declarations k).contains ds (fun d hd =>
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (active_iff.mp hd).1)) active_of,
        memory, globals, init, dispatch, descr, data, ?_, ?_, ?_, added_nodup c,
        fun _ hf => disjoint c hf, fun _ hf => ?_, ?_, origin c, validate c⟩
      · rw [exports k m]; exact foldl_addUnique_nodup _ _
      · rw [exports k m]; exact foldl_addUnique_sub _ _
      · rw [exports k m]; exact foldl_addUnique_mem _ _
      · obtain ⟨ho, rest⟩ := specs c hf; exact ⟨.inl ho, rest⟩
      · intro i hi d he ho
        refine ⟨provider k d, ?_, provider_name (active_iff.mp (active_of i hi d he ho)).1,
          Option.some.inj ((hRem i hi d he).2.2 ho)⟩
        rw [added, Array.toList_append, List.mem_append, Array.toList_map]
        exact .inr (List.mem_map.mpr ⟨d, active_of i hi d he ho, rfl⟩)

def catalogOf (k : Kind) : SuiteCatalog :=
  catalog (family k) (declarations k) (primaryNames k ++ strPlainHelperNames)
    (by change step k ∈ plan2AllExtSteps; cases k <;> decide +kernel) (fun _ => rfl)
    (by
      intro n
      change owned k n = _
      rw [owned, names, str_helperNames_eq_plain]
      apply Bool.eq_iff_iff.mpr; simp)
    (by change ((declarations k).toList.all fun d =>
          !(primaryNames k ++ strPlainHelperNames).contains d &&
            clean (step k) (helper k) (fun n => some (provider k n).signature) d) = true
        cases k <;> decide +kernel)

def withHash : SuiteCatalog :=
  SuiteCatalog.joinShared PlatformCoverage.withPlatform (catalogOf .hash) rfl (by decide +kernel)

/-- All catalogs through Hash and Name, permitting calls to coexist with
any selection of previously registered external declarations. -/
def withName : SuiteCatalog :=
  SuiteCatalog.joinShared withHash (catalogOf .name) rfl (by decide +kernel)

end HashNameCoverage

end Fir.Compiler.LinkCoverageGeneral
