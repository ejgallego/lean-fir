import Fir.Compiler.RuntimeOps
import Fir.Wasm.LowerInversion

/-!
# Cached call operations in lowered functions

An initializer is discovered from a zero-argument named call in source LCNF.
Successful lowering emits the matching cache-set operation in that call's
function body; the runtime-operation table then carries it through the
tail-call pass.
-/

namespace Fir.Compiler.Coverage

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm

mutual

/-- A source occurrence that contributes a name to lazy-cache initializers. -/
inductive CacheCallSource (name : Name) : LCNF.Code .impure → Prop where
  | letValue {decl : LCNF.LetDecl .impure} {continuation : LCNF.Code .impure}
      (call : decl.value = .fap name #[]) :
      CacheCallSource name (.let decl continuation)
  | letContinuation {decl : LCNF.LetDecl .impure} {continuation : LCNF.Code .impure}
      (inside : CacheCallSource name continuation) :
      CacheCallSource name (.let decl continuation)
  | joinValue {decl : LCNF.FunDecl .impure} {continuation : LCNF.Code .impure}
      (inside : CacheCallSource name decl.value) :
      CacheCallSource name (.jp decl continuation)
  | joinContinuation {decl : LCNF.FunDecl .impure} {continuation : LCNF.Code .impure}
      (inside : CacheCallSource name continuation) :
      CacheCallSource name (.jp decl continuation)
  | alternative {cases : LCNF.Cases .impure} {alt : LCNF.Alt .impure}
      (member : alt ∈ cases.alts.toList) (inside : CacheCallSourceAlt name alt) :
      CacheCallSource name (.cases cases)
  | objectSet {objectId index arg continuation}
      (inside : CacheCallSource name continuation) :
      CacheCallSource name (.oset objectId index arg continuation)
  | usizeSet {objectId index fieldId continuation}
      (inside : CacheCallSource name continuation) :
      CacheCallSource name (.uset objectId index fieldId continuation)
  | scalarSet {objectId width offset fieldId type continuation}
      (inside : CacheCallSource name continuation) :
      CacheCallSource name (.sset objectId width offset fieldId type continuation)
  | setTag {objectId tag continuation}
      (inside : CacheCallSource name continuation) :
      CacheCallSource name (.setTag objectId tag continuation)
  | inc {objectId amount check persistent continuation}
      (inside : CacheCallSource name continuation) :
      CacheCallSource name (.inc objectId amount check persistent continuation)
  | dec {objectId amount check persistent fields continuation}
      (inside : CacheCallSource name continuation) :
      CacheCallSource name (.dec objectId amount check persistent fields continuation)
  | delete {objectId continuation}
      (inside : CacheCallSource name continuation) :
      CacheCallSource name (.del objectId continuation)

inductive CacheCallSourceAlt (name : Name) : LCNF.Alt .impure → Prop where
  | ctor {info code} (inside : CacheCallSource name code) :
      CacheCallSourceAlt name (.ctorAlt info code)
  | default {code} (inside : CacheCallSource name code) :
      CacheCallSourceAlt name (.default code)

end

/-- Inserting one call target preserves every existing initializer name and
can add only that target. -/
private theorem mem_addUniqueName {names : Array Name} {inserted sought : Name}
    (member : sought ∈ addUniqueName names inserted) :
    sought ∈ names ∨ sought = inserted := by
  unfold addUniqueName at member
  split at member
  · exact Or.inl member
  · rcases Array.mem_push.mp member with old | eq
    · exact Or.inl old
    · exact Or.inr eq

/-- Appending straight-line instructions after a function body preserves an
instruction fragment already found in that body. -/
theorem Fragment.appendRight {code : List Instruction} {body suffix : List Instruction}
    (inside : Fragment code body) : Fragment code (body ++ suffix) := by
  induction inside with
  | here left right =>
      simpa [List.append_assoc] using
        (Fragment.here (code := code) left (right ++ suffix))
  | block member nested ih =>
      exact Fragment.block (List.mem_append_left suffix member) nested
  | loop member nested ih =>
      exact Fragment.loop (List.mem_append_left suffix member) nested
  | yes member nested ih =>
      exact Fragment.yes (List.mem_append_left suffix member) nested
  | no member nested ih =>
      exact Fragment.no (List.mem_append_left suffix member) nested

/-- A successful nullary named-call lowering contains its cache-set call in
the emitted value sequence. -/
theorem cacheSet_fragment_of_compileLetValue
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {name : Name} {valueCode : List Fir.Wasm.Instruction}
    (value : decl.value = .fap name #[])
    (compiled : Fir.Wasm.compileLetValue context decl = .ok valueCode) :
    ∃ kind, Fragment [.call (.runtime (.cacheSet name kind))] valueCode := by
  unfold Fir.Wasm.compileLetValue at compiled
  rw [value] at compiled
  cases valueKind : Fir.Wasm.letValueKind decl with
  | error error =>
      simp only [valueKind, Except.bind, Bind.bind] at compiled
      cases compiled
  | ok resultKind =>
      rw [valueKind] at compiled
      simp only [Bind.bind, Except.bind, pure, Except.pure] at compiled
      cases targetEq : context.program.findDecl? name with
      | none => simp [targetEq] at compiled
      | some target =>
          rw [targetEq] at compiled
          by_cases noParams : target.params.isEmpty = true
          · have noParams' : target.params.isEmpty = true := noParams
            cases resultKindEq : Fir.Wasm.effectiveDeclarationResultKind? target with
            | none => simp [noParams', resultKindEq] at compiled
            | some kind =>
                cases cacheIndexEq : context.cachedDeclarations.findIdx? (· == name) with
                | none => simp [noParams, resultKindEq, cacheIndexEq] at compiled
                | some cacheIndex =>
                    simp [noParams, resultKindEq, cacheIndexEq] at compiled
                    subst valueCode
                    refine ⟨kind, @Fragment.no
                      [.call (.runtime (.cacheSet name kind))]
                      [.globalGet (2 * cacheIndex) .uint32,
                        .ifElse []
                          [.call (.declaration name),
                            .call (.runtime (.cacheSet name kind)),
                            .globalSet (2 * cacheIndex + 1) kind,
                            .i32Const .uint32 1,
                            .globalSet (2 * cacheIndex) .uint32],
                        .globalGet (2 * cacheIndex + 1) kind]
                      []
                      [.call (.declaration name),
                        .call (.runtime (.cacheSet name kind)),
                        .globalSet (2 * cacheIndex + 1) kind,
                        .i32Const .uint32 1,
                        .globalSet (2 * cacheIndex) .uint32]
                      ?_ ?_⟩
                    · simp
                    · exact @Fragment.here
                        [.call (.runtime (.cacheSet name kind))]
                        [.call (.declaration name)]
                        [.globalSet (2 * cacheIndex + 1) kind,
                          .i32Const .uint32 1,
                          .globalSet (2 * cacheIndex) .uint32]
          · have paramsNonempty : target.params.isEmpty = false := by
              cases h : target.params.isEmpty <;> simp_all
            have sizeNeZero : target.params.size ≠ 0 := by
              intro sizeEq
              simp [Array.isEmpty, sizeEq] at paramsNonempty
            have zeroNeSize : 0 ≠ target.params.size := Ne.symm sizeNeZero
            simp [paramsNonempty, Fir.Wasm.compileDeclarationArguments, zeroNeSize] at compiled
            cases compiled

/-- A cached source call at a let binding emits its cache-set call as a
fragment of the containing compiled body. -/
theorem compileCode_cachedLet_fragment
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {continuation : LCNF.Code .impure} {name : Name} {body : List Fir.Wasm.Instruction}
    (call : decl.value = .fap name #[])
    (compiled : Fir.Wasm.compileCode context (.let decl continuation) = .ok body) :
    ∃ kind, Fragment [.call (.runtime (.cacheSet name kind))] body := by
  obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
    Fir.Wasm.compileCode_let_inv compiled
  obtain ⟨kind, valueFragment⟩ :=
    cacheSet_fragment_of_compileLetValue call valueCompiled
  refine ⟨kind, ?_⟩
  rw [bodyEq]
  have sequenceEq : valueCode ++ ([.localSet decl.fvarId] ++ restCode) =
      (valueCode ++ [.localSet decl.fvarId]) ++ restCode :=
    (List.append_assoc valueCode [.localSet decl.fvarId] restCode).symm
  exact sequenceEq ▸
    valueFragment.appendRight (suffix := [.localSet decl.fvarId] ++ restCode)

/-- Tail-call lowering retains a cache-set operation found in any successfully
lowered source function. -/
theorem lowerWithTailCalls_cacheSet_of_fragment
    {program : Fir.LeanIR.ImpureProgram} {raw out : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {name : Name} {kind : AbiKind}
    (before : Fir.Wasm.lower program = .ok raw)
    (lowered : Fir.Compiler.Contract.lowerWithTailCalls program = .ok out)
    (member : fn ∈ raw.functions)
    (inside : Fragment [.call (.runtime (.cacheSet name kind))] fn.body) :
    RuntimeOp.cacheSet name kind ∈ out.runtimeOperations := by
  exact Fir.Compiler.Coverage.lowerWithTailCalls_indexed before lowered member inside
    (.cacheSet name kind) (by simp)

end Fir.Compiler.Coverage
