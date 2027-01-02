module

public import FirTalos.Binary.ExternalWordRow
public import Fir.Compiler.PrimitiveTable

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords

open Lean (Name)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Primitives

private theorem checkedScalar {v w : Spec.Value .bits32} {t : ScalarType}
    (checked : Spec.checkedValue v (.scalar t) = .ok w) :
    ∃ s : Spec.ScalarValue .bits32, v = .scalar s ∧ s.type = t := by
  change (do
    Spec.ensure .fir (v.matchesType (.scalar t))
    pure v) = .ok w at checked
  obtain ⟨_, test, _⟩ := FirTalos.Linker.bind_ok checked
  have typedValue := ensure_ok test
  cases v with
  | erased => contradiction
  | object ref => cases ref <;> contradiction
  | scalar s =>
      refine ⟨s, rfl, ?_⟩
      cases s <;> cases t <;> first | rfl | contradiction

private theorem unaryArgs {q : Spec.Request .bits32} {a : ScalarType}
    {env : Spec.Env .bits32}
    (types : q.params.toList.map (fun p => ImpureType.ofExpr? p.type) =
      [some (.scalar a)])
    (bound : Spec.bindParams [] q.params q.args = .ok env) :
    ∃ x : Spec.ScalarValue .bits32, q.args = #[.scalar x] ∧ x.type = a := by
  have paramLen : q.params.toList.length = 1 := by
    have h := congrArg List.length types
    simpa using h
  have paramSize : q.params.size = 1 := by simpa using paramLen
  have argsSize : q.args.size = 1 := by
    calc
      q.args.size = q.params.size := (Spec.RC.bindParams_typed bound).1.symm
      _ = 1 := paramSize
  have argsLen : q.args.toList.length = 1 := by simpa using argsSize
  cases hp : q.params.toList with
  | nil => simp [hp] at paramLen
  | cons p ps =>
    cases hps : ps with
    | nil =>
      have paramType : ImpureType.ofExpr? p.type = some (.scalar a) := by
        simpa [hp, hps] using types
      cases ha : q.args.toList with
      | nil => simp [ha] at argsLen
      | cons v vs =>
        cases hvs : vs with
        | nil =>
          have typed := (Spec.RC.bindParams_typed bound).2 (p, v) (by simp [hp, hps, ha, hvs])
          obtain ⟨t, w, type, check⟩ := typed
          have tEq : t = .scalar a := Option.some.inj (type.symm.trans paramType)
          subst t
          obtain ⟨x, rfl, xType⟩ := checkedScalar check
          refine ⟨x, ?_, xType⟩
          apply Array.toList_inj.mp
          simp [ha, hvs]
        | cons v2 vs2 => simp [ha, hvs] at argsLen
    | cons p2 ps2 => simp [hp, hps] at paramLen

private theorem binaryArgs {q : Spec.Request .bits32} {a b : ScalarType}
    {env : Spec.Env .bits32}
    (types : q.params.toList.map (fun p => ImpureType.ofExpr? p.type) =
      [some (.scalar a), some (.scalar b)])
    (bound : Spec.bindParams [] q.params q.args = .ok env) :
    ∃ x y : Spec.ScalarValue .bits32,
      q.args = #[.scalar x, .scalar y] ∧ x.type = a ∧ y.type = b := by
  have paramLen : q.params.toList.length = 2 := by
    have h := congrArg List.length types
    simpa using h
  have paramSize : q.params.size = 2 := by simpa using paramLen
  have argsSize : q.args.size = 2 := by
    calc
      q.args.size = q.params.size := (Spec.RC.bindParams_typed bound).1.symm
      _ = 2 := paramSize
  have argsLen : q.args.toList.length = 2 := by simpa using argsSize
  cases hp : q.params.toList with
  | nil => simp [hp] at paramLen
  | cons p ps =>
    cases hps : ps with
    | nil => simp [hp, hps] at paramLen
    | cons p2 ps2 =>
      cases hps2 : ps2 with
      | nil =>
        have paramTypes :
            ImpureType.ofExpr? p.type = some (.scalar a) ∧
            ImpureType.ofExpr? p2.type = some (.scalar b) := by
          simpa [hp, hps, hps2] using types
        cases ha : q.args.toList with
        | nil => simp [ha] at argsLen
        | cons v vs =>
          cases hav : vs with
          | nil => simp [ha, hav] at argsLen
          | cons v2 vs2 =>
            cases hav2 : vs2 with
            | nil =>
              have typed1 := (Spec.RC.bindParams_typed bound).2 (p, v) (by simp [hp, hps, hps2, ha, hav, hav2])
              have typed2 := (Spec.RC.bindParams_typed bound).2 (p2, v2) (by simp [hp, hps, hps2, ha, hav, hav2])
              obtain ⟨t1, w1, type1, check1⟩ := typed1
              obtain ⟨t2, w2, type2, check2⟩ := typed2
              have t1Eq : t1 = .scalar a := Option.some.inj (type1.symm.trans paramTypes.1)
              have t2Eq : t2 = .scalar b := Option.some.inj (type2.symm.trans paramTypes.2)
              subst t1 t2
              obtain ⟨x, rfl, xType⟩ := checkedScalar check1
              obtain ⟨y, rfl, yType⟩ := checkedScalar check2
              refine ⟨x, y, ?_, xType, yType⟩
              apply Array.toList_inj.mp
              simp [ha, hav, hav2]
            | cons v3 vs3 => simp [ha, hav, hav2] at argsLen
      | cons p3 ps3 => simp [hp, hps, hps2] at paramLen

theorem WordRow.scalars {q : Spec.Request .bits32} {ts : List ScalarType} {r : ScalarType}
    {env : Spec.Env .bits32}
    (row : WordRow q.name ts r)
    (types : q.params.toList.map (fun p => ImpureType.ofExpr? p.type) =
      ts.map (fun t => some (.scalar t)))
    (resultType : q.result = .scalar r)
    (mode : q.resultMode = .owned)
    (bound : Spec.bindParams [] q.params q.args = .ok env) :
    (∀ v ∈ q.args, ∃ x, v = .scalar x) ∧
      ∃ x : Spec.ScalarValue .bits32, x.type = r ∧
        ∀ heap world, scalarPrimitives.meaning q heap world = .ok (.scalar x) heap world := by
  cases row with
  | unary f table reads gives =>
    obtain ⟨arg, argsEq, argType⟩ := unaryArgs types bound
    obtain ⟨input, inputRead⟩ := reads arg argType
    obtain ⟨out, gave, outType⟩ := gives (f input)
    have scalarInputs : ∀ v ∈ q.args, ∃ x, v = .scalar x := by
      intro v mem
      have eq : v = .scalar arg := by simpa [argsEq] using mem
      exact ⟨arg, eq⟩
    have lent : allLent q.params q.args = true := by
      have paramLen : q.params.toList.length = 1 := by
        have size := (Spec.RC.bindParams_typed bound).1
        have pSize : q.params.size = 1 := by rw [size, argsEq]; rfl
        simpa using pSize
      rw [argsEq]
      cases hp : q.params.toList with
      | nil => simp [hp] at paramLen
      | cons p ps =>
        cases hps : ps with
        | nil => simp [allLent, hp, hps, Spec.Value.loc?]
        | cons p2 ps2 => simp [hp, hps] at paramLen
    refine ⟨scalarInputs, out, outType, ?_⟩
    intro heap world
    have got : contents heap q.args = some [Content.scalar arg] := by
      rw [argsEq]
      rfl
    have run : fn1 f [Content.scalar arg] = some (Leaf.give (f input)) := by
      simp [fn1, fn1?, inputRead]
    have modeOk : (ResultMode.owned == ResultMode.owned) = true := by decide
    have resultOk : (ImpureType.scalar r == ImpureType.scalar r) = true := by cases r <;> decide
    change leafMeaning (fun args => do (← leafTable q.name) args) q heap world = _
    rw [table]
    simp [leafMeaning, lent, mode, got, run, resultType, gave, outType,
      answerable, build, Spec.Value.matchesType, modeOk, resultOk]
  | binary f table left right gives =>
    obtain ⟨arg1, arg2, argsEq, argType1, argType2⟩ := binaryArgs types bound
    obtain ⟨input1, read1⟩ := left arg1 argType1
    obtain ⟨input2, read2⟩ := right arg2 argType2
    obtain ⟨out, gave, outType⟩ := gives (f input1 input2)
    have scalarInputs : ∀ v ∈ q.args, ∃ x, v = .scalar x := by
      intro v mem
      have eq : v = .scalar arg1 ∨ v = .scalar arg2 := by simpa [argsEq] using mem
      rcases eq with eq | eq
      · exact ⟨arg1, eq⟩
      · exact ⟨arg2, eq⟩
    have lent : allLent q.params q.args = true := by
      have paramLen : q.params.toList.length = 2 := by
        have size := (Spec.RC.bindParams_typed bound).1
        have pSize : q.params.size = 2 := by rw [size, argsEq]; rfl
        simpa using pSize
      rw [argsEq]
      cases hp : q.params.toList with
      | nil => simp [hp] at paramLen
      | cons p ps =>
        cases hps : ps with
        | nil => simp [hp, hps] at paramLen
        | cons p2 ps2 =>
          cases hps2 : ps2 with
          | nil => simp [allLent, hp, hps, hps2, Spec.Value.loc?]
          | cons p3 ps3 => simp [hp, hps, hps2] at paramLen
    refine ⟨scalarInputs, out, outType, ?_⟩
    intro heap world
    have got : contents heap q.args =
        some [Content.scalar arg1, Content.scalar arg2] := by
      rw [argsEq]
      rfl
    have run : fn2 f [Content.scalar arg1, Content.scalar arg2] =
        some (Leaf.give (f input1 input2)) := by
      simp [fn2, fn2?, read1, read2]
    have modeOk : (ResultMode.owned == ResultMode.owned) = true := by decide
    have resultOk : (ImpureType.scalar r == ImpureType.scalar r) = true := by cases r <;> decide
    change leafMeaning (fun args => do (← leafTable q.name) args) q heap world = _
    rw [table]
    simp [leafMeaning, lent, mode, got, run, resultType, gave, outType,
      answerable, build, Spec.Value.matchesType, modeOk, resultOk]

end FirTalos.Binary.ExternalWords
