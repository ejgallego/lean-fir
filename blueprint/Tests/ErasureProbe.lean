import FirBlueprint.Targets.PapTargetPair
import FirBlueprint.Targets.UnifiedFragmentAcceptance

/-! Independent differential for the observable-void-operand,
erased-projection-checked-dec and live-matcher-requirement cards.
These are hand-built LCNF programs. Report actual observations even
when the interpreters disagree. An admission change is also useful. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Contracts.UnifiedFragment

namespace ErasureProbe

private def obj := LCNF.ImpureType.tobject

private def single : LCNF.CtorInfo :=
  { name := `Box1.mk, cidx := 0, size := 1, usize := 0, ssize := 0 }

private def shared (id : FVarId) : LCNF.Code .impure :=
  .let (letDecl r u8Type (.isShared id)) (.return r)

private def box := letDecl p obj (.box u64Type u)

private def pap (drop erased : Bool) : Fir.LeanIR.ImpureProgram :=
  let project := decl `project #[param x LCNF.ImpureType.void, param y obj] obj (.code (.return y))
  let fixed := if erased then LCNF.Arg.erased else .fvar p
  let rest := if drop then LCNF.Code.dec c 1 false false none (shared p) else
    .inc c 1 false false <| .let (letDecl z obj (.fvar c #[.fvar p])) (shared p)
  let body := LCNF.Code.let box <| .let (letDecl c objType (.pap `project #[fixed])) rest
  ⟨#[project, decl `main #[param u u64Type] u8Type (.code body)]⟩

/-- Keep a separate reference for the observer. Destroy the closure
before testing the remaining owner. The erased control transfers no box. -/
private def balanced (erased : Bool) : Fir.LeanIR.ImpureProgram :=
  let project := decl `project #[param x LCNF.ImpureType.void, param y obj] obj (.code (.return y))
  let fixed := if erased then LCNF.Arg.erased else .fvar p
  let release := LCNF.Code.let (letDecl r u8Type (.isShared p)) (.dec p 1 false false none (.return r))
  let tail := LCNF.Code.let (letDecl c objType (.pap `project #[fixed])) <|
    .dec c 1 false false none release
  let body := LCNF.Code.let box (if erased then tail else .inc p 1 false false tail)
  ⟨#[project, decl `main #[param u u64Type] u8Type (.code body)]⟩

private def direct (erased : Bool) : Fir.LeanIR.ImpureProgram :=
  let store := decl `store #[param x LCNF.ImpureType.void] objType <| .code <|
    .let (letDecl y objType (.ctor single #[.fvar x])) (.return y)
  let given := if erased then LCNF.Arg.erased else .fvar p
  let body := LCNF.Code.let box <| .let (letDecl c objType (.fap `store #[given])) <|
    .let (letDecl z obj (.oproj 0 c)) (shared z)
  ⟨#[store, decl `main #[param u u64Type] u8Type (.code body)]⟩

private def sentinel (erased : Bool) : Fir.LeanIR.ImpureProgram :=
  let given := if erased then LCNF.Arg.erased else .fvar p
  let body := LCNF.Code.let box <| .let (letDecl c objType (.ctor single #[given])) <|
    .let (letDecl z obj (.oproj 0 c)) <| .dec z 1 true false none <|
    .let (letDecl r u8Type (.lit (.uint8 42))) (.return r)
  ⟨#[decl `main #[param u u64Type] u8Type (.code body)]⟩

private def supplied (erased : Bool) : Fir.LeanIR.ImpureProgram :=
  let project := decl `project #[param x obj, param y LCNF.ImpureType.void] obj (.code (.return x))
  let given := if erased then LCNF.Arg.erased else .fvar p
  let body := LCNF.Code.let box <| .let (letDecl c objType (.pap `project #[.fvar p])) <|
    .let (letDecl z obj (.fvar c #[given])) (shared z)
  ⟨#[project, decl `main #[param u u64Type] u8Type (.code body)]⟩

run_cmd do
  for erased in [true, false] do
    for (name, prog) in [("retain", pap false erased), ("drop", pap true erased),
        ("balanced", balanced erased),
        ("direct", direct erased), ("sentinel", sentinel erased), ("supplied", supplied erased)] do
      let .done obs := runProgram 64 rejectExternals prog `main #[.scalar (.uint64 7)]
        | throwError "source timeout"
      let full := checkUnifiedCompilation prog
      logInfo m!"{name} erased={erased} validate={(validateSupported prog).isOk} \
        supported={supportedProgram prog} unified={checkUnifiedProgram prog `main} \
        check={full.isOk} source={repr obs.outcome}"
      let .ok ordinary := full | continue
      let .ok filtered := lowerSupportedWithClosureTargets prog (targets prog)
        | logInfo "filtered lowering rejected"
          continue
      for (mode, sm) in [("ordinary", ordinary.symbolic), ("filtered", filtered)] do
        let .ok am := FirTalos.adapt sm | throwError "adapter"
        let .ok hosts := resolveHosts sm | throwError "host resolution"
        let m := am.wasmModule
        let some entry := m.findExport "main" | throwError "main export"
        match Wasm.run 256 m entry (initialStore sm m) [.i64 7, .i64 99] hosts.env with
        | .Success [.i32 result, .i64 99] st =>
          logInfo m!"{mode} value={result} clear={st.host.failure?.isNone}"
        | .Trap _ msg => logInfo m!"{mode} trap={msg}"
        | _ => throwError "unexpected termination or stack suffix"

end ErasureProbe
