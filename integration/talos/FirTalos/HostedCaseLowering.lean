module

public import Batteries.Tactic.OpenPrivate
public import Fir.Compiler.Contract
public import FirTalos.HostedReadContract
public import FirTalos.HostedCases
import all Fir.Wasm.Emit.TailCall

/-!
# Lowered direct-return constructor cases

Recover the exact compiler case chain from a successful compilation, then use
its branch shape to show tail-call rewriting leaves the exported function
alone.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open Fir.Compiler.Primitives
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)

variable {mod : Spec.Module} {entry : Name} {entries : Array Name}
  {input : SourceInput} {decl : Spec.Decl} {art : CompiledArtifact hostedBackend mod.program entries entry}
  {accepted : Accepted mod entry} {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
  {cs : LCNF.Cases .impure} {info : LCNF.CtorInfo} {x y : FVarId}
  {code : List Fir.Wasm.Instruction}

private theorem return_compiled
    (ok : compileCode ctx (.return x) = .ok code) :
    code = [.localGet x, .ret] := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases found : findLocalKind? ctx.localKinds x with
  | none =>
      simp [liftCompileResult, getLocal, Bind.bind, ExceptT.bind,
        ExceptT.bindCont, ExceptT.mk, found] at core
      cases core
  | some kind =>
      have read : getLocal ctx x = .ok (.localGet x, kind) := by
        simp only [getLocal, found]
      exact (Except.ok.inj (ok.symm.trans (compileCode_return read)))

/-- A successful two-arm case with direct returns emits one scalar UInt8
comparison followed by the two unchanged return bodies. -/
theorem caseDefault_compiled
    (alts : cs.alts.toList = [.ctorAlt info (.return x), .default (.return y)])
    (mode : caseDiscriminatorMode ctx cs.discr = .scalarUInt8)
    (fit : constructorTagFitsUInt8 info = true)
    (compiled : compileCode ctx (.cases cs) = .ok code) :
    code = [.localGet cs.discr, .i32Const .uint8 (UInt32.ofNat info.cidx), .i32Eq,
      .ifElse [.localGet x, .ret] [.localGet y, .ret]] := by
  have core := finishCompileResult_eq_ok_iff.mp compiled
  rw [compileCodeCore.eq_def] at core
  simp only at core
  rw [alts] at core
  cases fallbackCore :
      compileCaseFallbackWithM (compileCodeCore ctx)
        [.ctorAlt info (.return x), .default (.return y)] with
  | none =>
      rw [fallbackCore] at core
      cases core
  | some fallbackResult =>
      cases fallbackResult with
      | error error =>
          rw [fallbackCore] at core
          cases core
      | ok fallback =>
          have fallbackReturnCore :
              compileCodeCore ctx (.return y) = some (.ok fallback) := by
            simpa [compileCaseFallbackWithM, isDefaultAlt] using fallbackCore
          have fallbackReturn : compileCode ctx (.return y) = .ok fallback :=
            finishCompileResult_eq_ok_iff.mpr fallbackReturnCore
          have fallbackShape : fallback = [.localGet y, .ret] :=
            return_compiled fallbackReturn
          rw [fallbackCore] at core
          change compileCaseChainWithM (compileCodeCore ctx)
            (caseDiscriminatorMode ctx cs.discr) cs.discr
            [.ctorAlt info (.return x), .default (.return y)] fallback =
              some (.ok code) at core
          have chainCore := core
          rw [compileCaseChainWithM.eq_def] at chainCore
          simp only [caseConstructorTagFits, mode, fit, ↓reduceIte] at chainCore
          cases thenCore : compileCodeCore ctx (.return x) with
          | none =>
              rw [thenCore] at chainCore
              simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont,
                ExceptT.mk] at chainCore
              cases chainCore
          | some thenResult =>
              cases thenResult with
              | error error =>
                  rw [thenCore] at chainCore
                  simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont,
                    ExceptT.mk] at chainCore
                  cases chainCore
              | ok thenBody =>
                  have thenReturnCore :
                      compileCodeCore ctx (.return x) = some (.ok thenBody) := thenCore
                  have thenReturn : compileCode ctx (.return x) = .ok thenBody :=
                    finishCompileResult_eq_ok_iff.mpr thenReturnCore
                  have thenShape : thenBody = [.localGet x, .ret] :=
                    return_compiled thenReturn
                  have elseChain :
                      compileCaseChain ctx cs.discr [.default (.return y)] fallback =
                        .ok fallback := by
                    simp [compileCaseChain, compileCaseChainWith,
                      compileCaseChainWithM]
                    rfl
                  have fallbackCompiled :
                      compileCaseFallback ctx
                        [.ctorAlt info (.return x), .default (.return y)] = .ok fallback := by
                    simpa [compileCaseFallback, compileCaseFallbackWithM,
                      isDefaultAlt] using fallbackReturn
                  have chainCompiled :=
                    compileCaseChain_scalarUInt8_constructor mode fit thenReturn elseChain
                  have fallbackCompiledCs :
                      compileCaseFallback ctx cs.alts.toList = .ok fallback := by
                    simpa [alts] using fallbackCompiled
                  have chainCompiledCs :
                      compileCaseChain ctx cs.discr cs.alts.toList fallback =
                        .ok [.localGet cs.discr,
                          .i32Const .uint8 (UInt32.ofNat info.cidx), .i32Eq,
                          .ifElse thenBody fallback] := by
                    simpa [alts] using chainCompiled
                  have expected : compileCode ctx (.cases cs) = .ok
                      [.localGet cs.discr, .i32Const .uint8 (UInt32.ofNat info.cidx),
                        .i32Eq, .ifElse thenBody fallback] :=
                    compileCode_cases fallbackCompiledCs chainCompiledCs
                  have outputEq :
                      [.localGet cs.discr, .i32Const .uint8 (UInt32.ofNat info.cidx),
                        .i32Eq, .ifElse thenBody fallback] = code :=
                    Except.ok.inj (expected.symm.trans compiled)
                  rw [thenShape, fallbackShape] at outputEq
                  exact outputEq.symm

/-- A regular exported entry with this checked scalar case compiles to its
actual pre-tail-call function. The mode premise is indexed by successful
lowerings so callers can discharge it from the source declaration's ABI. -/
theorem caseDefault_lowered
    (alts : cs.alts.toList = [.ctorAlt info (.return x), .default (.return y)])
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code (.cases cs))
    (fit : constructorTagFitsUInt8 info = true)
    (mode : ∀ {loweredFn : Fir.Wasm.Function},
      lowerDecl mod.program (cachedDeclarationNames mod.program) decl = .ok (some loweredFn) →
        caseDiscriminatorMode
          (entryContext mod loweredFn (cachedDeclarationNames mod.program) none)
          cs.discr = .scalarUInt8) :
    lowerDecl mod.program (cachedDeclarationNames mod.program) decl =
      .ok (some art.exportSymbol.symbolicFunction) := by
  obtain ⟨_, d, raw, lookup, lowered, row⟩ :=
    hostedCompiled_origin art accepted.start.1
  rw [found] at lookup
  cases lookup
  have checked := accepted.start.1
  have unique := checkedModule_declarationParams_nodup checked found
  obtain ⟨_, compiled⟩ := regular_lower unique isCode lowered
  have free := CacheArity.regular_not_cached mod entry checked found regular
  have sourceShape := caseDefault_compiled alts (mode lowered) fit compiled
  have noTailCall : containsDirectSelfTailCall raw raw.body = false := by
    rw [sourceShape]
    rfl
  have unchanged : (Fir.Wasm.Emit.TailCall.rewriteFunction raw).1 = raw := by
    simp [Fir.Wasm.Emit.TailCall.rewriteFunction, noTailCall]
  rw [row free, unchanged]
  exact lowered

end FirTalos.HostedSteps
