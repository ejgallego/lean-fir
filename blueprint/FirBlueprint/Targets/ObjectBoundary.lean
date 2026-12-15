import FirBlueprint.Targets.PairScheduleReturns
import FirBlueprint.Targets.CallReconstruction

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary

open PairProgram

/-- Vary the receiving parameter and result binder independently. The
argument in the caller and the declared callee result stay general. -/
structure Shape where
  /-- Require a tagged value at the projection’s second parameter. -/
  taggedParam : Bool
  /-- Require a tagged value where the caller binds the returned result. -/
  taggedBinder : Bool

namespace Shape

variable (s : Shape)

def receiver (tagged : Bool) :=
  if tagged then LCNF.ImpureType.tagged else ty

def kind (tagged : Bool) : AbiKind :=
  if tagged then .tagged else .tobject

def target : LCNF.Decl .impure :=
  decl `project #[param x ty, param y (receiver s.taggedParam)] ty (.code (.return y))

def call : LCNF.LetDecl .impure :=
  letDecl r (receiver s.taggedBinder) (.fvar c #[.fvar p])

def code : LCNF.Code .impure :=
  .let capture (.let s.call (.return r))

def caller : LCNF.Decl .impure :=
  decl `main #[param u ty, param p ty] ty (.code s.code)

def source : Fir.LeanIR.ImpureProgram := ⟨#[s.target, s.caller]⟩

def ctx : Fir.Wasm.Context :=
  { program := s.source, localKinds := [(u, .tobject), (p, .tobject), (c, .tobject),
      (r, kind s.taggedBinder)], cachedDeclarations := #[] }

end Shape

/-- The pair environments and
single-cell heap are the ones for immediate inputs without count updates. -/
def pair (a b : UInt64) : Invocation := ⟨false, [], a, b, 1, rfl⟩

namespace Shape

variable (s : Shape) (a b : UInt64)

def start : MachineState := initialState s.source `main (pair a b).args

def atCall : MachineState :=
  { program := s.source, env := (pair a b).callerEnv, runtime := (pair a b).liveHeap 1
    control := .code (.let s.call (.return r)) }

def pending : MachineState := { (pair a b).pending with program := s.source }
def inside : MachineState := { (pair a b).inside with program := s.source }
def finished : MachineState := { (pair a b).finished with program := s.source }

def targetRow : Fir.Wasm.Function :=
  { projectRow false with
    params := #[(x, .tobject), (y, kind s.taggedParam)]
    results := #[kind s.taggedParam] }

def callCode : List Fir.Wasm.Instruction :=
  compileClosureDispatch s.ctx r c (kind s.taggedBinder) [.localGet p] #[.tobject]

def callerRow : Fir.Wasm.Function :=
  { entryRow [] with
    locals := #[(c, .tobject), (r, kind s.taggedBinder)]
    results := #[kind s.taggedBinder]
    body := [.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
      s.callCode ++ [.localSet r, .localGet r, .ret] }

end Shape

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary
