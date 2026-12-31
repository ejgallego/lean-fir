import Lean

/-!
# Which axioms do these declarations really reach?

`#print axioms` and `Lean.collectAxioms` read axiom lists that Lean stores in each compiled
file. In Lean 4.37.1 a stored list can be too short when an axiom occurs in the type of a
structure field (see `bugs/repro/LeanCollectAxioms/`). This program does not read those lists.
It follows the type and the body of every declaration, starting from the audited modules.

    lake env lean --run scripts/axiom_walk.lean [options] MODULE...

* `MODULE`: audit every declaration of this module.
* `--prefix P`: also audit every loaded module named `P` or `P.*`.
* `--except DECL=AXIOM`: `DECL` may use `AXIOM`. The run fails if it does not use it, so that
  old exceptions cannot stay behind. A declaration that uses `DECL` gets no exception.

Exit code 0: only `propext`, `Classical.choice` and `Quot.sound` are reached.
Exit code 1: another axiom is reached; the output shows a path to it. Exit code 2: wrong use.
-/

open Lean

namespace FirAxiomWalk

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Every constant that the declaration mentions directly. -/
def directUses (info : ConstantInfo) : Array Name :=
  let inType := info.type.getUsedConstants
  match info with
  | .defnInfo v => inType ++ v.value.getUsedConstants
  | .thmInfo v => inType ++ v.value.getUsedConstants
  | .opaqueInfo v => inType ++ v.value.getUsedConstants
  | .inductInfo v => inType ++ v.ctors
  | .ctorInfo v => inType.push v.induct
  | .recInfo v => v.rules.foldl (fun uses rule => uses ++ rule.rhs.getUsedConstants) inType
  | .axiomInfo _ | .quotInfo _ => inType

structure Walk where
  /-- Each visited constant, with the constant that led to it. -/
  parent : Std.HashMap Name (Option Name) := {}
  axioms : Array Name := #[]

/-- Visit everything reachable from `roots`. The set of visited names is shared by all roots,
so cycles between a structure and its constructor are harmless. -/
partial def walk (env : Environment) (roots : Array Name) : Except String Walk := do
  let mut state : Walk := {}
  let mut todo : Array Name := #[]
  for root in roots do
    unless state.parent.contains root do
      state := { state with parent := state.parent.insert root none }
      todo := todo.push root
  while h : todo.size > 0 do
    let name := todo[todo.size - 1]
    todo := todo.pop
    let some info := env.constants.find? name
      | throw s!"declaration not loaded: {name}"
    if info matches .axiomInfo _ then
      state := { state with axioms := state.axioms.push name }
    for used in directUses info do
      unless state.parent.contains used do
        state := { state with parent := state.parent.insert used (some name) }
        todo := todo.push used
  return state

/-- The way from an audited declaration to `name`. -/
partial def path (state : Walk) (name : Name) (rest : List Name := []) : List Name :=
  match state.parent.get? name with
  | some (some before) => path state before (name :: rest)
  | _ => name :: rest

structure Options where
  modules : Array Name := #[]
  prefixes : Array Name := #[]
  exceptions : Array (String × String) := #[]

def parse : List String → Options → Except String Options
  | [], o =>
      if o.modules.isEmpty then throw "no module given" else pure o
  | "--prefix" :: p :: rest, o => parse rest { o with prefixes := o.prefixes.push p.toName }
  | "--except" :: e :: rest, o =>
      match e.splitOn "=" with
      | [decl, used] => parse rest { o with exceptions := o.exceptions.push (decl, used) }
      | _ => throw s!"expected DECL=AXIOM, got: {e}"
  | a :: rest, o =>
      if a.startsWith "--" then throw s!"unknown or incomplete option: {a}"
      else parse rest { o with modules := o.modules.push a.toName }

def audit (env : Environment) (options : Options) : Except String String := do
  let mut roots : Array Name := #[]
  let mut audited := 0
  for h : index in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[index]
    if options.modules.contains module || options.prefixes.any (·.isPrefixOf module) then
      audited := audited + 1
      roots := roots ++ env.header.moduleData[index]!.constNames
  if roots.isEmpty then throw "the selected modules contain no declaration"
  let excepted := options.exceptions.map (·.1)
  for (decl, used) in options.exceptions do
    let some name := roots.find? (·.toString == decl)
      | throw s!"exception for a declaration that is not audited: {decl}"
    let reached := (← walk env #[name]).axioms.filter (!standard.contains ·)
    unless reached.any (·.toString == used) do
      throw s!"old exception: {decl} does not use {used}"
    if let some other := reached.find? fun a =>
        !options.exceptions.contains (decl, a.toString) then
      throw s!"disallowed axiom: {other}, used by {decl}"
  let state ← walk env (roots.filter (!excepted.contains ·.toString))
  let bad := state.axioms.filter (!standard.contains ·)
  unless bad.isEmpty do
    throw <| "\n".intercalate <| bad.toList.map fun a =>
      s!"disallowed axiom: {a}\n  path: " ++
        " -> ".intercalate ((path state a).map toString)
  return s!"PASS: {roots.size} declarations in {audited} modules reach only " ++
    s!"{state.axioms.toList}; {options.exceptions.size} exceptions; " ++
    s!"{state.parent.size} declarations visited"

end FirAxiomWalk

unsafe def main (args : List String) : IO UInt32 := do
  match FirAxiomWalk.parse args {} with
  | .error message => IO.eprintln message; return 2
  | .ok options =>
      initSearchPath (← findSysroot)
      let env ← importModules (options.modules.map fun m => { module := m }) {}
      match FirAxiomWalk.audit env options with
      | .ok message => IO.println message; return 0
      | .error message => IO.eprintln message; return 1
