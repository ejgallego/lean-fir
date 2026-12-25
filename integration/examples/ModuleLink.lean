import Fir.Wasm.Emit.ModuleSource
import Fir.Wasm.Emit.ResidentLinker
import Fir.Wasm.Emit.Source

open Lean Lean.Elab Lean.Compiler.LCNF Fir.Wasm.Emit.ModuleSource

/-!
Unified, parallel, mtime-cached multi-module final-LCNF capture and resident
Wasm32 linker CLI for FIR real-world examples.

Handles BOTH Lean 4.37 `module` files (via `Fir.Wasm.Emit.ModuleSource.compile`)
and ordinary non-`module` Lean files (via `Elab.processHeaderCore` with
`isModule := false`), persisting per-module `Array (Decl .impure)` caches via
`CompactedRegion.save` / `CompactedRegion.read` and internalizing only the
residual leaf `Init`/`Std`/`Lean` stdlib symbols in Stage 2.
-/

private def moduleRelPath (mod : Name) (ext : String) : System.FilePath :=
  let parts := mod.components.map (·.toString)
  let base := parts.foldl (fun p s => p / s) (System.FilePath.mk ".")
  System.FilePath.mk (base.toString ++ ext)

private def findFirstPath? (roots : Array System.FilePath) (rel : System.FilePath) :
    IO (Option System.FilePath) := do
  for r in roots do
    let p := r / rel
    if ← p.pathExists then return some p
  return none

private def findSourceFile? (roots : Array System.FilePath) (mod : Name) :
    IO (Option System.FilePath) :=
  findFirstPath? roots (moduleRelPath mod ".lean")

private def findSetupFile? (irDirs : Array System.FilePath) (mod : Name) :
    IO (Option System.FilePath) :=
  findFirstPath? irDirs (moduleRelPath mod ".setup.json")

private def cacheFileFor (cacheDir : System.FilePath) (mod : Name) : System.FilePath :=
  cacheDir / (mod.toString ++ ".firlcnf")

private def addUniqueName (xs : Array Name) (x : Name) : Array Name :=
  if xs.contains x then xs else xs.push x

mutual
private partial def collectRefs (acc : Array Name) : Code .impure → Array Name
  | .let decl k =>
      let acc := match decl.value with
        | .fap n _ | .pap n _ => addUniqueName acc n
        | .const _ _ _ h => nomatch h
        | _ => acc
      collectRefs acc k
  | .jp decl k => collectRefs (collectRefs acc decl.value) k
  | .cases c => c.alts.foldl collectAltRefs acc
  | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) ..
  | .setTag (k := k) .. | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. =>
      collectRefs acc k
  | .jmp .. | .return .. | .unreach .. => acc
  | .fun _ _ h => nomatch h

private partial def collectAltRefs (acc : Array Name) : Alt .impure → Array Name
  | .ctorAlt _ c | .default c => collectRefs acc c
  | .alt _ _ _ h => nomatch h
end

private def recordPass (groups : IO.Ref (Array (Array (Decl .impure)))) : Pass where
  phase := .impure
  name := `firObserveNonModuleFinalLCNF
  run decls := do
    groups.modify (·.push decls)
    return decls

private def installRecorder (env : Environment)
    (groups : IO.Ref (Array (Array (Decl .impure)))) : Environment :=
  let (installers, manager) := passManagerExt.getState env
  passManagerExt.setState env (installers,
    { manager with impurePasses := manager.impurePasses.push (recordPass groups) })

private def restoreCompilerAttrs (orig : Environment) (roots : Array Name)
    (e : Environment) : CoreM Environment := do
  let mut e' := e
  for root in roots do
    if (orig.getModuleIdxFor? root).isSome && (e'.getModuleIdxFor? root).isNone then
      if let some exportName := Lean.getExportNameFor? orig root then
        e' ← ofExcept <| Lean.exportAttr.setParam e' root exportName
      if let some args := Lean.Compiler.getSpecializationArgs? orig root then
        e' ← ofExcept <| Lean.Compiler.specializeAttr.setParam e' root args
      if Lean.Compiler.nospecializeAttr.hasTag orig root then
        e' := Lean.Compiler.nospecializeAttr.ext.addEntry e' root
  return e'

/-- Capture computable declarations of an already-built non-`module` Lean file
directly from its `.olean` without re-checking theorem proofs. Groups mutually
recursive definitions by `defnInfo.all` so each SCC compiles identically to
upstream Lean. -/
private def captureOleanModuleDecls (mod : Name) (opts : Options) :
    IO (Array (Decl .impure)) := do
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := mod, importAll := true }] opts (loadExts := true)
  let groups ← IO.mkRef #[]
  let act : CoreM Unit := do
    let e ← getEnv
    let some idx := e.getModuleIdx? mod |
      throwError "non-module `{mod}` is not loaded in environment"
    let mdata := e.header.moduleData[idx.toNat]!
    let mut sccs : Array (Array Name) := #[]
    let mut seen : NameSet := {}
    let mut allRoots : Array Name := #[]
    for n in mdata.constNames do
      if seen.contains n || isExtern e n then continue
      match e.find? n with
      | some (.defnInfo d) =>
          if !(← Meta.MetaM.run' (Meta.isProp d.type)) then
            let grp := d.all.toArray.filter (!isExtern e ·)
            if !grp.isEmpty then
              for g in grp do
                seen := seen.insert g
                allRoots := allRoots.push g
              sccs := sccs.push grp
      | some (.opaqueInfo d) =>
          if !(← Meta.MetaM.run' (Meta.isProp d.type)) then
            seen := seen.insert n
            allRoots := allRoots.push n
            sccs := sccs.push #[n]
      | _ => pure ()
    if sccs.isEmpty then return
    for grp in sccs do
      try
        withoutModifyingEnv do
          let e' ← Fir.Wasm.Emit.CompilerPrivate.forgetGeneratedCompilerModuleMappings e #[idx] grp
          let e' ← restoreCompilerAttrs e grp e'
          setEnv (installRecorder e' groups)
          Lean.Compiler.LCNF.main grp opts
      catch _ => pure ()
  let opts := opts.set `maxHeartbeats (0 : Nat)
  let _ ← act.toIO' { fileName := "<olean-capture>", fileMap := default, options := opts, maxHeartbeats := 0 } { env }
  return (← groups.get).flatten

/-- Capture either a Lean `module` file (via `Fir.Wasm.Emit.ModuleSource.compile`)
or a non-`module` Lean file (directly from its built `.olean` without re-checking
theorem proofs). -/
private def captureFileDecls (mod : Name) (src : System.FilePath)
    (setupFile? : Option System.FilePath) : IO (Array (Decl .impure)) := do
  let input ← IO.FS.readFile src
  let inputCtx := Parser.mkInputContext input src.toString
  let (header, _, _) ← Parser.parseHeader inputCtx
  let setup ← match setupFile? with
    | some sf => ModuleSetup.load sf
    | none => pure { name := mod, isModule := false }
  if Elab.HeaderSyntax.isModule header && setup.isModule then
    unsafe enableInitializersExecution
    match ← compile src setup with
    | .ok c => return c.groups.flatten
    | .error msgs =>
        for m in msgs.toList do IO.eprintln (← m.toString)
        throw <| IO.userError s!"module compile failed for {mod}"
  else
    captureOleanModuleDecls mod setup.options.toOptions

private def captureOneModule (mod : Name) (src : System.FilePath)
    (setupArg : String) (outCache : System.FilePath) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let setupFile? := if setupArg == "-" then none else some (System.FilePath.mk setupArg)
  let decls ← captureFileDecls mod src setupFile?
  if let some parent := outCache.parent then
    IO.FS.createDirAll parent
  let tmpFile := System.FilePath.mk (outCache.toString ++ ".tmp")
  let _ ← unsafe CompactedRegion.save tmpFile (Name.str mod "_firlcnf") decls #[] none
  IO.FS.rename tmpFile outCache
  let t1 ← IO.monoMsNow
  IO.eprintln s!"  [worker] captured {mod} ({decls.size} decls) in {t1 - t0}ms"
  return 0

private def isCacheFresh (cacheFile src : System.FilePath)
    (setupFile? : Option System.FilePath) : IO Bool := do
  unless ← cacheFile.pathExists do return false
  let cm := (← cacheFile.metadata).modified
  let sm := (← src.metadata).modified
  if cm < sm then return false
  if let some sf := setupFile? then
    if ← sf.pathExists then
      let sfm := (← sf.metadata).modified
      if cm < sfm then return false
  return true

/-- Discover all local project modules reachable from `entryMod` by reading BOTH
each file's Lean import header and its Lake `.setup.json` `importArts` (if any). -/
private def discoverProjectModules (entryMod : Name)
    (irDirs srcRoots : Array System.FilePath) :
    IO (Array (Name × System.FilePath × Option System.FilePath)) := do
  let mut pending : Array Name := #[entryMod]
  let mut seen : NameSet := {}
  let mut result : Array (Name × System.FilePath × Option System.FilePath) := #[]
  while !pending.isEmpty do
    let mod := pending[0]!
    pending := pending.extract 1 pending.size
    if seen.contains mod then continue
    seen := seen.insert mod
    let some src ← findSourceFile? srcRoots mod | continue
    let setupFile? ← findSetupFile? irDirs mod
    result := result.push (mod, src, setupFile?)
    -- Parse source header imports (< 1ms) so non-module files are also walked!
    let input ← IO.FS.readFile src
    let inputCtx := Parser.mkInputContext input src.toString
    let (header, _, _) ← Parser.parseHeader inputCtx
    let mut deps : Array Name := (Elab.HeaderSyntax.imports header).map (·.module)
    if let some sf := setupFile? then
      let setup ← ModuleSetup.load sf
      for (impMod, _) in setup.importArts.toList do
        deps := addUniqueName deps impMod
    for impMod in deps do
      if !seen.contains impMod && !pending.contains impMod then
        if (← findSourceFile? srcRoots impMod).isSome then
          pending := pending.push impMod
  return result

private def runParallelCaptures (selfExe cacheDir : System.FilePath)
    (jobs : Array (Name × System.FilePath × Option System.FilePath))
    (maxJobs : Nat := 12) : IO Unit := do
  let mut todo : Array (Name × System.FilePath × String × System.FilePath) := #[]
  for (mod, src, setupFile?) in jobs do
    let cf := cacheFileFor cacheDir mod
    unless ← isCacheFresh cf src setupFile? do
      let setupArg := match setupFile? with | some sf => sf.toString | none => "-"
      todo := todo.push (mod, src, setupArg, cf)
  if todo.isEmpty then
    IO.eprintln s!"All {jobs.size} module captures fresh in {cacheDir}"
    return
  IO.eprintln s!"Capturing {todo.size}/{jobs.size} modules with {min maxJobs todo.size} parallel workers..."
  IO.FS.createDirAll cacheDir
  let mut idx := 0
  let mut running : Array (Name × IO.Process.Child { stdin := .null, stdout := .inherit, stderr := .inherit }) := #[]
  while idx < todo.size || !running.isEmpty do
    while idx < todo.size && running.size < maxJobs do
      let (mod, src, setupArg, cf) := todo[idx]!
      idx := idx + 1
      let child ← IO.Process.spawn {
        cmd := selfExe.toString
        args := #["--capture-mod", mod.toString, src.toString, setupArg, cf.toString]
        stdin := .null, stdout := .inherit, stderr := .inherit
      }
      running := running.push (mod, child)
    if !running.isEmpty then
      let mut stillRunning : Array (Name × IO.Process.Child { stdin := .null, stdout := .inherit, stderr := .inherit }) := #[]
      let mut finishedAny := false
      for (mod, child) in running do
        match ← child.tryWait with
        | some code =>
            finishedAny := true
            if code != 0 then
              throw <| IO.userError s!"worker for {mod} exited with code {code}"
        | none =>
            stillRunning := stillRunning.push (mod, child)
      running := stillRunning
      if !finishedAny then
        IO.sleep 100

private def runtimeOpJson (idx : Nat) (op : Fir.Wasm.RuntimeOp) : Json :=
  let impName := s!"{op.stem}_{idx}"
  match op with
  | .usizeProj slot => Json.mkObj [("name", toJson impName), ("kind", toJson "uproj"), ("slot", toJson slot)]
  | .usizeSet slot => Json.mkObj [("name", toJson impName), ("kind", toJson "uset"), ("slot", toJson slot)]
  | _ => Json.mkObj [("name", toJson impName), ("kind", toJson op.stem)]

private def parseLeanName (s : String) : Name :=
  (s.splitOn ".").foldl (init := .anonymous) fun acc part =>
    match part.toNat? with
    | some n => Name.num acc n
    | none => Name.str acc part

private def extractSpecChain? (n : Name) : Option (Array Name) :=
  let s := n.toString
  let parts := s.splitOn "._at_."
  if parts.length < 2 then none
  else
    let names := parts.reverse.toArray.map fun part =>
      match part.splitOn ".spec_" with
      | base :: _ => parseLeanName base
      | _ => parseLeanName part
    some names

private partial def findEnvRoot? (env : Environment) (retained : Array String) : Name → Option Name
  | .anonymous => none
  | n =>
      if retained.contains n.toString || isExtern env n then none
      else
        match env.find? n with
        | some (.defnInfo _) | some (.opaqueInfo _) => some n
        | _ => findEnvRoot? env retained n.getPrefix

private def resolveStage2Roots? (env : Environment) (retained : Array String) (n : Name) :
    Option (Array Name) :=
  if retained.contains n.toString || isExtern env n then none
  else
    match extractSpecChain? n with
    | some chain =>
        let roots := chain.foldl (init := #[]) fun acc cand =>
          match findEnvRoot? env retained cand with
          | some r => if acc.contains r then acc else acc.push r
          | none => acc
        if roots.isEmpty then none else some roots
    | none => (findEnvRoot? env retained n).map (#[·])

private def isStdlibInternalizable (env : Environment) (retained : Array String) (n : Name) : Bool :=
  (resolveStage2Roots? env retained n).isSome

private def compileRoots (env : Environment) (opts : Options) (roots : Array Name) :
    IO (Array (Decl .impure)) := do
  let groups ← IO.mkRef #[]
  let act : CoreM Unit := do
    let e ← getEnv
    let modIndices := roots.foldl (init := #[]) fun acc r =>
      match e.getModuleIdxFor? r with
      | some idx => if acc.contains idx then acc else acc.push idx
      | none => acc
    let e' ← Fir.Wasm.Emit.CompilerPrivate.forgetGeneratedCompilerModuleMappings e modIndices roots
    let e' ← restoreCompilerAttrs e roots e'
    setEnv (installRecorder e' groups)
    Lean.Compiler.LCNF.main roots opts
  let _ ← act.toIO' { fileName := "<stage2>", fileMap := default, options := opts } { env }
  return (← groups.get).flatten

private def splitPaths (s : String) : Array System.FilePath :=
  (s.splitOn ",").toArray.filter (!·.isEmpty) |>.map System.FilePath.mk

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["--capture-mod", modStr, srcStr, setupArg, outCacheStr] =>
      return ← captureOneModule modStr.toName srcStr setupArg outCacheStr
  | entryModStr :: entryNameStr :: irDirsStr :: outWasmStr :: cacheDirStr :: srcRootStrs =>
      let entryMod := entryModStr.toName
      let entryName := entryNameStr.toName
      let irDirs := splitPaths irDirsStr
      let cacheDir : System.FilePath := cacheDirStr
      let srcRoots : Array System.FilePath := srcRootStrs.toArray.map System.FilePath.mk
      let selfExe ← IO.appPath
      let retained := Fir.Wasm.Emit.ResidentLinker.closedApplicationRetainedExternalNames

      let t0 ← IO.monoMsNow
      let mods ← discoverProjectModules entryMod irDirs srcRoots
      IO.eprintln s!"Discovered {mods.size} project modules from {entryMod}"
      runParallelCaptures selfExe cacheDir mods 12
      let t1 ← IO.monoMsNow

      let mut regions : Array CompactedRegion := #[]
      let mut capturedDecls : Std.HashMap Name (Decl .impure) := {}
      for (mod, _, _) in mods do
        let cf := cacheFileFor cacheDir mod
        let (decls, reg) ← unsafe CompactedRegion.read (α := Array (Decl .impure)) cf #[]
        regions := regions.push reg
        for d in decls do
          capturedDecls := capturedDecls.insert d.name d
      let t2 ← IO.monoMsNow
      IO.eprintln s!"Loaded {capturedDecls.size} decls from {mods.size} cached modules in {t2 - t1}ms (capture phase {t1 - t0}ms)"

      unsafe enableInitializersExecution
      let env ← importModules
        #[{ module := entryMod, importAll := true }, { module := `Fir.Wasm.Emit.Source }]
        {} (loadExts := true)
      let opts : Options := {}

      let collectClosure (declMap : Std.HashMap Name (Decl .impure)) :
          IO (Array (Decl .impure) × Array Name × Array (Decl .impure)) := do
        let mut work : List Name := [entryName]
        let mut visited : NameSet := {}
        let mut locals : Array (Decl .impure) := #[]
        let mut externNames : Array Name := #[]
        let mut externDecls : Array (Decl .impure) := #[]
        while !work.isEmpty do
          let n := work.head!
          work := work.tail!
          if visited.contains n then continue
          visited := visited.insert n
          match declMap[n]? with
          | some d =>
              locals := locals.push d
              match d.value with
              | .code c =>
                  for ref in collectRefs #[] c do
                    if !visited.contains ref then work := ref :: work
              | .extern _ => pure ()
          | none =>
              let sig? ← (getImpureSignature? n).toIO'
                { fileName := "<link>", fileMap := default, options := opts } { env }
              match sig? with
              | some sig =>
                  let data := (getExternAttrData? env n).getD { entries := [.opaque] }
                  externNames := externNames.push n
                  externDecls := externDecls.push {
                    name := sig.name, levelParams := sig.levelParams, params := sig.params,
                    type := sig.type, safe := sig.safe, value := .extern data, inlineAttr? := none }
              | none =>
                  throw <| IO.userError s!"unresolved symbol `{n}` has no captured body and no impure signature in env"
        return (locals, externNames, externDecls)

      let (locals0, externNames0, _) ← collectClosure capturedDecls
      let toInternalize := externNames0.filter (isStdlibInternalizable env retained)
      IO.eprintln s!"Stage 1 closure: {locals0.size} locals, {externNames0.size} externals; {toInternalize.size} stdlib externals to internalize"

      -- Stage 2: internalize residual non-extern stdlib defs to fixed-point
      let mut allDecls := capturedDecls
      let mut attempted : NameSet := {}
      let mut progress := true
      while progress do
        progress := false
        let (_, curExts, _) ← collectClosure allDecls
        let todo := curExts.filter fun n =>
          !attempted.contains n && isStdlibInternalizable env retained n
        if todo.isEmpty then break
        for sym in todo do
          if allDecls.contains sym || attempted.contains sym then continue
          attempted := attempted.insert sym
          let some roots := resolveStage2Roots? env retained sym | continue
          let mut candidates : Array (Array Name) := #[#[roots[0]!]]
          if roots.size > 1 then candidates := candidates.push roots
          for rs in candidates do
            if allDecls.contains sym then break
            try
              let decls ← compileRoots env opts rs
              for d in decls do
                match d.value with
                | .code _ =>
                    let replaceCaller := d.name == roots[0]! && d.name != entryName
                    if (replaceCaller || !allDecls.contains d.name) && !isExtern env d.name && !retained.contains d.name.toString then
                      allDecls := allDecls.insert d.name d
                      progress := true
                | .extern _ => pure ()
            catch e =>
              IO.eprintln s!"  [stage2] note: could not internalize {sym} (roots {rs}): {e}"

      let (locals, externNames, externDecls) ← collectClosure allDecls
      let program : Fir.LeanIR.ImpureProgram := { decls := locals ++ externDecls }
      let artifact : Fir.Compiler.Lcnf.Artifact := {
        entry := entryName
        program
        externalNames := externNames
        forms := Fir.Compiler.Lcnf.collectForms program
      }
      let unsupported := program.decls.filter fun d => !Fir.Wasm.supportedDecl program d
      IO.eprintln s!"Stage 2 closure: {locals.size} locals, {externNames.size} externals, {unsupported.size} unsupported"
      unless unsupported.isEmpty do
        throw <| IO.userError s!"unsupported decls: {unsupported.map (·.name)}"

      let baseRes ← (Fir.Wasm.Emit.Source.compileClosedClosureModuleArtifact artifact).toIO'
        { fileName := "<link>", fileMap := default, options := opts } { env }
      let base ← match baseRes with
        | .ok a => pure a
        | .error e => throw <| IO.userError s!"compile error: {repr e}"
      let linked ← match Fir.Wasm.Emit.ResidentLinker.linkArtifact
          { Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy base.module #[entryName] with
            allowedExternalImports := none
            requireZeroImports := false
            requireNoRuntimeOperations := false } base with
        | .ok a => pure a
        | .error e => throw <| IO.userError s!"link error: {repr e}"
      let t3 ← IO.monoMsNow
      let imports := linked.module.imports.filterMap (·.declaration?)
      let rtOps := linked.module.runtimeOperations
      let rtOpsJson := Json.arr (rtOps.mapIdx runtimeOpJson)
      let manifestJson := Json.mkObj [
        ("entryModule", toJson entryMod.toString),
        ("entry", toJson entryName.toString),
        ("capturedModules", toJson mods.size),
        ("localDecls", toJson locals.size),
        ("wasmBytes", toJson linked.bytes.size),
        ("wasmFunctions", toJson linked.module.functions.size),
        ("zeroImport", toJson (imports.isEmpty && rtOps.isEmpty)),
        ("imports", toJson (imports.map Name.toString)),
        ("runtimeOps", rtOpsJson),
        ("elapsedMs", toJson (t3 - t0))
      ]
      IO.FS.createDirAll (System.FilePath.mk outWasmStr |>.parent |>.getD ".")
      IO.FS.writeFile (outWasmStr ++ ".rt-ops.json") (rtOpsJson.pretty ++ "\n")
      IO.FS.writeFile (outWasmStr ++ ".manifest.json") (manifestJson.pretty ++ "\n")
      match ← linked.write outWasmStr with
      | .ok () =>
          IO.println s!"SUCCESS MODULE-LINK: bytes={linked.bytes.size}, functions={linked.module.functions.size}, imports={imports.size}, runtimeOps={rtOps.size}, regions={regions.size} ({t3 - t0}ms)"
          return 0
      | .error e => throw <| IO.userError s!"write error: {repr e}"
  | _ =>
      throw <| IO.userError "usage: moduleLink <entryMod> <entryName> <irDirsCommaSep> <outWasm> <cacheDir> <srcRoot1> [srcRoot2 ...]"
