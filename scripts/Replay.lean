import Lean.CoreM
import Lean.Replay

/-!
# Kernel replay of single modules

Usage: `lake env lean --run scripts/Replay.lean BLBC.Basic` (one module per process; see
`scripts/verify.sh`).

For the given module, load the environment of its imports and feed its declarations to kernel
replay. The input count includes unsafe or partial compiler helpers, which Lean skips. This is
`replayFromImports` from the toolchain's `leanchecker` (`src/lean/LeanChecker.lean`), restricted
to exactly one module: `leanchecker M` also checks every module whose name starts with `M`,
concurrently in one process, which crashes here.
-/

open Lean

/-- Replay the declarations of one module into the environment of its imports, using the
kernel (the procedure of the toolchain's `leanchecker`, restricted to exactly one module). -/
unsafe def replayModule (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  IO.println s!"{module}: {newConstants.size} replay inputs"
  env.freeRegions

unsafe def main (args : List String) : IO UInt32 := do
  let [m] := args | throw <| IO.userError "usage: lean --run scripts/Replay.lean <module>"
  initSearchPath (← findSysroot)
  replayModule m.toName
  return 0
