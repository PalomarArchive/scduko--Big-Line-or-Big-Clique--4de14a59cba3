/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Ullrich

Modifications copyright (c) 2026 Scott Duke Kominers. All rights reserved.
-/
-- See third_party/LeanChecker/LICENSE for the upstream license.
-- Adapted from Lean v4.36.0, src/LeanChecker.lean. This version replays one module
-- per process against the same imports as the compiler. It counts all local entries.
module

import Lean.CoreM
import Lean.Replay

/-!
# Kernel replay of single modules

Usage: `lake env lean --run scripts/Replay.lean BLBC.Basic` (one module per process; see
`scripts/verify.sh`).

For the given module, load the environment of its imports and feed its declarations to kernel
replay. The input count includes unsafe or partial compiler helpers, which Lean skips. We adapt
`replayFromImports` from the toolchain's `leanchecker` (`src/lean/LeanChecker.lean`).
We load dependencies with normal module visibility and replay every part of the target,
including its private declarations. We run one process per module. On this toolchain,
`leanchecker M` can crash when it checks several modules with prefix `M` concurrently.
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
  -- Dependencies expose exactly the interface available when this module was compiled.
  let (_, s) ← importModulesCore mod.imports (globalLevel := .exported) |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (level := .exported)
  -- The last part includes all declarations of the target, even private proof bodies.
  let mut newConstants := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  IO.println s!"{module}: {newConstants.size} replay inputs"
  env.freeRegions

public unsafe def main (args : List String) : IO UInt32 := do
  let [m] := args | throw <| IO.userError "usage: lean --run scripts/Replay.lean <module>"
  initSearchPath (← findSysroot)
  replayModule m.toName
  return 0
