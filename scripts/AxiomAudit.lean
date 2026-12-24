/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import Lean

/-!
# Axiom audit of every project declaration

Usage: `lake env lean --run scripts/AxiomAudit.lean` (see `scripts/verify.sh`).

For every module `BLBC` or `BLBC.*` in the import closure of the root, take every declaration
recorded in the module (generated ones included) and walk the terms of everything it depends on,
Mathlib included. The audit fails if an axiom other than `propext`, `Classical.choice` or
`Quot.sound` is reached, or if a name is reached that the kernel environment does not contain.

`#print axioms` uses axiom lists precomputed when each imported module was compiled. This audit
does not: it reads the declarations themselves from the kernel environment.

Output: one line `module <name> <number of declarations>` per project module, which
`scripts/verify.sh` compares with the source tree, then the totals.
-/

open Lean

namespace BLBC.AxiomAudit

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- All axioms reachable from `roots`, the names reached that the kernel environment does not
contain, and the number of declarations visited. -/
def reachableAxioms (env : Environment) (roots : Array Name) :
    NameSet × Array Name × Nat := Id.run do
  let kenv := env.checked.get
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut missing : Array Name := #[]
  let mut todo : Array Name := roots
  while h : 0 < todo.size do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match kenv.find? n with
    | none => missing := missing.push n
    | some ci =>
      if ci matches .axiomInfo _ then axioms := axioms.insert n
      for d in ci.getUsedConstantsAsSet do
        unless seen.contains d do todo := todo.push d
  return (axioms, missing, seen.size)

end BLBC.AxiomAudit

open BLBC.AxiomAudit in
public def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- Include the proof bodies and private declarations of all imports in the traversal.
  let env ← importModules #[{ module := `BLBC }] {} (level := .private)
  let mut roots : Array Name := #[]
  let mut modules := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`BLBC).isPrefixOf mod then
      let names := env.header.moduleData[i]!.constNames
      IO.println s!"module {mod} {names.size}"
      roots := roots ++ names
      modules := modules + 1
  let (axioms, missing, visited) := reachableAxioms env roots
  unless missing.isEmpty do
    throw <| IO.userError s!"FAIL: declarations not found in the kernel environment: {missing}"
  let bad := axioms.toList.filter (!allowed.contains ·)
  unless bad.isEmpty do
    throw <| IO.userError s!"FAIL: unexpected axioms {bad}"
  for a in allowed do
    unless axioms.contains a do IO.println s!"note: {a} is not used"
  IO.println s!"PASS {modules} modules, {roots.size} project declarations, {visited} declarations \
    visited; axioms used: {axioms.toList}"
