import Lean.Replay

/-!
Standalone proof audit. Use the same LEAN_PATH used for compilation.

    lean --run Verify.lean Module.Name Theorem.One Theorem.Two

No tactic extensions from the project are activated here. The traversal
includes the dependencies of proof terms and all mutually inductive blocks.
Any nonstandard axiom, unsafe declaration or partial declaration reachable
from a target stops the audit. The Lean kernel replays the selected constants
in a fresh environment. The final check compares the selected theorem types
and proof terms to the originals.
-/
open Lean

private def dependencies (ci : ConstantInfo) : NameSet :=
  let primary := ci.getUsedConstantsAsSet
  match ci with
  | .inductInfo ind => primary ++ NameSet.ofList ind.all
  | .quotInfo _ => primary.insert `Eq
  | _ => primary

private def closure (env : Kernel.Environment) (targets : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut picked : Std.HashMap Name ConstantInfo := {}
  let mut pending := targets
  let mut axioms : NameSet := {}
  let mut last := 0
  let mut localCount := 0
  repeat
    if pending.isEmpty then break
    let mut next : NameSet := {}
    for n in pending do
      if picked.contains n then continue
      let some ci := env.find? n
        | throw (IO.userError s!"missing dependency {n}")
      if ci.name != n || ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"unexpected declaration {n}")
      if ci matches .axiomInfo _ then
        unless [`propext, `Classical.choice, `Quot.sound].contains n do
          throw (IO.userError s!"unexpected axiom {n}")
        axioms := axioms.insert n
      if (`Smyth).isPrefixOf n then localCount := localCount + 1
      picked := picked.insert n ci
      for d in dependencies ci do
        if !picked.contains d then next := next.insert d
    pending := next.toList.toArray
    if picked.size ≥ last + 100000 then
      IO.println s!"Collected {picked.size} declarations"
      (← IO.getStdout).flush
      last := picked.size
  IO.println s!"Reachable declarations {picked.size}, including {localCount} in Smyth"
  IO.println s!"Reachable axioms {axioms.toList}"
  return picked

def main (args : List String) : IO Unit := do
  let mod :: head :: rest := args
    | throw (IO.userError "usage: lean --run Verify.lean Module.Name Theorem.One [Theorem.Two ...]")
  let targets := ((head :: rest).map String.toName).toArray
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {} (trustLevel := 0)
    (loadExts := false) (level := .private)
  IO.println s!"Imported {mod}, {targets.size} targets"
  (← IO.getStdout).flush
  for n in targets do
    unless env.toKernelEnv.find? n matches some (.thmInfo _) do
      throw (IO.userError s!"expected a theorem {n}")
  let picked ← closure env.toKernelEnv targets
  (← IO.getStdout).flush
  let fresh ← (← mkEmptyEnvironment).replay picked
  for n in targets do
    let some (.thmInfo old) := env.toKernelEnv.find? n
      | throw (IO.userError s!"missing original target {n}")
    let some (.thmInfo checked) := fresh.toKernelEnv.find? n
      | throw (IO.userError s!"missing replayed target {n}")
    unless checked.type == old.type && checked.value == old.value do
      throw (IO.userError s!"replayed theorem differs at {n}")
    IO.println s!"PASS {n}"
  IO.println "All selected proofs replayed in the fresh Lean kernel."
