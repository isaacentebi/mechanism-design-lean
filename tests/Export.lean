import LeanExport.Basic

open Lean

/-- Export every theorem and its dependencies, including private lemmas and proofs produced by tactics. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Vohra}] {}
  let mut theorems : Std.HashSet Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Vohra).isPrefixOf mod then
      for name in data.constNames do
        if let some (.thmInfo _) := env.find? name then
          theorems := theorems.insert name
  IO.eprintln s!"Checking {theorems.size} distinct theorem declarations and their dependencies."
  LeanExport.dumpEnv env (some theorems.toList)
