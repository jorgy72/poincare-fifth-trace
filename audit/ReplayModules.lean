import Lean
import Lean.Replay

/- A memory-conscious second replay. The arguments are the external
dependency module and a topological list of project modules. Keep a single
kernel environment, replaying one module at a time. No temporary .olean
is on a path used by the fresh proof compilation. -/
open Lean

def main (args : List String) : IO Unit := do
  let base :: modules := args | throw (IO.userError "supply a base and project modules")
  unless !modules.isEmpty do throw (IO.userError "empty proof selection")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := Name.mkSimple base}] {}
  let mut seen : Std.HashSet Name := {}
  for modName in base.header.moduleNames do seen := seen.insert modName
  let mut verified := Environment.ofKernelEnv base.toKernelEnv
  let mut safetyCount := 0
  let mut ignored := 0
  let mut theoremCount := 0
  let mut repeats := 0
  for m in modules do
    let modName := Name.mkSimple m
    if seen.contains modName then throw (IO.userError s!"Duplicate module {m}")
    let file ← findOLean modName
    let (md, _) ← readModuleData file
    for imp in md.imports do
      unless imp.runtimeOnly || seen.contains imp.module do
        throw (IO.userError s!"{m} requires an unlisted or later module {imp.module}")
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      let n := ci.name
      if ci.isUnsafe || ci.isPartial then
        ignored := ignored + 1
        continue
      if ci.isAxiom then throw (IO.userError s!"New axiom {n}")
      let deps := ci.getUsedConstantsAsSet
      if deps.contains `sorryAx then throw (IO.userError s!"Placeholder in {n}")
      if deps.contains `Lean.ofReduceBool || deps.contains `Lean.ofReduceNat then
        throw (IO.userError s!"Native oracle in {n}")
      if (verified.toKernelEnv.find? n).isSome then
        repeats := repeats + 1
        continue
      if batch.contains n then throw (IO.userError s!"Repeated declaration in the same module {n}")
      if let .thmInfo _ := ci then theoremCount := theoremCount + 1
      batch := batch.insert n ci
    if !batch.isEmpty then
      let checked ← Environment.replay batch (Environment.ofKernelEnv verified.toKernelEnv)
      verified := Environment.ofKernelEnv checked.toKernelEnv
      for (n,_) in batch do
        unless (verified.toKernelEnv.find? n).isSome do
          throw (IO.userError s!"Missing replay declaration {n}")
    seen := seen.insert modName
    safetyCount := safetyCount + batch.size
    IO.println s!"{m}   {batch.size} safe, {safetyCount} cumulative"
    (← IO.getStdout).flush
  IO.println s!"{modules.length} modules. {safetyCount} distinct new safe declarations, including {theoremCount} theorems."
  IO.println s!"Skipped {ignored} implementation artifacts and {repeats} already present declarations."
  if safetyCount == 0 || theoremCount == 0 then throw (IO.userError "empty replay")
  IO.println "Module replay succeeded."

