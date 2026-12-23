import DL78.Root
import Lean
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[`IGBlueprint.E3.decorLaw_of_pieces]
  let mut found : Array Name := #[]
  let mut axs : NameSet := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => logInfo m!"MISSING {n}"
    | some ci =>
      if ci matches .axiomInfo _ then axs := axs.insert n
      let cs := ci.getUsedConstantsAsSet
      if cs.contains ``sorryAx then found := found.push n
      for c in cs do
        if !seen.contains c then stack := stack.push c
  for n in found do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `here
    logInfo m!"SORRY {n} in {m}"
  logInfo m!"AXIOMS {axs.toList}"
