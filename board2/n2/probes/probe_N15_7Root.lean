import IGBlueprint.Lib.N15_7Root
import IGBlueprint.S15Arms
import Lean

open Lean

#print axioms IGBlueprint.Lib.N15_7.n15_7_root
#print axioms IGBlueprint.n15_7

#eval show MetaM Unit from do
  let env ← getEnv
  let rec collect (visited : NameSet) (carriers : NameSet) (queue : List Name) : NameSet :=
    match queue with
    | [] => carriers
    | n :: rest =>
      if visited.contains n then collect visited carriers rest
      else
        let visited := visited.insert n
        match env.find? n with
        | none => collect visited carriers rest
        | some info =>
          let cs := info.getUsedConstantsAsSet
          let hasSorry := cs.contains ``sorryAx
          let carriers := if hasSorry && n != ``sorryAx then carriers.insert n else carriers
          let next := cs.toList.filter fun m => !visited.contains m
          collect visited carriers (next ++ rest)
  for root in [``IGBlueprint.Lib.N15_7.n15_7_root, ``IGBlueprint.n15_7] do
    let cs := collect {} {} [root]
    IO.println s!"SORRY_CARRIERS {root}: {cs.toList}"
