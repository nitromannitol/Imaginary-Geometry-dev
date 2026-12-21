import IGBlueprint.Lib.N5_3SampledPair
open Lean Elab Command

#print axioms IGBlueprint.Lib.N5_3.sampled_pair_explicit

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[`IGBlueprint.Lib.N5_3.sampled_pair_explicit]
  while stack.size > 0 do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    let axs ← collectAxioms n
    unless axs.contains `sorryAx do continue
    let mut consts := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then consts := consts ++ v.getUsedConstants
    if let .inductInfo d := ci then consts := consts ++ d.ctors.toArray
    if consts.contains `sorryAx then
      let mod := match env.getModuleIdxFor? n with
        | some i => toString env.header.moduleNames[i.toNat]!
        | none => "-"
      IO.println s!"S IGBlueprint.Lib.N5_3.sampled_pair_explicit {n} {mod}"
    for c in consts do
      unless visited.contains c do stack := stack.push c
