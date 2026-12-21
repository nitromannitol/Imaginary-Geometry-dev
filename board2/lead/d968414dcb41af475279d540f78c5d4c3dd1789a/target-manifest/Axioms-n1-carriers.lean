import IGBlueprint.S14

open Lean Elab Command

-- Cache the original membership test once per imported module.
def auditOwn (m : Name) : Bool :=
    [`IGBlueprint, `InteractingSLE, `QuantumZipper, `LQGMetric, `LQGDimension, `BrownianMotion, `MathFin,
      `SupercriticalConformalCovariance, `SmallGammaGeodesics, `GaussianLQG].any (·.isPrefixOf m)

/-- Pruned to our package and Leo's libraries (Mathlib and core are sorry-free); a sorryAx from elsewhere would leave
the list empty, and an empty list never counts as proved or as proved modulo. -/
def ownModule (env : Environment) (mods : Array Bool) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some i => mods[i.toNat]!

def sorryCarriers (env : Environment) (mods : Array Bool) (root : Name) : Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut out : Array Name := #[]
  while stack.size > 0 do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    let mut consts := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then consts := consts ++ v.getUsedConstants
    if let .inductInfo d := ci then consts := consts ++ d.ctors.toArray
    if consts.contains ``sorryAx then out := out.push n
    for c in consts do
      unless visited.contains c || !ownModule env mods c do stack := stack.push c
  return out

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames.map auditOwn
  for n in [``IGBlueprint.Lib.N14_3.pairLaw_bichord_flowing, ``IGBlueprint.Lib.N14_3.n14_3_of_yu, ``IGBlueprint.n14_3] do
    let carriers := sorryCarriers env mods n
    unless carriers == #[``IGBlueprint.External.Yu.prop_2_1] do
      throwError "Unexpected sorry carriers for {n}: {carriers}"
    for c in carriers do
      let m := match env.getModuleIdxFor? c with
        | some i => toString env.header.moduleNames[i.toNat]!
        | none => "-"
      IO.println s!"S {n} {c} {m}"
