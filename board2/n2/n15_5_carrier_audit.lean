import IGBlueprint.Lib.N15_5Assembly
import IGBlueprint.Lib.N15_5Root

open Lean Elab Command

def ownModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    [`IGBlueprint, `InteractingSLE, `QuantumZipper, `LQGMetric, `LQGDimension, `BrownianMotion, `MathFin,
      `SupercriticalConformalCovariance, `SmallGammaGeodesics, `GaussianLQG].any (·.isPrefixOf m)

def sorryCarriers (env : Environment) (root : Name) : Array Name := Id.run do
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
      unless visited.contains c || !ownModule env c do stack := stack.push c
  return out

#print axioms IGBlueprint.Lib.N15_5.ae_freeLeft_adj
#print axioms IGBlueprint.Lib.N15_5.mirror_conjugate_chart_right
#print axioms IGBlueprint.Lib.N15_5.free_left_holderDraw
#print axioms IGBlueprint.Lib.N15_5.free_right_holderDraw
#print axioms IGBlueprint.Lib.N15_5.n15_5_exists_unique
#print axioms IGBlueprint.Lib.N15_5.n15_5_incident_base
#print axioms IGBlueprint.Lib.N15_5.map_exchangeArms_invol
#print axioms IGBlueprint.Lib.N15_5.tildeArmsLaw_fst
#print axioms IGBlueprint.Lib.N15_5.planeArms_exchange_critical
#print axioms IGBlueprint.Lib.N15_5.ae_pos_real_accum
#print axioms IGBlueprint.Lib.N15_5.positive_hit_right_of_lt
#print axioms IGBlueprint.Lib.N15_5.adjPairRect_of_subcritical_reads
#print axioms IGBlueprint.Lib.N15_5.n15_5_of_rev_and_rect
#print axioms IGBlueprint.Lib.N15_5.n15_5_of_n3_2_and_subcritical
#print axioms IGBlueprint.Lib.N15_5.subcritical_two_angle_reads
#print axioms IGBlueprint.Lib.N15_5.n15_5_root

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in #[`IGBlueprint.Lib.N15_5.subcritical_two_angle_reads, `IGBlueprint.Lib.N15_5.n15_5_root] do
    let axs ← collectAxioms root
    let axs := axs.map toString |>.qsort (· < ·)
    IO.println s!"A {root} {",".intercalate axs.toList}"
    for c in sorryCarriers env root do
      let mod := match env.getModuleIdxFor? c with
        | some i => toString env.header.moduleNames[i.toNat]!
        | none => "-"
      IO.println s!"S {root} {c} {mod}"
