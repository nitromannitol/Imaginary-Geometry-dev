import IGBlueprint.Lib.N79_1DkfFin

/-!
# Node 79.1: the edge clause in small half discs, for both lines

`smallAt_first`, `smallAt_second`: for every `r > 0`, almost surely, at each contact of the line with the base the clause of `follows_edge` (`fore_edge`) holds with a half disc of radius
below `r`. Both are the conclusion of `N79_1FedSnd.edge_smallS`; no hypothesis is left.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Dkf

open IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1FedSnf (SmallAt)
open IGBlueprint.Lib.N79_1FedSnd

/-- **The edge clause in small half discs, first line.** -/
theorem smallAt_first : SmallAt false :=
  have hD := diskFollowStep
  edge_smallS (zeroAt_false zeroStep) (freshAt_false freshStep) (turnAt_false.2 (turnStep_of hD transportStep)) (missAt_false.2 N79_1FedMis.missStep)
    (weightAt_false.2 (N79_1FedWgt.weightHold_of (tailStep_of hD))) (hitAt_false.2 (N79_1FedFil.hitStep_of_pock hD N79_1FedRch.pockStep))
    (stayInAt_false.2 (stayInStep_of_disk hD)) (stayFreshAt_false.2 stayFreshStep) (stayRepeatAt_false.2 (stayRepeatHold_of_disk hD))

/-- **The edge clause in small half discs, second line.** -/
theorem smallAt_second : SmallAt true :=
  have hD := N79_1FedSnf.diskRef_of_gap foreGapStep
  edge_smallS N79_1FedSnf.zeroAt_true N79_1FedSnf.freshAt_true (N79_1Trw.turnAt_ref true hD) (N79_1Trw.missAt_true N79_1FedSnf.freshAt_true)
    (N79_1Trw.weightAt_of (N79_1Trw.tailTrue_ref hD)) (N79_1Trw.hitAt_of (N79_1Trw.tailTrue_ref hD) N79_1Trw.cornerStep)
    (N79_1Sty.stayInAt_of true (N79_1FedSnf.innerAt_ref hD)) (N79_1Sty.stayFreshAt_of true N79_1FedSnf.freshAt_true) (N79_1Pdv.stayRepeat_ref hD)

/-- Both lines. -/
theorem smallAt : ∀ s : Bool, SmallAt s
  | false => smallAt_first
  | true => smallAt_second

end IGBlueprint.Lib.N79_1Dkf
