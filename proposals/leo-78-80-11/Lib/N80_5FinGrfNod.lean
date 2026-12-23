import IGBlueprint.Lib.N80_5FinGrfExt
import IGBlueprint.Lib.N80_5FinFasNod

/-!
# Node 80.5 from the pieces in the exterior form

`n80_5_of_exterior`: the frozen text of node 80.5 as in `n80_5_of_pieces` (`N80_5FinFasNod`), but without `GroundedReadingF`:
`MeanLimitE` stands in place of `GroundedReadingF` and `MeanLimitF`; the general pieces `MarkovStep` and `ExteriorRayUniqueE`
are asked for beside it.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N80_5FinGrf

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
  IGBlueprint.Lib.N80_5FinFix IGBlueprint.Lib.N80_5Fin
open scoped NNReal ENNReal Real Classical

/-- `exitField_of` (`N80_5FinJnExc2`) with the exterior form. -/
theorem exitField_ofE (p : PairParameters) (hp : p.good) (hExt : ExteriorExitE p)
    (hUniq : ExteriorRayUniqueE) : ExitField p := by
  have hLift : RayLift p := rayLift_of p hp (cutField_of p)
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h1 := hExt M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h2 := hLift M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  filter_upwards [h1, h2] with c hc1 hc2
  intro hlaw V a hV ha haP
  obtain ⟨m, J, hU, hJ, hJa⟩ := hc1 hlaw V a hV ha haP
  have hseed : (p.seed c).good := ⟨hp.1.1, rho_gt p hp⟩
  obtain ⟨J₀, hJ₀, -⟩ := N22_1.exists_proper_exit_full_witness (p.seed c) hseed hU hV
  have hsame := hUniq (p.seed c) hseed _ V m hU hV (exists_hull_region M hM V hV) J J₀ hJ hJ₀
  obtain ⟨G, hG, hGη, hmap⟩ := hc2 hlaw V a hV ha haP m J₀ hU hJ₀ (hsame.symm.trans hJa)
  exact ⟨m, G, hU, hG, hGη, hmap.symm ▸ hJ₀⟩

/-- `ExteriorExitE` from the level pieces in the exterior form. -/
theorem exteriorExitE_of_pieces (p : PairParameters) (hp : p.good) (h79 : N79_1) (hC : ChainCoupling p)
    (hV : GrowthVersion p) (hS : LevelStubs p (TailCoupled p)) (hLift : LiftChoice p (TailCoupled p))
    (hA : LevelApproachF p (TailCoupled p)) (hL : MeanLimitE p (TailCoupled p)) (hMk : MarkovStep p) :
    ExteriorExitE p :=
  exteriorExitE_of_coupled p QMeas.edgeAngle_borel hC (twistHarmonic p) hLift
    (hMk hS hA hL (cutMeasurable_of p (meanBorel p) markedNull) (levelGrowth h79 p hp hV))

/-- **Node 80.5** from the nodes 79.1 and 80.1, the two line pieces of 79.1, `LiftChoice`, `LevelApproachF`, `MeanLimitE`,
`MarkovStep` and `ExteriorRayUniqueE`. `GroundedReadingF` is not used. -/
theorem n80_5_of_exterior (h791 : type_of% @IGBlueprint.n79_1) (h801 : type_of% @IGBlueprint.n80_1)
    (hN : ∀ p : PairParameters, p.good → QMeas.Nested p)
    (hD : ∀ p : PairParameters, p.good → QMeas.DrivenLines p)
    (hLift : ∀ p : PairParameters, p.good → LiftChoice p (TailCoupled p))
    (hA : ∀ p : PairParameters, p.good → LevelApproachF p (TailCoupled p))
    (hL : ∀ p : PairParameters, p.good → MeanLimitE p (TailCoupled p))
    (hMk : ∀ p : PairParameters, p.good → MarkovStep p) (hUq : ExteriorRayUniqueE) : Stm80_5 :=
  n80_5_of_exitField h791 (fun p hp =>
    have hV : GrowthVersion p := growthVersion_of_lines p hp h791 (hN p hp) (hD p hp)
    exitField_ofE p hp (exteriorExitE_of_pieces p hp h791
      (chainCoupling h791 h801 (N80_2Fin.n80_2_of h791 h801) p hp hV) hV
      (N80_5FinStb.levelStubs p hp h791 (hN p hp) (hD p hp) hV) (hLift p hp) (hA p hp) (hL p hp) (hMk p hp)) hUq)
    QMeas.growthAnalytic

end IGBlueprint.Lib.N80_5FinGrf

end
