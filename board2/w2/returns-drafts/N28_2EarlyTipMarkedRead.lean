import IGBlueprint.Lib.N28_2TipQRead
import IGBlueprint.Lib.N28_2ActualAnnulusInterior
import IGBlueprint.Lib.N28_2ExtendAnnularLog

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3 N24_3

/-- The vanishing calibrated annular deck fixes the full real
source-to-target logarithmic tip correction at the actual mark.
Both Q terms are the actual frozen tip logs. -/
theorem early_tip_marked_read {e y : PlaneRay} {s t : ℝ}
    (he : e.atTip s) (hy : y.atTip t) (he0 : e.η s≠0) (hy0 : y.η t≠0)
    {A K : ℂ→ℂ} {B : ℂ→ℝ} {G : ℂ→ℂ}
    (hA : ContinuousOn A (closure D)) (hAD : MapsTo A D D)
    (hDriver : A (cis (-e.U s))=cis (-y.U t))
    (hMark : y.U t=e.U s-B (cis (-e.U s)))
    {U : Set ℂ} (hU : IsOpen U) (hTip : e.η s∈U) (hK : ContinuousOn K U)
    (hB : Tendsto B (𝓝[D] (cis (-e.U s))) (𝓝 (B (cis (-e.U s)))))
    (hG : Tendsto (fun q=>(G q).im) (𝓝[D] (cis (-e.U s))) (𝓝 0))
    (hEq : ∀ᶠ q in 𝓝[D] (cis (-e.U s)),(G q).im=
      (extQ y t (A q)).im-(extQ e s q).im-B q-(K (chart (e.inv s) q)).im) :
    (y.tipLog t).im-(e.tipLog s).im=(K (e.η s)).im := by
  let q := cis (-e.U s)
  have hq : q∈closure D := by rw [closure_ball 0 one_ne_zero];exact mem_closedBall_zero_iff.2 (by rw [q,norm_cis])
  letI : NeBot (𝓝[D] q) := mem_closure_iff_nhdsWithin_neBot.1 hq
  have hA' : Tendsto A (𝓝[D] q) (𝓝[D] (cis (-y.U t))) := by
    rw [←hDriver]
    exact ((hA q hq).mono subset_closure).tendsto_nhdsWithin hAD
  have hS := tipQ_argument_limit he he0
  have hT := (tipQ_argument_limit hy hy0).comp hA'
  have hK' := Complex.continuous_im.continuousAt.tendsto.comp
    ((hK.continuousAt (hU.mem_nhds hTip)).tendsto.comp (actual_tip_chart_limit he))
  have hAll := ((hT.sub hS).sub hB).sub hK'
  have hZero := tendsto_nhds_unique hG (hAll.congr' hEq.symm)
  linarith

end IGBlueprint.Lib.N28_2
