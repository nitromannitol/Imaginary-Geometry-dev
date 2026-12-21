import IGBlueprint.Lib.N21_2ExteriorSew
import IGBlueprint.Lib.N21_2Lift

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 N21_1Pair

/-- The exact normalized chart correction, written in the later disk,
is the earlier correction minus the disk inverse transition correction. -/
theorem chartTerm_inverse_step {e : PlaneRay} (he : e.generated) (p : Seed) (s : ℝ) (T : ℝ≥0)
    {w : ℂ} (hw : w∈(puncDisc : Set ℂ)) :
    let r := e.inward s
    e.chartTerm p (s+T) (chart (e.inv (s+T)) w) =
      e.chartTerm p s (chart (e.inv s) (r.inv T w)) -
      (p.a*(logRatio D (r.inv T) (-(T:ℝ)) w).im-p.σ*(logDeriv D (r.inv T) (-(T:ℝ)) w).im+
        p.b*(logRatio D (r.inv T) (-(T:ℝ)) w).re) := by
  intro r
  have hU := (N20_0.continuous_of_generated he).1
  have hW : Continuous r.W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hW' : ContinuousOn (fun u : ℝ=>r.W u.toNNReal) (Icc 0 (T:ℝ)) := (hW.comp continuous_real_toNNReal).continuousOn
  have hG : r.inv T w∈(puncDisc : Set ℂ) := by
    have hinv := RadGen.bijOn_radialInv hW'
    have hwD := hinv.mapsTo hw.1
    have hs := ((he (s+T)).2.2.2 s (by linarith [T.2])).2.2.2 T le_rfl
    exact ⟨(recipChart_radialMap hs hwD).1,radialInv_ne_zero hW' hw.1 hw.2⟩
  obtain ⟨hQ,hL⟩ := exterior_logs_inverse_step he s T w hw.1
  have hterm (t : ℝ) (z : ℂ) (hz : z≠0) :
      e.chartTerm p t (chart (e.inv t) z) =
      p.a*(extQ e t z).im-p.σ*(extL e t z).im+p.b*(extQ e t z).re+p.b*t-π*p.σ := by
    simp only [PlaneRay.chartTerm,extQ,extL,extDisc_of_ne _ hz]
  rw [hterm _ _ hw.2,hterm _ _ hG.2]
  change p.a*(extQ e (s+T) w).im-p.σ*(extL e (s+T) w).im+p.b*(extQ e (s+T) w).re+p.b*(s+T)-π*p.σ =
    p.a*(extQ e s (r.inv T w)).im-p.σ*(extL e s (r.inv T w)).im+p.b*(extQ e s (r.inv T w)).re+p.b*s-π*p.σ-_
  rw [hQ,hL]
  change _ = _
  simp only [Complex.sub_im,Complex.sub_re,Complex.ofReal_im,Complex.ofReal_re]
  simp only [r,Radial.inv]
  ring

end IGBlueprint.Lib.N21_2
