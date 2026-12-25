import IGBlueprint.S77Ordered
import MoT.Sk09Join

/-!
# 16.C1: the law of the cut cone, from 9.1 and the reversal of the ray.

Text: `paper/parts/22-zip.tex`, 771 to 793.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk16

theorem outLaw_prob {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : IsProbabilityMeasure (outLaw γ W) :=
  isProbabilityMeasure_wpTrace hγ hW

/-! ## 16.C1 -/

section
open IGBlueprint.Lib
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] IGBlueprint.curveTopology

theorem measurable_curveInvert : Measurable fun A : Curve => A.map invert :=
  (N17_2Chart.continuous_mapCurve SphereTopology.continuous_invert).measurable

theorem measurable_curveRev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable

end

theorem measurable_invertedReverse : Measurable invertedReverse := measurable_curveInvert.comp measurable_curveRev

/-- **The outward ray read backwards** under `z ↦ 1/z` has the same law. -/
theorem outLaw_reverse {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : (outLaw γ W).map invertedReverse = outLaw γ W := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hl : 0 < lam (γ ^ 2) := by unfold lam InteractingSLE.sleLambda; positivity
  let p : PairParameters := ⟨γ ^ 2, W * lam (γ ^ 2), W * lam (γ ^ 2) / 2⟩
  have h : 0 < W * lam (γ ^ 2) := mul_pos hW hl
  have hp : p.good :=
    ⟨⟨hk, hk4⟩, ⟨by show (0 : ℝ) < W * lam (γ ^ 2) / 2; positivity, by show W * lam (γ ^ 2) / 2 < W * lam (γ ^ 2); linarith⟩⟩
  have hρ : p.ρ = W - 2 := by
    show (W * lam (γ ^ 2) - W * lam (γ ^ 2) / 2) / lam (γ ^ 2) - 2 + (W * lam (γ ^ 2) / 2 / lam (γ ^ 2) - 2) + 2 = _
    field_simp; ring
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := n74_0 p hp 0
  rw [hρ] at h1 h2
  simp only [neg_zero, zero_div] at h1 h2
  have h4 := congrArg (Measure.map Prod.fst) h3
  have ms : Measurable swapReversed :=
    (measurable_invertedReverse.comp measurable_snd).prodMk (measurable_invertedReverse.comp measurable_fst)
  rw [Measure.map_map measurable_fst ms, h1] at h4
  show (wpTrace (γ ^ 2) (W - 2) 0).map invertedReverse = wpTrace (γ ^ 2) (W - 2) 0
  rw [← h2, Measure.map_map measurable_invertedReverse measurable_snd, h2]
  exact h4

/-- The curve of 9.1 has the law of the outward ray. -/
theorem zipperOrientedLaw_eq {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : zipperOrientedLaw γ W = outLaw γ W := by
  have hi : Continuous invert := Lib.SphereTopology.continuous_invert
  have e : Curve.rev ∘ (fun A : Curve => A.map invert) = invertedReverse := funext fun A =>
    Lib.N77_3Fin.Sup.map_rev hi.continuousOn
  unfold zipperOrientedLaw thinInwardLaw
  rw [Measure.map_map measurable_curveRev measurable_curveInvert, e]
  exact outLaw_reverse hγ hW

/-- **16.C1.** The cone of weight `W` cut by the independent outward ray is the wedge of weight `W`. Text: 22-zip 771 to 793. -/
theorem n16_C1 {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : HasLawOn (coneSlit γ W) (coneCut γ) (wedge γ W) := by
  have h := MoT.Sk09.join_9_1 hγ hW
  rw [zipperOrientedLaw_eq hγ hW] at h
  exact h

end MoT.Sk16
