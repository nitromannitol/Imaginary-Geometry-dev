import IGBlueprint.Lib.N21_1PairMarkedLift
import IGBlueprint.Lib.N21_1PairOrientedGaps

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A locally integrable reciprocal at the small end of the circle
supplies the exact frozen two-end occupation and integrability test. -/
theorem noCollisionTime_small_gap {X : Angle} (hc : Continuous X) {T : ℝ≥0}
    (hb : ∀ t ≤ T, X t ≤ 1/10)
    (hp : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0<X u.toNNReal)
    (hi : IntervalIntegrable (fun u : ℝ => (X u.toNNReal)⁻¹) volume 0 T) :
    noCollisionTime X T := by
  have hπ : (1/10:ℝ)<2*π := by linarith [Real.pi_gt_three]
  have he (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) : X u.toNNReal < 2*π :=
    (hb _ (Real.toNNReal_le_iff_le_coe.2 hu.2)).trans_lt hπ
  refine ⟨?_,hi,?_⟩
  · filter_upwards [hp,ae_restrict_mem measurableSet_Icc] with u hu hm
    exact ⟨hu,he u hm⟩
  · have hC : ContinuousOn (fun u : ℝ => 2*π-X u.toNNReal) (Icc 0 (T:ℝ)) :=
      (continuous_const.sub (hc.comp continuous_real_toNNReal)).continuousOn
    exact (hC.inv₀ (fun u hu => (sub_pos.2 (he u hu)).ne')).intervalIntegrable_of_Icc T.2

/-- The reciprocal conditions are immediate on an interior window with
positive margins at both endpoints. -/
theorem noCollisionTime_interior_gap {X : Angle} (hc : Continuous X) {T : ℝ≥0}
    {ε : ℝ} (hε : 0<ε) (hb : ∀ t ≤ T, X t ∈ Icc ε (2*π-ε)) :
    noCollisionTime X T := by
  have he (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) : X u.toNNReal ∈ Ioo 0 (2*π) := by
    have h := hb _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
    exact ⟨hε.trans_le h.1,by linarith [h.2]⟩
  refine ⟨?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact he u hu
  · exact ((hc.comp continuous_real_toNNReal).continuousOn.inv₀ fun u hu =>
      (he u hu).1.ne').intervalIntegrable_of_Icc T.2
  · exact ((continuous_const.sub (hc.comp continuous_real_toNNReal)).continuousOn.inv₀ fun u hu =>
      (sub_pos.2 (he u hu).2).ne').intervalIntegrable_of_Icc T.2

/-- The reconstructed lifted marks have the required gap range and
the exact no-collision integrability property in a two-sided initial
window. -/
theorem radialMarkedLift_noCollision {a : CircleWord} {q μ : ℝ}
    {V : ℝ≥0 → MarkedPairState a.Idx} (hV : Continuous V) {B : Angle} {T : ℝ≥0}
    {R : ℝ → ℝ} {dr : MarkedPairDrifts a.Idx}
    (h : MarkedPairPath q μ (a.atGap 0) (a.atGap (2*π)) R dr B V T)
    {ε : ℝ} (hε : 0<ε)
    (hsmall : ∀ t ≤ T,(V t).1 ≤ 1/10 ∧ (V t).2.1 ≤ 1/10)
    (hint : ∀ i : a.Idx, ¬(a.gap i=0 ∨ a.gap i=2*π) → ∀ t ≤ T,
      (V t).2.2.2 i-(V t).2.2.1 ∈ Icc ε (2*π-ε)) :
    (∀ i : a.Idx, ∀ t ≤ T, (radialMarkedLift a V).gap a i t ∈ Icc 0 (2*π)) ∧
    ∀ i : a.Idx, noCollisionTime ((radialMarkedLift a V).gap a i) T := by
  have hπ : (1/10:ℝ)<2*π := by linarith [Real.pi_gt_three]
  have hturn : (2*π:ℝ) ≠ 0 := by linarith [hπ]
  have hx := noCollisionTime_small_gap hV.fst (fun t ht => (hsmall t ht).1) (h.pos.mono fun _ hu => hu.1) h.intX
  have hy := noCollisionTime_small_gap hV.snd.fst (fun t ht => (hsmall t ht).2) (h.pos.mono fun _ hu => hu.2) h.intY
  have hc := IGBlueprint.Lib.N21_3.noCollisionTime_reflect hx
  constructor
  · intro i t ht
    rw [radialMarkedLift_gap]
    by_cases h₀ : a.gap i=0
    · simp only [h₀,if_true]
      exact ⟨(h.nonneg t ht).2,(hsmall t ht).2.trans hπ.le⟩
    · simp only [h₀,if_false]
      by_cases h₁ : a.gap i=2*π
      · simp only [h₁,if_true]
        exact ⟨sub_nonneg.2 ((hsmall t ht).1.trans hπ.le),sub_le_self _ (h.nonneg t ht).1⟩
      · simp only [h₁,if_false]
        have hh := hint i (not_or.2 ⟨h₀,h₁⟩) t ht
        exact ⟨hε.le.trans hh.1,by linarith [hh.2]⟩
  · intro i
    by_cases h₀ : a.gap i=0
    · have he : (radialMarkedLift a V).gap a i=fun t => (V t).2.1 := funext fun t => by rw [radialMarkedLift_gap,h₀,if_pos rfl]
      rwa [he]
    · by_cases h₁ : a.gap i=2*π
      · have he : (radialMarkedLift a V).gap a i=fun t => 2*π-(V t).1 := by
          funext t; simp only [radialMarkedLift_gap,h₀,h₁,hturn,if_false,if_true]
        rw [he]
        exact hc
      · have he : (radialMarkedLift a V).gap a i=fun t => (V t).2.2.2 i-(V t).2.2.1 := by
          funext t; simp only [radialMarkedLift_gap,h₀,h₁,if_false]
        rw [he]
        exact noCollisionTime_interior_gap (((continuous_apply i).comp hV.snd.snd.snd).sub hV.snd.snd.fst)
          hε (hint i (not_or.2 ⟨h₀,h₁⟩))

end IGBlueprint.Lib.N21_1Pair
