import IGBlueprint.Lib.N21_1PairMarkedCornerUnique
import IGBlueprint.Lib.N21_1PairRadialMarkedState
import IGBlueprint.Lib.N21_1PairRadialMarkedRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Two frozen radial solutions at the double corner, driven by the same
Brownian motion, agree almost surely throughout a positive common
localization interval in the original clock. -/
theorem markedRadial_local_pathwise {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (haK : ¬ a.killed)
    {i₀ i₁ : a.Idx} (hi₀ : a.gap i₀=0) (hi₁ : a.gap i₁=2*π)
    {X₁ X₂ : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    (hX₁ : Adapted F (fun t ω => (X₁ ω).past t)) (hX₂ : Adapted F (fun t ω => (X₂ ω).past t))
    (hs₁ : ∀ᵐ ω ∂P, (X₁ ω).solves q μ a (B · ω))
    (hs₂ : ∀ᵐ ω ∂P, (X₂ ω).solves q μ a (B · ω))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S) :
    ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) ∧
      ∀ᵐ ω ∂P, 0 < τ ω ∧ (τ ω:ℝ≥0∞) ≤ (X₁ ω).life ∧ (τ ω:ℝ≥0∞) ≤ (X₂ ω).life ∧
        ∀ t ≤ τ ω, (X₁ ω).W t = (X₂ ω).W t ∧ ∀ i, (X₁ ω).V i t = (X₂ ω).V i t := by
  have hρ : -2 < a.atGap 0 ∧ -2 < a.atGap (2*π) := by simpa [CircleWord.killed,not_or,not_le] using haK
  obtain ⟨ε,δ,hε,hεπ,hδ,hδsmall,hwindow⟩ := markedRadial_small_window ha
  obtain ⟨dr,hF,hG0,hG⟩ := exists_markedRadialDrifts a hε hεπ
  obtain ⟨rem,hrem,hremb,hremEq,hremp⟩ := exists_extended_cot_remainder
  obtain ⟨U₁,hU₁⟩ := exists_markedRadial_state_paths hi₀ hi₁ hB₀ hX₁ hs₁ hnull
  obtain ⟨U₂,hU₂⟩ := exists_markedRadial_state_paths hi₀ hi₁ hB₀ hX₂ hs₂ hnull
  let z := markedRadialStart a
  let Y (t : ℝ≥0) (ω : Ω) := δ⁻¹*max ‖U₁.1 t ω-z‖ ‖U₂.1 t ω-z‖
  have hYm (t : ℝ≥0) : Measurable[F t] (Y t) := by
    have h₁ : Measurable[F t] (fun ω => U₁.1 t ω-z) := (U₁.2.1 t).sub_const z
    have h₂ : Measurable[F t] (fun ω => U₂.1 t ω-z) := (U₂.2.1 t).sub_const z
    have hn₁ : Measurable[F t] (fun ω => ‖U₁.1 t ω-z‖) := continuous_norm.measurable.comp h₁
    have hn₂ : Measurable[F t] (fun ω => ‖U₂.1 t ω-z‖) := continuous_norm.measurable.comp h₂
    exact measurable_const.mul (hn₁.max hn₂)
  have hYc (ω : Ω) : Continuous (Y · ω) := continuous_const.mul
    ((((U₁.2.2.1 ω).sub continuous_const).norm).max (((U₂.2.2.1 ω).sub continuous_const).norm))
  have hY₀ (ω : Ω) : Y 0 ω = 0 := by simp [Y,z,U₁.2.2.2,U₂.2.2.2]
  let ζ₁ (ω : Ω) := (min 1 (X₁ ω).life).toNNReal
  let ζ₂ (ω : Ω) := (min 1 (X₂ ω).life).toNNReal
  let τ (ω : Ω) := min (Semimart.hitTime Y 1 ω) (min (ζ₁ ω) (ζ₂ ω))
  have hζ₁ := isStoppingTime_capped_radialLife hX₁ 1
  have hζ₂ := isStoppingTime_capped_radialLife hX₂ 1
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) := by
    simpa only [τ,ζ₁,ζ₂,WithTop.coe_min,ENNReal.coe_one] using (Semimart.isStoppingTime_hitTime hYm hYc 1).min (hζ₁.min hζ₂)
  have hτT (ω : Ω) : τ ω ≤ 1 := (min_le_left _ _).trans (Semimart.hitTime_le Y 1 ω)
  have hτ₁ (ω : Ω) : (τ ω:ℝ≥0∞) ≤ (X₁ ω).life := by
    have he : (ζ₁ ω:ℝ≥0∞) = min 1 (X₁ ω).life := ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    exact (ENNReal.coe_le_coe.2 ((min_le_right _ _).trans (min_le_left _ _))).trans (he.symm ▸ min_le_right _ _)
  have hτ₂ (ω : Ω) : (τ ω:ℝ≥0∞) ≤ (X₂ ω).life := by
    have he : (ζ₂ ω:ℝ≥0∞) = min 1 (X₂ ω).life := ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    exact (ENNReal.coe_le_coe.2 ((min_le_right _ _).trans (min_le_right _ _))).trans (he.symm ▸ min_le_right _ _)
  have hnorm (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ ω) : ‖U₁.1 t ω-z‖ ≤ δ ∧ ‖U₂.1 t ω-z‖ ≤ δ := by
    have hh := (pair_hitTime_bounds (mΩ := mΩ) hYc hY₀ (show (0:ℝ≥0) < 1 from one_pos) ω).2 t (ht.trans (min_le_left _ _))
    rw [abs_of_nonneg (by dsimp [Y]; positivity)] at hh
    have he₁ := le_max_left ‖U₁.1 t ω-z‖ ‖U₂.1 t ω-z‖
    have he₂ := le_max_right ‖U₁.1 t ω-z‖ ‖U₂.1 t ω-z‖
    dsimp [Y] at hh
    have hs : max ‖U₁.1 t ω-z‖ ‖U₂.1 t ω-z‖ ≤ δ := by
      have hmul := mul_le_mul_of_nonneg_left hh hδ.le
      rw [← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul,mul_one] at hmul
      exact hmul
    exact ⟨he₁.trans hs,he₂.trans hs⟩
  have hpath : ∀ᵐ ω ∂P, 0 < τ ω ∧
      MarkedPairPath q μ (a.atGap 0) (a.atGap (2*π)) rem dr (B · ω) (U₁.1 · ω) (τ ω) ∧
      MarkedPairPath q μ (a.atGap 0) (a.atGap (2*π)) rem dr (B · ω) (U₂.1 · ω) (τ ω) ∧
      ∀ t ≤ τ ω, ‖U₁.1 t ω‖ ≤ ‖z‖+1 ∧ ‖U₂.1 t ω‖ ≤ ‖z‖+1 := by
    filter_upwards [hs₁,hs₂,hU₁,hU₂] with ω hs₁' hs₂' hU₁' hU₂'
    have hζ₁p : 0 < ζ₁ ω := ENNReal.toNNReal_pos (ne_of_gt (lt_min one_pos ((radial_life_pos_iff_not_killed hs₁' (hB₀ ω)).2 haK)))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    have hζ₂p : 0 < ζ₂ ω := ENNReal.toNNReal_pos (ne_of_gt (lt_min one_pos ((radial_life_pos_iff_not_killed hs₂' (hB₀ ω)).2 haK)))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    have hw₁ (t : ℝ≥0) (ht : t ≤ τ ω) := hwindow i₀ i₁ (X₁ ω) t
      (by rw [← hU₁' t]; exact (hnorm ω t ht).1)
    have hw₂ (t : ℝ≥0) (ht : t ≤ τ ω) := hwindow i₀ i₁ (X₂ ω) t
      (by rw [← hU₂' t]; exact (hnorm ω t ht).2)
    have hh₁ := markedPairPath_of_radial hs₁' (hB₀ ω) hi₀ hi₁ (hτ₁ ω) hremEq dr hF hG0 hG
      (fun t ht => (hw₁ t ht).1) (fun i hi t ht => (hw₁ t ht).2 i hi)
    have hh₂ := markedPairPath_of_radial hs₂' (hB₀ ω) hi₀ hi₁ (hτ₂ ω) hremEq dr hF hG0 hG
      (fun t ht => (hw₂ t ht).1) (fun i hi t ht => (hw₂ t ht).2 i hi)
    refine ⟨lt_min (pair_hitTime_bounds (mΩ := mΩ) hYc hY₀ one_pos ω).1 (lt_min hζ₁p hζ₂p),
      hh₁.congr (fun t _ => (hU₁' t).symm),hh₂.congr (fun t _ => (hU₂' t).symm),?_⟩
    intro t ht
    have hb (v : MarkedPairState a.Idx) (hv : ‖v-z‖ ≤ δ) : ‖v‖ ≤ ‖z‖+1 := by
      calc
        ‖v‖ = ‖(v-z)+z‖ := by rw [sub_add_cancel]
        _ ≤ ‖v-z‖+‖z‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    exact ⟨hb _ (hnorm ω t ht).1,hb _ (hnorm ω t ht).2⟩
  have he := marked_corner_indistinguishable hq hρ.1 hρ.2 dr hrem hremb hremp
    (show 0 ≤ ‖z‖+1 by positivity) (fun _ => ⟨rfl,rfl⟩) U₁ U₂ hnull hB hBc hB₀ one_pos hτ hτT hpath
  refine ⟨τ,hτ,?_⟩
  filter_upwards [he,hpath,hs₁,hs₂,hU₁,hU₂] with ω he' hp hs₁' hs₂' hU₁' hU₂'
  have hW (t : ℝ≥0) (ht : t ≤ τ ω) : (X₁ ω).W t = (X₂ ω).W t := by
    have hw := he' t ht
    rw [hU₁' t,hU₂' t] at hw
    exact congrArg (fun v => v.2.2.1) hw
  exact ⟨hp.1,hτ₁ ω,hτ₂ ω,fun t ht => ⟨hW t ht,radial_force_eq_of_driver_eq hs₁' hs₂' (hτ₁ ω) (hτ₂ ω) hW t ht⟩⟩

end IGBlueprint.Lib.N21_1Pair
