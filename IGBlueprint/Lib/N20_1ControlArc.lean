import IGBlueprint.Lib.N20_1Forward
import IGBlueprint.Lib.N20_1Q

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1J N20_1W

/-- The explicit held-gap solution approaches the antipodal level uniformly in the
initial angle. -/
theorem eventually_holdGap_near_pi {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℝ in atTop, ∀ x : ℝ, |holdGap x t - π| < η := by
  have hc : Continuous (fun z : ℝ => 2 * Real.arccos z) :=
    continuous_const.mul Real.continuous_arccos
  have h₀ : 2 * Real.arccos 0 = π := by rw [Real.arccos_zero]; ring
  have hm : {z : ℝ | |2 * Real.arccos z - π| < η} ∈ 𝓝 0 := by
    have hmem : ball π η ∈ 𝓝 ((fun z : ℝ => 2 * Real.arccos z) 0) := by
      change ball π η ∈ 𝓝 (2 * Real.arccos 0)
      rw [h₀]
      exact ball_mem_nhds _ hη
    change (fun z : ℝ => 2 * Real.arccos z) ⁻¹' ball π η ∈ 𝓝 0
    exact hc.continuousAt hmem
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hm
  have hlim : Tendsto (fun t : ℝ => Real.exp (-t / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const two_pos)
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with t ht x
  apply hεs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, hcos, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans_lt ht

/-- A single driver tube works simultaneously for the whole initially separated
arc during the hold. -/
theorem held_arc_control_accurate {T : ℝ≥0} {δ η : ℝ} (hδ : δ ∈ Ioo 0 π)
    (hη : 0 < η) (hηδ : η ≤ δ / 2) :
    ∃ ε > 0, ∀ W : Angle, Continuous W → (∀ t ≤ T, |W t - W 0| ≤ ε) →
      ∀ x ∈ Icc δ (2 * π - δ), ∃ θ : ℝ → ℝ, θ 0 = x + W 0 ∧
        (∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt θ
          (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r) ∧
        ∀ t ≤ T, θ t - W t ∈ Icc (δ / 2) (2 * π - δ / 2) ∧
          |θ t - W t - holdGap x t| < η := by
  let α := δ / 2
  let β := 2 * π - δ / 2
  have hα : 0 < α := half_pos hδ.1
  have hβ : β < 2 * π := by dsimp [β]; linarith [hδ.1]
  have hab : α ≤ β := by dsimp [α, β]; linarith [hδ.2, Real.pi_pos]
  let L := 1 / (2 * min (Real.sin (α / 2)) (Real.sin (β / 2)) ^ 2)
  have hm := sin_half_min_pos hα hab hβ
  have hL : 0 < L := by dsimp [L]; positivity
  let ε := η / (2 * Real.exp (L * T))
  have hε : 0 < ε := div_pos hη (by positivity)
  have hbound : ε * Real.exp (L * T) < η := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, show η * Real.exp (L * (T : ℝ)) /
      (2 * Real.exp (L * (T : ℝ))) = η / 2 by field_simp]
    linarith
  refine ⟨ε, hε, fun W hW hTube x hx => ?_⟩
  have hx' : x ∈ Ioo 0 (2 * π) := ⟨hδ.1.trans_le hx.1, hx.2.trans_lt (by linarith [hδ.1])⟩
  have hy (t : ℝ≥0) (_ : t ≤ T) : holdGap x t ∈ Icc (α + η) (β - η) := by
    have h := holdGap_mem hx' t.2
    refine ⟨?_, ?_⟩
    · have hl : δ ≤ holdGap x (t : ℝ) := (le_min hx.1 hδ.2.le).trans h.1
      change δ / 2 + η ≤ holdGap x (t : ℝ)
      linarith
    · have hu : holdGap x (t : ℝ) ≤ 2 * π - δ :=
        h.2.trans (max_le hx.2 (by linarith [hδ.2]))
      change 2 * π - δ / 2 - η ≥ holdGap x (t : ℝ)
      linarith
  obtain ⟨θ, ht0, htd, hnear, -⟩ := angle_follow hW ((continuous_holdGap x).comp NNReal.continuous_coe)
    (c := 0) hα hβ hL (cot_half_lipschitz hα hab hβ)
    (by simpa only [zero_mul, sub_zero] using hTube) hbound hy
    (fun t _ => by simpa only [Function.comp_apply, zero_mul, sub_zero] using holdGap_eq hx' t)
  refine ⟨θ, ht0, htd, fun t ht => ⟨?_, hnear t ht⟩⟩
  have hnear' : |θ (t : ℝ) - W t - holdGap x (t : ℝ)| < η := hnear t ht
  have hdist := abs_lt.1 hnear'
  have hy' := hy t ht
  dsimp [α, β] at hy'
  exact ⟨show δ / 2 ≤ θ (t : ℝ) - W t by linarith [hy'.1, hdist.1],
    show θ (t : ℝ) - W t ≤ 2 * π - δ / 2 by linarith [hy'.2, hdist.2]⟩

theorem held_arc_control {T : ℝ≥0} {δ : ℝ} (hδ : δ ∈ Ioo 0 π) :
    ∃ ε > 0, ∀ W : Angle, Continuous W → (∀ t ≤ T, |W t - W 0| ≤ ε) →
      ∀ x ∈ Icc δ (2 * π - δ), ∃ θ : ℝ → ℝ, θ 0 = x + W 0 ∧
        (∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt θ
          (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r) ∧
        ∀ t ≤ T, θ t - W t ∈ Icc (δ / 2) (2 * π - δ / 2) ∧
          |θ t - W t - holdGap x t| < δ / 2 :=
  held_arc_control_accurate hδ (half_pos hδ.1) le_rfl

/-- Over the two short turns, a bounded driver displacement keeps every point starting
near the antipode separated from the driver. -/
theorem short_arc_control {W : Angle} (hW : Continuous W) {T : ℝ≥0} (hT : (T : ℝ) ≤ 1 / 20)
    (hmove : ∀ t ≤ T, |W t - W 0| ≤ 1 / 2)
    {x : ℝ} (hx : |x - π| ≤ 1 / 4) :
    ∃ θ : ℝ → ℝ, θ 0 = x + W 0 ∧
      (∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt θ
        (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r) ∧
      ∀ r ∈ Icc 0 (T : ℝ), θ r - W r.toNNReal ∈ Icc (π / 2) (3 * π / 2) := by
  let ε := π / 2
  have hε : 0 < ε := half_pos Real.pi_pos
  have heπ : ε < π := by dsimp [ε]; linarith [Real.pi_pos]
  let b := GapPath.gDrift 1 0 ε
  have hb : GapPath.Admissible b := GapPath.admissible_gDrift (m := 0) zero_le_one hε heπ
  have hbound (z : ℝ) : |b z| ≤ 1 := by
    have h := GapPath.abs_gDrift_le (a := 1) (m := 0) zero_le_one hε heπ z
    have hcot : Real.cot (ε / 2) = 1 := by
      have ht := Real.tan_pi_div_four
      rw [Real.tan_eq_sin_div_cos, div_eq_iff] at ht
      · rw [show ε / 2 = π / 4 by dsimp [ε]; ring, Real.cot_eq_cos_div_sin,
          ht, one_mul, div_self]
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
          by linarith [Real.pi_pos]⟩).ne'
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
          by linarith [Real.pi_pos]⟩).ne'
    simpa only [b, hcot, one_mul, abs_zero, add_zero] using h
  let f (r : ℝ) := W 0 - W r.toNNReal
  have hf : Continuous f := continuous_const.sub (hW.comp continuous_real_toNNReal)
  let u := GapPath.uncSol b x f
  let θ (r : ℝ) := u r + W 0
  have hder := GapPath.uncSol_hasDerivWithinAt (x := x) hb hf T.2
  have hu : ContinuousOn u (Icc 0 (T : ℝ)) := fun r hr => (hder r hr).continuousWithinAt
  have hband (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : θ r - W r.toNNReal ∈ Icc (π / 2) (3 * π / 2) := by
    have hrt : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 hr.2
    have hdist := abs_le.1 (hmove r.toNNReal hrt)
    have he := GapPath.pathSol_eq (x := x) hb hf hr.1
    change u r + f r = x + f r + ∫ s in (0 : ℝ)..r, b (u s + f s) at he
    have hinteg : |∫ s in (0 : ℝ)..r, b (u s + f s)| ≤ r := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans ?_
      have hcomp : ContinuousOn (fun s => b (u s + f s)) (Icc 0 r) :=
        (GapPath.continuous_gDrift (m := 0) zero_le_one hε heπ).comp_continuousOn
          ((hu.mono (Icc_subset_Icc_right hr.2)).add hf.continuousOn)
      calc
        _ ≤ ∫ _s in (0 : ℝ)..r, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hr.1
            (hcomp.norm.intervalIntegrable_of_Icc hr.1) intervalIntegrable_const
            (fun s _ => by simpa only [Real.norm_eq_abs] using hbound (u s + f s))
        _ = r := by simp
    have hi := abs_le.1 hinteg
    have hxi := abs_le.1 hx
    have hπ := Real.pi_gt_three
    dsimp [θ, f] at he ⊢
    exact ⟨by linarith [hr.2], by linarith [hr.2]⟩
  refine ⟨θ, by simp only [θ, u, GapPath.uncSol_zero hb hf], ?_, hband⟩
  intro r hr
  have hg : θ r - W r.toNNReal ∈ Icc ε (2 * π - ε) := by
    simpa only [ε, show 2 * π - π / 2 = 3 * π / 2 by ring] using hband r hr
  change HasDerivWithinAt (fun r => u r + W 0)
    (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r
  have he := (hder r hr).add_const (W 0)
  refine he.congr_deriv ?_
  show b (u r + f r) = _
  rw [show u r + f r = θ r - W r.toNNReal by dsimp [θ, f]; ring]
  simpa [b] using GapPath.gDrift_of_mem (a := 1) (m := 0) hg

end IGBlueprint.Lib.N20_1
