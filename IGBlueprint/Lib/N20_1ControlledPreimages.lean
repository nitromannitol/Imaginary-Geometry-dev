import IGBlueprint.Lib.N20_1ControlArc

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1J

/-- Transport an angular enclosure of the original-circle preimages through a
segment on which the representative trajectories stay separated. -/
theorem preimages_after_angle_control {W : Angle} (hW : Continuous W) {s T : ℝ≥0}
    (hg : diskGenerated W s) (hrest : diskGenerated (RadSew.shiftW W s) T) {J : Set ℝ} {N : Set ℂ}
    (hstart : ∀ z ∈ closure D, radialInv W s z ∉ D → ∃ x ∈ J, z = cis (x + W s))
    {δ : ℝ} (hδ : δ ∈ Ioo 0 π)
    (htraj : ∀ x ∈ J, ∃ θ : ℝ → ℝ, θ 0 = x + W s ∧ cis (θ T) ∈ N ∧
      (∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt θ
        (Real.cot ((θ r - W (s + r.toNNReal)) / 2)) (Icc 0 (T : ℝ)) r) ∧
      ∀ r ∈ Icc 0 (T : ℝ), θ r - W (s + r.toNNReal) ∈ Icc δ (2 * π - δ)) :
    ∀ z ∈ closure D, radialInv W (s + T) z ∉ D → z ∈ N := by
  apply preimages_after_control hW hg hrest
  intro z hz hbad
  obtain ⟨x, hx, rfl⟩ := hstart z hz hbad
  obtain ⟨θ, hθ0, hθT, hθd, hθb⟩ := htraj x hx
  refine ⟨fun r => cis (θ r), congrArg cis hθ0, hθT, circle_traj hθd ?_,
    2 * Real.sin (δ / 2), ?_, ?_⟩
  · intro r hr
    change Real.sin ((θ r - W (s + r.toNNReal)) / 2) ≠ 0
    apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne'
    · linarith [(hθb r hr).1, hδ.1]
    · linarith [(hθb r hr).2, hδ.1]
  · have hs := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ.1) (by linarith [hδ.2, Real.pi_pos])
    positivity
  · intro r hr
    rw [cis_mul_cis, ← sub_eq_add_neg]
    exact sep_of_gap hδ.1 (hθb r hr)

/-- Two angle trajectories with the same driver contract their ordinary angular
distance when their gaps stay in the open interval between collisions. -/
theorem angle_distance_nonincreasing {W : Angle} {T : ℝ≥0} {θ ψ : ℝ → ℝ}
    (hθ : ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt θ
      (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r)
    (hψ : ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt ψ
      (Real.cot ((ψ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r)
    (hbθ : ∀ r ∈ Icc 0 (T : ℝ), θ r - W r.toNNReal ∈ Ioo 0 (2 * π))
    (hbψ : ∀ r ∈ Icc 0 (T : ℝ), ψ r - W r.toNNReal ∈ Ioo 0 (2 * π)) :
    ∀ r ∈ Icc 0 (T : ℝ), |θ r - ψ r| ≤ |θ 0 - ψ 0| := by
  let d : ℝ → ℝ := θ - ψ
  have hD (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) : HasDerivWithinAt d
      (Real.cot ((θ r - W r.toNNReal) / 2) - Real.cot ((ψ r - W r.toNNReal) / 2))
      (Icc 0 (T : ℝ)) r := (hθ r hr).sub (hψ r hr)
  have hc : ContinuousOn d (Icc 0 (T : ℝ)) := fun r hr => (hD r hr).continuousWithinAt
  have hanti : AntitoneOn (fun r => d r ^ 2) (Icc 0 (T : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 _) (hc.pow 2)
      (fun r hr => ((hD r (interior_subset hr)).pow 2).mono interior_subset) ?_
    intro r hr
    have hr' := interior_subset hr
    have hcontract := GapContraction.cot_half_monotone (hbθ r hr') (hbψ r hr')
    change (2 : ℝ) * d r ^ (2 - 1) * _ ≤ 0
    simp only [Nat.reduceSub, pow_one]
    have hdiff : θ r - W r.toNNReal - (ψ r - W r.toNNReal) = d r := by
      change _ = θ r - ψ r
      ring
    rw [hdiff] at hcontract
    nlinarith [sq_nonneg (d r)]
  intro r hr
  have hb := hanti ⟨le_rfl, T.2⟩ hr hr.1
  exact abs_le_of_sq_le_sq (by simpa [d, sq_abs] using hb) (abs_nonneg _)

/-- A long enough hold sends every original-circle access into one fixed angular
neighborhood of the antipode, with a uniform driver tolerance. -/
theorem held_preimages_near_pi {δ η : ℝ} (hδ : δ ∈ Ioo 0 π) (hη : 0 < η) :
    ∃ L : ℝ≥0, 0 < L ∧ (∀ x, |N20_1W.holdGap x L - π| < η / 2) ∧
      ∃ ε > 0, ∀ W : Angle, Continuous W → ∀ s : ℝ≥0,
      diskGenerated W s → diskGenerated (RadSew.shiftW W s) L →
      (∀ t ≤ L, |W (s + t) - W s| ≤ ε) →
      (∀ z ∈ closure D, radialInv W s z ∉ D →
        ∃ x ∈ Icc δ (2 * π - δ), z = cis (x + W s)) →
      ∀ z ∈ closure D, radialInv W (s + L) z ∉ D →
        ∃ x ∈ Ioo (π - η) (π + η), z = cis (x + W (s + L)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (eventually_holdGap_near_pi (half_pos hη))
  let L : ℝ≥0 := 1 + N.toNNReal
  have hL : 0 < L := by dsimp [L]; positivity
  have hNL : N ≤ (L : ℝ) := (Real.le_coe_toNNReal N).trans (by dsimp [L]; push_cast; linarith)
  let a := min (η / 2) (δ / 2)
  have ha : 0 < a := lt_min (half_pos hη) (half_pos hδ.1)
  obtain ⟨ε, hε, hctrl⟩ := held_arc_control_accurate (T := L) hδ ha (min_le_right _ _)
  refine ⟨L, hL, hN L hNL, ε, hε, fun W hW s hg hrest hdriver hstart => ?_⟩
  apply preimages_after_angle_control hW hg hrest hstart (δ := δ / 2)
    ⟨half_pos hδ.1, by linarith [hδ.2, Real.pi_pos]⟩
  intro x hx
  obtain ⟨θ, hθ0, hθd, hθ⟩ := hctrl (RadSew.shiftW W s) (RadSew.continuous_shiftW hW s)
    (by simpa [RadSew.shiftW] using hdriver) x hx
  refine ⟨θ, by simpa [RadSew.shiftW] using hθ0, ?_, hθd, fun r hr => ?_⟩
  · have hdist := abs_lt.1 (hθ L le_rfl).2
    have hnear := abs_lt.1 (hN (L : ℝ) hNL x)
    have hal : a ≤ η / 2 := min_le_left _ _
    change ∃ y ∈ Ioo (π - η) (π + η), cis (θ L) = cis (y + W (s + L))
    have hdist' : -a < θ L - W (s + L) - N20_1W.holdGap x L ∧
        θ L - W (s + L) - N20_1W.holdGap x L < a := hdist
    exact ⟨θ L - W (s + L), ⟨by linarith [hdist'.1, hnear.1],
      by linarith [hdist'.2, hnear.2]⟩, congrArg cis (sub_add_cancel _ _).symm⟩
  · have ht : r.toNNReal ≤ L := (Real.toNNReal_le_iff_le_coe).2 hr.2
    simpa only [Real.coe_toNNReal _ hr.1, RadSew.shiftW] using (hθ r.toNNReal ht).1

/-- On a short controlled segment, every preimage in the initial antipodal arc
stays within its initial angular distance of the force. -/
theorem controlled_preimages_near_force {W : Angle} (hW : Continuous W) {s T : ℝ≥0}
    (hg : diskGenerated W s) (hrest : diskGenerated (RadSew.shiftW W s) T)
    (hT : (T : ℝ) ≤ 1 / 20) (hmove : ∀ t ≤ T, |W (s + t) - W s| ≤ 1 / 2)
    {ψ : ℝ → ℝ}
    (hψ : ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt ψ
      (Real.cot ((ψ r - W (s + r.toNNReal)) / 2)) (Icc 0 (T : ℝ)) r)
    (hbψ : ∀ r ∈ Icc 0 (T : ℝ), ψ r - W (s + r.toNNReal) ∈ Ioo 0 (2 * π))
    {η d : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) (hd : 2 * η ≤ d)
    (hψ₀ : |ψ 0 - W s - π| < η)
    (hstart : ∀ z ∈ closure D, radialInv W s z ∉ D →
      ∃ x ∈ Ioo (π - η) (π + η), z = cis (x + W s)) :
    ∀ z ∈ closure D, radialInv W (s + T) z ∉ D → z ∈ ball (cis (ψ T)) d := by
  apply preimages_after_angle_control hW hg hrest hstart (δ := π / 2)
    ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩
  intro x hx
  have hx' : |x - π| < η := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨θ, hθ₀, hθ, hbθ⟩ := short_arc_control
    (RadSew.continuous_shiftW hW s) hT (by simpa [RadSew.shiftW] using hmove) (hx'.le.trans hη')
  have hb (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) :
      θ r - W (s + r.toNNReal) ∈ Icc (π / 2) (2 * π - π / 2) := by
    simpa only [RadSew.shiftW, show 2 * π - π / 2 = 3 * π / 2 by ring] using hbθ r hr
  have hb' (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) :
      θ r - W (s + r.toNNReal) ∈ Ioo 0 (2 * π) :=
    ⟨by linarith [(hb r hr).1, Real.pi_pos], by linarith [(hb r hr).2, Real.pi_pos]⟩
  have hdT := angle_distance_nonincreasing hθ hψ hb' hbψ T ⟨T.2, le_rfl⟩
  have hzero : |θ 0 - ψ 0| < d := by
    rw [hθ₀]
    change |x + W (s + 0) - ψ 0| < d
    rw [add_zero, show x + W s - ψ 0 = (x - π) - (ψ 0 - W s - π) by ring]
    exact (abs_sub _ _).trans_lt ((add_lt_add hx' hψ₀).trans_le (by linarith))
  refine ⟨θ, by simpa [RadSew.shiftW] using hθ₀, ?_, hθ, hb⟩
  rw [mem_ball, dist_eq_norm]
  exact (N20_1T.norm_cis_sub_le _ _).trans_lt (hdT.trans_lt hzero)

end IGBlueprint.Lib.N20_1
