import IGBlueprint.Lib.N39_2FinPtKoe
import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N21_1DiskLog
import IGBlueprint.Lib.N28_1FinClose

/-!
# A visit near a point makes the conformal radius drop

At the capacity time with `5 e^s = ‖y‖` the point `y` has a preimage `w` in the reciprocal chart with `‖w‖ > 4/29`
(`exists_mark`). If the continuation comes within `δ` of `y`, the conformal radius seen from `w` drops at some time by
the factor `20 δ / ‖y‖` (`hit_drop`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Function
open scoped NNReal

namespace IGBlueprint.Lib.N39_2Fin
open IGBlueprint IGBlueprint.Lib N74_1Ray

variable {K : Set ℂ} {s : ℝ} {f : SphereMap} {y : ℂ}

theorem recip_deriv (hf : reciprocalDisk K s f) : ‖deriv (recip f) 0‖ = Real.exp (-s) := by
  rw [show deriv (recip f) 0 = (Real.exp (-s) : ℂ) from hf.2.2, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem eq_pt_of_recip {z v : ℂ} (hv : v ≠ 0)
    (h : recip f z = v⁻¹) : f (pt z) = pt v := by
  rw [recip_apply, inv_inj] at h
  cases he : f (pt z) using OnePoint.rec with
  | infty => exact absurd (by simpa [he, value] using h.symm) hv
  | coe u =>
    have hu : u = v := by simpa [he, value] using h
    rw [hu]; rfl

/-- **The mark.** -/
theorem exists_mark (hf : reciprocalDisk K s f) (hK : (0 : ℂ) ∈ K) (hy : ‖y‖ = 5 * Real.exp s) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ 4 / 29 < ‖w‖ ∧ f (pt w) = pt y ∧ recip f w = y⁻¹ ∧
      1 / (4 * ‖y‖) ≤ ‖deriv (recip f) w‖ * (1 - ‖w‖ ^ 2) := by
  have hy0 : 0 < ‖y‖ := by rw [hy]; positivity
  have hyn : y ≠ 0 := norm_pos_iff.1 hy0
  have hd : DifferentiableOn ℂ (recip f) (ball 0 1) := differentiableOn_recip hf hK
  have hi : InjOn (recip f) (ball 0 1) := injOn_recip hf hK
  have hq := KoebeAreaBound.ball_subset_image_quarter hd hi
  have he : Real.exp (-s) = 5 / ‖y‖ := by
    rw [hy, Real.exp_neg, eq_div_iff (by positivity)]
    field_simp
  rw [recip_zero hf, recip_deriv hf, he] at hq
  have h1 : y⁻¹ ∈ ball (0 : ℂ) (5 / ‖y‖ / 4) := by
    rw [mem_ball_zero_iff, norm_inv, inv_eq_one_div, div_div, div_lt_div_iff₀ hy0 (by positivity)]
    linarith
  obtain ⟨w, hw, hwy⟩ := hq h1
  have hw1 := mem_ball_zero_iff.1 hw
  refine ⟨w, hw1, ?_, eq_pt_of_recip hyn hwy, hwy, ?_⟩
  · by_contra hn
    have h2 := growth hd hi (recip_zero hf) (not_lt.1 hn)
    rw [hwy, recip_deriv hf, he, norm_inv] at h2
    have h3 : 1 / 5 * (5 / ‖y‖) = ‖y‖⁻¹ := by field_simp
    rw [h3] at h2
    exact lt_irrefl _ h2
  · refine le_crad hd hi hw1 (by positivity) (Subset.trans (fun v hv => ?_) hq)
    rw [hwy, mem_ball, dist_eq_norm] at hv
    rw [mem_ball_zero_iff]
    have h4 : ‖v‖ ≤ ‖v - y⁻¹‖ + ‖y⁻¹‖ := by simpa using norm_add_le (v - y⁻¹) y⁻¹
    have h5 : 5 / ‖y‖ / 4 = 1 / (4 * ‖y‖) + ‖y‖⁻¹ := by field_simp; norm_num
    rw [norm_inv] at h4
    rw [h5]
    linarith

theorem domain_zero (W : Angle) : radialDomain W 0 = D := by
  ext z
  refine ⟨fun h => N20_2.mem_D_of_mem h, fun hz => ⟨fun _ => z, rfl, fun _ _ => hz, fun u hu => ?_⟩⟩
  have h0 : Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ) = {0} := by simp
  rw [h0] at hu ⊢
  rw [mem_singleton_iff.1 hu]
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton

/-- The event of the one-point estimate, for the maps of the driver `W`. -/
def Drop (w : ℂ) (ε : ℝ) (W : Angle) : Prop :=
  ∃ t : ℝ≥0, w ∈ radialDomain W t ∧ (1 - ‖radialMap W t w‖ ^ 2) / ‖deriv (radialMap W t) w‖ ≤ ε * (1 - ‖w‖ ^ 2)

/-- The drop at a time at which the tip is near `y` and the mark is still in the domain. -/
theorem drop_at (hf : reciprocalDisk K s f) (hK : (0 : ℂ) ∈ K) (hyn : y ≠ 0) {W : Angle} (hW : Continuous W) {t : ℝ≥0}
    (hg : diskGenerated W t) (hdom : radialDomain W t = D \ radialTip W '' Icc 0 t) {w : ℂ} (hw1 : ‖w‖ < 1)
    (hwy : recip f w = y⁻¹) (hR : 1 / (4 * ‖y‖) ≤ ‖deriv (recip f) w‖ * (1 - ‖w‖ ^ 2)) {δ : ℝ} (hδ : δ ≤ ‖y‖ / 40) {q : ℂ}
    (hq : ‖q - y‖ < δ) (hqt : f (pt (radialTip W t)) = pt q) (hwt : w ∈ radialDomain W t) :
    (1 - ‖radialMap W t w‖ ^ 2) / ‖deriv (radialMap W t) w‖ ≤ 20 * δ / ‖y‖ * (1 - ‖w‖ ^ 2) := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hyn
  have hδ0 : 0 < δ := (norm_nonneg _).trans_lt hq
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) := (hW.comp continuous_real_toNNReal).continuousOn
  have hd : DifferentiableOn ℂ (recip f) D := differentiableOn_recip hf hK
  have hi : InjOn (recip f) D := injOn_recip hf hK
  let F := recip f
  let h := radialInv W t
  let b := radialMap W t w
  have hbij : BijOn h D (radialDomain W t) := hg.2.2.1
  have hsub : radialDomain W t ⊆ D := fun z hz => N20_2.mem_D_of_mem hz
  have hm : MapsTo h D D := fun z hz => hsub (hbij.mapsTo hz)
  have hbD : b ∈ D := radialMap_mem hwt
  have hhb : h b = w := hg.2.2.2.1.2 hwt
  have hwD : w ∈ D := mem_ball_zero_iff.2 hw1
  have hGd : DifferentiableOn ℂ (F ∘ h) D := hd.comp hg.2.1 hm
  have hGi : InjOn (F ∘ h) D := hi.comp hbij.injOn hm
  have hq1 : 39 / 40 * ‖y‖ ≤ ‖q‖ := by
    have h1 : ‖y‖ ≤ ‖q - y‖ + ‖q‖ := by
      have := norm_sub_le q (q - y)
      rw [sub_sub_cancel] at this
      linarith
    linarith
  have hqn : q ≠ 0 := norm_pos_iff.1 (by linarith)
  have hom : q⁻¹ ∉ (F ∘ h) '' D := by
    rintro ⟨z, hz, hzq⟩
    have h1 : f (pt (h z)) = pt q := eq_pt_of_recip hqn hzq
    rw [← hqt] at h1
    have h2 : h z ∈ D \ radialTip W '' Icc 0 t := hdom ▸ hbij.mapsTo hz
    rcases N28_1Fin.closure_D_cases (RadSew.tip_mem_closure hW hg) with h3 | h3
    · have h4 := hf.1.1.2.2.1.injOn (mem_image_of_mem pt h2.1) (mem_image_of_mem pt h3) h1
      exact h2.2 ⟨t, ⟨zero_le, le_rfl⟩, (OnePoint.coe_injective h4).symm⟩
    · have h5 := ArcNonconstancy.mapsTo_frontier hf.1 (show pt (radialTip W t) ∈ unitCircle from ⟨_, h3, rfl⟩)
      rw [← h1, hf.1.1.2.1.1.frontier_eq] at h5
      exact h5.2 (mem_of_mem_D hf h2.1)
  have h1 := crad_le hGd hGi (mem_ball_zero_iff.1 hbD) hom
  have h2 : HasDerivAt (F ∘ h) (deriv F w * deriv h b) b := by
    have h3 : HasDerivAt F (deriv F w) (h b) := by
      rw [hhb]; exact (hd.differentiableAt (isOpen_ball.mem_nhds hwD)).hasDerivAt
    exact h3.comp b (hg.2.1.differentiableAt (isOpen_ball.mem_nhds hbD)).hasDerivAt
  have h4 : ‖y⁻¹ - q⁻¹‖ ≤ δ / (39 / 40 * ‖y‖ ^ 2) := by
    rw [show y⁻¹ - q⁻¹ = (q - y) / (y * q) by field_simp, norm_div, norm_mul]
    refine div_le_div₀ hδ0.le hq.le (by positivity) ?_
    nlinarith
  rw [h2.deriv, Function.comp_apply, hhb, show F w = y⁻¹ from hwy, norm_mul] at h1
  have hgd := N21_1Pair.radialMap_deriv_inverse hWc hwt
  rw [hgd.deriv, norm_inv, div_inv_eq_mul]
  have hF' : 0 < ‖deriv F w‖ := norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi hwD)
  refine le_of_mul_le_mul_left ?_ hF'
  calc ‖deriv F w‖ * ((1 - ‖b‖ ^ 2) * ‖deriv h b‖) = ‖deriv F w‖ * ‖deriv h b‖ * (1 - ‖b‖ ^ 2) := by ring
    _ ≤ 4 * (δ / (39 / 40 * ‖y‖ ^ 2)) := h1.trans (by linarith)
    _ ≤ 20 * δ / ‖y‖ * (1 / (4 * ‖y‖)) := by
      rw [← mul_div_assoc, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hδ0 (pow_pos hy0 2)]
    _ ≤ 20 * δ / ‖y‖ * (‖deriv F w‖ * (1 - ‖w‖ ^ 2)) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

/-- **A visit makes the conformal radius drop.** -/
theorem hit_drop (hf : reciprocalDisk K s f) (hK : (0 : ℂ) ∈ K) (hyn : y ≠ 0) {W : Angle} (hW : Continuous W)
    (hg : ∀ t, diskGenerated W t) (htc : Continuous (radialTip W))
    (hdom : ∀ t, radialDomain W t = D \ radialTip W '' Icc 0 t) {w : ℂ} (hw1 : ‖w‖ < 1) (hwp : f (pt w) = pt y)
    (hwy : recip f w = y⁻¹) (hR : 1 / (4 * ‖y‖) ≤ ‖deriv (recip f) w‖ * (1 - ‖w‖ ^ 2)) {δ : ℝ} (hδ : δ ≤ ‖y‖ / 40)
    {v : ℝ≥0} (hv : f (pt (radialTip W v)) ∈ pt '' ball y δ) : Drop w (20 * δ / ‖y‖) W := by
  have hwD : w ∈ D := mem_ball_zero_iff.2 hw1
  suffices h : ∃ t, w ∉ radialTip W '' Icc 0 t ∧ f (pt (radialTip W t)) ∈ pt '' ball y δ by
    obtain ⟨t, h1, q, hq, hqt⟩ := h
    have h2 : w ∈ radialDomain W t := by rw [hdom t]; exact ⟨hwD, h1⟩
    rw [mem_ball, dist_eq_norm] at hq
    exact ⟨t, h2, drop_at hf hK hyn hW (hg t) (hdom t) hw1 hwy hR hδ hq hqt.symm h2⟩
  by_cases hin : w ∈ radialTip W '' Icc 0 v
  swap
  · exact ⟨v, hin, hv⟩
  let S : Set ℝ≥0 := {t | radialTip W t = w}
  have hS : IsClosed S := isClosed_eq htc continuous_const
  have hSn : S.Nonempty := let ⟨u, _, hu⟩ := hin; ⟨u, hu⟩
  have hσ : sInf S ∈ S := hS.csInf_mem hSn (OrderBot.bddBelow _)
  have h0 : radialTip W 0 ∉ D := fun h => by
    have h1 := hdom 0
    rw [domain_zero] at h1
    rw [h1] at h
    exact h.2 ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩
  have hσ0 : 0 < sInf S := by
    refine pos_iff_ne_zero.2 fun h => h0 ?_
    rw [h] at hσ
    rw [show radialTip W 0 = w from hσ]
    exact hwD
  have hO : IsOpen (pt '' ball y δ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hδ0 : 0 < δ := by
    obtain ⟨q, hq, -⟩ := hv
    exact dist_nonneg.trans_lt hq
  have hc : ContinuousOn (fun z => f (pt z)) (closure D) :=
    hf.1.2.comp OnePoint.continuous_coe.continuousOn
      (fun z hz => image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩)
  have hc2 : Continuous fun t => f (pt (radialTip W t)) :=
    continuousOn_univ.1 (hc.comp htc.continuousOn fun t _ => RadSew.tip_mem_closure hW (hg t))
  have h1 : ∀ᶠ t in 𝓝 (sInf S), f (pt (radialTip W t)) ∈ pt '' ball y δ := by
    refine hc2.continuousAt.eventually_mem (hO.mem_nhds ?_)
    rw [show radialTip W (sInf S) = w from hσ, hwp]
    exact mem_image_of_mem pt (mem_ball_self hδ0)
  have h2 : ∃ t < sInf S, f (pt (radialTip W t)) ∈ pt '' ball y δ := by
    have hne : Filter.NeBot (nhdsWithin (sInf S) (Iio (sInf S))) := nhdsLT_neBot_of_exists_lt ⟨0, hσ0⟩
    have h5 : ∀ᶠ t in nhdsWithin (sInf S) (Iio (sInf S)), f (pt (radialTip W t)) ∈ pt '' ball y δ ∧ t < sInf S :=
      (h1.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Iio (sInf S)))
    obtain ⟨t, h3, h4⟩ := h5.exists
    exact ⟨t, h4, h3⟩
  obtain ⟨t, ht, h3⟩ := h2
  refine ⟨t, ?_, h3⟩
  rintro ⟨u, hu, huw⟩
  exact absurd (csInf_le (OrderBot.bddBelow S) (show u ∈ S from huw)) (not_le.2 (hu.2.trans_lt ht))

end IGBlueprint.Lib.N39_2Fin
