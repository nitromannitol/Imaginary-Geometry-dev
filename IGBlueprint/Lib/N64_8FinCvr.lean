import IGBlueprint.Lib.N57_2FinPhi
import IGBlueprint.Lib.N57_2FinOcc
import IGBlueprint.Lib.N57_2FinKap

/-!
# Node 64.8: the cover on the filled lift

`high_fill`: near the target the points of the filled lift have large imaginary part in the coordinate of the logarithm.
`cov_fill`: the cover is continuous on the filled lift, the target included.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N57_2Fin (Kap liftC lc wp wp_wc wc_wp)
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

variable {r : Radial} {u : ℂ}

theorem cis_norm (θ : ℝ) : ‖cis θ‖ = 1 := by unfold cis; exact_mod_cast Complex.norm_exp_ofReal_mul_I θ

theorem lc_height (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (t : ℝ≥0) : ‖r.tip t‖ = Real.exp (-(lc r t).im) := by
  rw [← N57_2Fin.lc_exp hA u h0 t, norm_mul, cis_norm, one_mul, Complex.norm_exp]
  simp

theorem lc_high (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (M : ℝ) : ∃ T, ∀ t, T ≤ t → M < (lc r t).im := by
  have h1 : Tendsto (fun t => ‖r.tip t‖) atTop (𝓝 0) := by simpa using hw.lim.norm
  obtain ⟨T, hT⟩ := (h1.eventually (gt_mem_nhds (Real.exp_pos (-M)))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  have := hT t ht
  rw [lc_height hA h0] at this
  linarith [Real.exp_lt_exp.1 this]

/-- The points of the lift. -/
theorem lift_pts (hw : Whole r) (hA : AllGen r.W) {x : Sph} (hx : x ∈ (liftC r).trace) : x = pt 0 ∨ ∃ t, x = wp (lc r t) := by
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap hw hA
  obtain ⟨τ, hτ, rfl⟩ := hx
  rcases hτ.2.eq_or_lt with h1 | h1
  · exact Or.inl (by rw [h1]; exact N57_2Fin.lift_end hA hw)
  · obtain ⟨t, rfl⟩ := k.surj τ ⟨hτ.1, h1⟩
    exact Or.inr ⟨t, k.run t⟩

/-- **The filled lift is high near the target.** -/
theorem high_fill (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (M : ℝ) :
    ∃ R, ∀ x ∈ coverFill (liftC r).trace, x ≠ pt 0 → R < ‖wc x‖ → M ≤ (wc x).im := by
  obtain ⟨T, hT⟩ := lc_high hw hA h0 (max M 1)
  obtain ⟨R', hR'⟩ := ((isCompact_Icc (a := (0:ℝ≥0)) (b := T)).image (N57_2Fin.lc_cont hA)).isBounded.exists_norm_le
  set R0 := max R' 0
  have hR : ∀ t ≤ T, ‖lc r t‖ ≤ R0 := fun t ht => (hR' _ ⟨t, ⟨bot_le, ht⟩, rfl⟩).trans (le_max_left _ _)
  set L : Set ℂ := {w | w.im < 0}
  set P : Set ℂ := {w | w.im < max M 1} ∩ {w | R0 < w.re}
  set N : Set ℂ := {w | w.im < max M 1} ∩ {w | w.re < -R0}
  have hLc : IsPreconnected L := (convex_halfSpace_im_lt 0).isPreconnected
  have hPc : IsPreconnected P := ((convex_halfSpace_im_lt _).inter (convex_halfSpace_re_gt _)).isPreconnected
  have hNc : IsPreconnected N := ((convex_halfSpace_im_lt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have h1 : (0:ℝ) < max M 1 := lt_max_of_lt_right one_pos
  have hA1 : IsPreconnected (L ∪ P) := hLc.union (⟨R0 + 1, -1⟩ : ℂ) (show (-1:ℝ) < 0 by norm_num)
    ⟨show (-1:ℝ) < max M 1 by linarith, show R0 < R0 + 1 by linarith⟩ hPc
  have hA2 : IsPreconnected (L ∪ P ∪ N) := hA1.union (⟨-(R0 + 1), -1⟩ : ℂ) (Or.inl (show (-1:ℝ) < 0 by norm_num))
    ⟨show (-1:ℝ) < max M 1 by linarith, show -(R0 + 1) < -R0 by linarith⟩ hNc
  have hoff : ∀ w ∈ L ∪ P ∪ N, wp w ∉ (liftC r).trace := fun w hw' ht => by
    rcases lift_pts hw hA ht with e | ⟨t, e⟩
    · exact N57_2Fin.wp_ne w e
    · have e1 : w = lc r t := by rw [← wc_wp w, e, wc_wp]
      have h2 := N57_2Fin.lc_im hA t
      have h3 : lc r t ∈ P ∪ N → False := fun h4 => by
        have h5 : (lc r t).im < max M 1 ∧ R0 < |(lc r t).re| := by
          rcases h4 with h4 | h4
          · exact ⟨h4.1, lt_of_lt_of_le h4.2 (le_abs_self _)⟩
          · exact ⟨h4.1, lt_of_lt_of_le (by linarith [show (lc r t).re < -R0 from h4.2]) (neg_le_abs _)⟩
        rcases le_total t T with h6 | h6
        · exact absurd ((Complex.abs_re_le_norm _).trans (hR t h6)) (not_le.2 h5.2)
        · exact absurd (hT t h6) (not_lt.2 h5.1.le)
      rw [e1] at hw'
      rcases hw' with (h4 | h4) | h4
      · exact absurd h2 (not_le.2 h4)
      · exact h3 (Or.inl h4)
      · exact h3 (Or.inr h4)
  have hnorth : wp (-Complex.I) = north (-1) := by
    unfold wp north
    rw [N59_2Fin.exchange_of_ne (by simp)]
    congr 1
    simp
  refine ⟨R0 + max M 1, fun x hx hx0 hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have hw1 : wc x ∉ L ∪ P ∪ N := fun h2 => hx (by
    have h3 : IsPreconnected (wp '' (L ∪ P ∪ N)) := hA2.image _ (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe).continuousOn
    refine h3.subset_connectedComponentIn ⟨-Complex.I, Or.inl (Or.inl (show (-Complex.I).im < 0 by simp)), hnorth⟩ ?_ ⟨_, h2, wp_wc hx0⟩
    rintro _ ⟨w, hw', rfl⟩; exact hoff w hw')
  have h2 : 0 ≤ (wc x).im := not_lt.1 fun h3 => hw1 (Or.inl (Or.inl h3))
  have h3 : (wc x).im < max M 1 := hlt.trans_le (le_max_left _ _)
  have h4 : |(wc x).re| ≤ R0 := abs_le.2 ⟨not_lt.1 fun h5 => hw1 (Or.inr ⟨h3, h5⟩), not_lt.1 fun h5 => hw1 (Or.inl (Or.inr ⟨h3, h5⟩))⟩
  have h5 := Complex.norm_le_abs_re_add_abs_im (wc x)
  rw [abs_of_nonneg h2] at h5
  linarith

/-- **The cover is continuous on the filled lift.** -/
theorem cov_fill (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) : ContinuousOn (coverDisk u) (coverFill (liftC r).trace) := by
  intro x hx
  by_cases hx0 : x = pt 0
  · subst hx0
    intro N hN
    rw [N57_2Fin.cov_zero] at hN
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (OnePoint.isOpenEmbedding_coe.continuous.continuousAt.preimage_mem_nhds hN)
    obtain ⟨R, hR⟩ := high_fill hw hA h0 (-Real.log (ε / 2))
    have h2 : ∀ᶠ y in 𝓝[≠] (pt 0), R < ‖wc y‖ := N57_2Fin.wc_far.eventually_gt_atTop R
    rw [mem_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 h2), self_mem_nhdsWithin] with y hy hyA
    by_cases h3 : y = pt 0
    · rw [mem_preimage, h3, N57_2Fin.cov_zero]; exact mem_of_mem_nhds hN
    · have h4 := hR y hyA h3 (hy h3)
      rw [mem_preimage, N59_2Fin.coverDisk_ex u h3]
      refine h1 (mem_ball_zero_iff.2 ?_)
      rw [norm_mul, cis_norm, one_mul]
      unfold N59_2Fin.ex
      rw [Complex.norm_exp]
      have h5 : (Complex.I * wc y).re = -(wc y).im := by simp
      rw [h5]
      calc Real.exp (-(wc y).im) ≤ Real.exp (Real.log (ε / 2)) := Real.exp_le_exp.2 (by linarith)
        _ = ε / 2 := Real.exp_log (half_pos hε)
        _ < ε := half_lt_self hε
  · exact (N57_2Fin.cov_cont u hx0).continuousWithinAt

end IGBlueprint.Lib.N64_8Fin
