import IGBlueprint.Lib.ArcFlow
import IGBlueprint.Lib.RadSew
import IGBlueprint.Lib.N24_1FinWinB
import IGBlueprint.Lib.N20_2ColC

/-!
# Node 36.2, steps `GapStep` and `PoleStep`: survival near a boundary point

`survive`: if the flow of a boundary point is off the driver up to the time `T`, then the points of the disk near this boundary
point are in the domain at the time `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric ODE
open scoped NNReal Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib

theorem cis_cont {W : Angle} (hW : Continuous W) : Continuous fun u : ℝ => cis (-W u.toNNReal) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hW.comp continuous_real_toNNReal).neg).mul continuous_const)

/-- **Survival for a short time**, for all drivers. -/
theorem survive_short {r₀ : ℝ} (h0 : 0 ≤ r₀) (h1 : r₀ < 1) : ∃ τ > (0 : ℝ), ∀ W : Angle, Continuous W → ∀ z : ℂ, ‖z‖ ≤ r₀ →
    ∀ r : ℝ≥0, (r : ℝ) ≤ τ → z ∈ radialDomain W r := by
  set a : ℝ := (1 - r₀)/2 with ha
  have a0 : 0 < a := by linarith
  refine ⟨a / (2/a), by positivity, fun W hW z hz r hr => ?_⟩
  have hb : ∀ y ∈ closedBall z a, ‖y‖ ≤ 1 - a := fun y hy => by
    have := norm_le_norm_add_norm_sub z y
    rw [← dist_eq_norm, dist_comm] at this
    have h2 := mem_closedBall.1 hy
    linarith
  have hk : ∀ (u : ℝ), ∀ y ∈ closedBall z a, a ≤ ‖1 - y * cis (-W u.toNNReal)‖ := fun u y hy => by
    have h2 := norm_sub_norm_le (1:ℂ) (y * cis (-W u.toNNReal))
    rw [norm_mul, norm_cis, mul_one, norm_one] at h2
    linarith [hb y hy]
  have hr0 : (0:ℝ) ≤ r := r.2
  have hPL : IsPicardLindelof (radField W) (tmin := 0) (tmax := r) ⟨0, le_rfl, hr0⟩ z ⟨a, a0.le⟩ 0 ⟨2/a, by positivity⟩
      (Real.toNNReal (1 + 2 / (a * a))) :=
    { lipschitzOnWith := fun u _ => (radQ_field_lipschitz_far (cis (-W u.toNNReal)) a0).mono fun y hy => hk u y hy
      continuousOn := fun y hy => by
        refine continuousOn_const.mul ?_
        have hc := cis_cont hW
        refine radQ_comp_continuousOn (b := fun _ => y) continuousOn_const hc.continuousOn fun u _ h => ?_
        have := hk u y hy
        rw [h, sub_self, norm_zero] at this
        linarith
      norm_le := fun u _ y hy => by
        have h2 := hk u y hy
        have h3 := hb y hy
        show ‖y * ((1 + y * cis (-W u.toNNReal)) / (1 - y * cis (-W u.toNNReal)))‖ ≤ 2/a
        rw [norm_mul, norm_div, mul_div_assoc']
        refine div_le_div₀ (by norm_num) ?_ a0 h2
        have h4 : ‖1 + y * cis (-W u.toNNReal)‖ ≤ 2 := (norm_add_le _ _).trans (by
          rw [norm_mul, norm_cis, mul_one, norm_one]; linarith)
        nlinarith [norm_nonneg y, norm_nonneg (1 + y * cis (-W u.toNNReal))]
      mul_max_le := by
        show 2/a * max ((r:ℝ) - 0) (0 - 0) ≤ a - 0
        rw [sub_zero, sub_zero, sub_zero, max_eq_left hr0]
        calc 2/a * (r:ℝ) ≤ 2/a * (a / (2/a)) := by gcongr
          _ = a := by field_simp }
  obtain ⟨y, y0, hy, hd⟩ := pl_exists_mem hPL (mem_closedBall_self le_rfl)
  exact ⟨y, y0, fun u _ => mem_ball_zero_iff.2 (by linarith [hb _ (hy u)]), hd⟩

variable {W : Angle} {T : ℝ≥0} {z : ℂ}

/-- **The distance to the circle decreases at most exponentially** off the driver. -/
theorem norm_bound {κ : ℝ} (hκ : 0 < κ) {t : ℝ≥0} (hz : z ∈ radialDomain W t)
    (h : ∀ u ∈ Icc (0:ℝ) t, κ ≤ ‖1 - radialMap W u.toNNReal z * cis (-W u.toNNReal)‖) :
    (1 - ‖z‖^2) * Real.exp (-(2/κ^2) * t) ≤ 1 - ‖radialMap W t z‖^2 := by
  set y : ℝ → ℂ := fun u => radialMap W u.toNNReal z with hy
  have hd : ∀ u ∈ Icc (0:ℝ) t, HasDerivWithinAt y (radField W u (y u)) (Icc 0 t) u := fun u hu =>
    N24_1Fin.hasDerivWithinAt_radialMap hz hu
  have hD : ∀ u ∈ Icc (0:ℝ) t, ‖y u‖ < 1 := fun u hu => mem_ball_zero_iff.1 (radialMap_mem (N24_1Fin.dom_of_le hz hu))
  set C : ℝ := 2/κ^2 with hC
  set f : ℝ → ℝ := fun u => (1 - ‖y u‖^2) * Real.exp (C * u) with hf
  have hfd : ∀ u ∈ Icc (0:ℝ) t, HasDerivWithinAt f (-(2 * inner ℝ (y u) (radField W u (y u))) * Real.exp (C * u) +
      (1 - ‖y u‖^2) * (Real.exp (C * u) * (C * 1))) (Icc 0 t) u := fun u hu =>
    ((hd u hu).norm_sq.const_sub 1).mul ((((hasDerivAt_id u).const_mul C).exp).hasDerivWithinAt)
  have hm : MonotoneOn f (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun u hu => (hfd u hu).continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun u hu => ((hfd u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      have hu' := Ioo_subset_Icc_self hu
      rw [((hfd u hu').hasDerivAt (Icc_mem_nhds hu.1 hu.2)).deriv]
      have h1 : inner ℝ (y u) (radField W u (y u)) = ‖y u‖^2 * (radQ (y u * cis (-W u.toNNReal))).re := by
        rw [Complex.inner]
        unfold radField
        rw [show y u * radQ (y u * cis (-W u.toNNReal)) * (starRingEnd ℂ) (y u) =
          ((‖y u‖^2 : ℝ) : ℂ) * radQ (y u * cis (-W u.toNNReal)) by
            rw [mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq], Complex.re_ofReal_mul]
      have h2 : (radQ (y u * cis (-W u.toNNReal))).re ≤ (1 - ‖y u‖^2) / κ^2 := by
        rw [N20_2.re_radQ, norm_mul, norm_cis, mul_one]
        have h3 := h u hu'
        have h4 := hD u hu'
        have h5 : 0 ≤ 1 - ‖y u‖^2 := by nlinarith [norm_nonneg (y u)]
        gcongr
      have h4 := hD u hu'
      have h5 : 0 ≤ 1 - ‖y u‖^2 := by nlinarith [norm_nonneg (y u)]
      have h6 : ‖y u‖^2 * (radQ (y u * cis (-W u.toNNReal))).re ≤ (1 - ‖y u‖^2) / κ^2 := by
        have h7 : 0 ≤ (1 - ‖y u‖^2) / κ^2 := by positivity
        have h8 : ‖y u‖^2 ≤ 1 := by linarith
        have h9 := sq_nonneg ‖y u‖
        nlinarith
      rw [h1]
      have h7 := (Real.exp_pos (C * u)).le
      have h8 : -(2 * (‖y u‖^2 * (radQ (y u * cis (-W u.toNNReal))).re)) * Real.exp (C * u) +
          (1 - ‖y u‖^2) * (Real.exp (C * u) * (C * 1)) =
          Real.exp (C * u) * (2 * ((1 - ‖y u‖^2) / κ^2 - ‖y u‖^2 * (radQ (y u * cis (-W u.toNNReal))).re)) := by
        rw [hC]; ring
      rw [h8]
      exact mul_nonneg h7 (by linarith)
  have h1 := hm (left_mem_Icc.2 t.2) (right_mem_Icc.2 t.2) t.2
  have h2 : y 0 = z := by
    obtain ⟨y', h'⟩ := hz
    show radialMap W (0:ℝ).toNNReal z = z
    rw [N21_3.radialMap_toNNReal h' (left_mem_Icc.2 t.2)]
    exact h'.1
  have h3 : f 0 = 1 - ‖z‖^2 := by show (1 - ‖y 0‖^2) * Real.exp (C * 0) = _; rw [h2, mul_zero, Real.exp_zero, mul_one]
  have h4 : f t = (1 - ‖radialMap W t z‖^2) * Real.exp (C * t) := by
    show (1 - ‖radialMap W (t:ℝ).toNNReal z‖^2) * _ = _; rw [Real.toNNReal_coe]
  rw [h3, h4] at h1
  calc (1 - ‖z‖^2) * Real.exp (-C * t) ≤ (1 - ‖radialMap W t z‖^2) * Real.exp (C * t) * Real.exp (-C * t) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; simp

/-- **Survival near a boundary point** whose flow is off the driver. -/
theorem survive (hW : Continuous W) {b : ℝ → ℂ} (hb : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt b (radField W u (b u)) (Icc 0 T) u)
    (hb1 : ∀ u ∈ Icc (0 : ℝ) T, b u * cis (-W u.toNNReal) ≠ 1) :
    ∃ δ > 0, ∀ z ∈ D, dist z (b 0) < δ → z ∈ radialDomain W T := by
  have hT : (0:ℝ) ≤ T := T.2
  have hbc : ContinuousOn b (Icc 0 (T:ℝ)) := fun u hu => (hb u hu).continuousWithinAt
  have hc := cis_cont hW
  obtain ⟨κ, hκ, hκb⟩ : ∃ κ > 0, ∀ u ∈ Icc (0:ℝ) T, κ ≤ ‖1 - b u * cis (-W u.toNNReal)‖ := by
    obtain ⟨u₀, h1, h2⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT)
      ((continuousOn_const.sub (hbc.mul hc.continuousOn)).norm : ContinuousOn (fun u => ‖1 - b u * cis (-W u.toNNReal)‖) _)
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hb1 u₀ h1).symm), fun u hu => h2 hu⟩
  set K : ℝ≥0 := Real.toNNReal (1 + 2 / ((κ/2) * (κ/2))) with hK
  refine ⟨κ/2 * Real.exp (-(K * T)), by positivity, fun z hz hzb => ?_⟩
  have hsep : ∀ t : ℝ≥0, t ≤ T → z ∈ radialDomain W t → ∀ u ∈ Icc (0:ℝ) t,
      κ/2 ≤ ‖1 - radialMap W u.toNNReal z * cis (-W u.toNNReal)‖ := by
    intro t ht hzt
    have htT : (t:ℝ) ≤ T := ht
    have hS : ∀ u ∈ Icc (0:ℝ) t, dist (radialMap W u.toNNReal z) (b u) < κ/2 →
        κ/2 ≤ ‖1 - radialMap W u.toNNReal z * cis (-W u.toNNReal)‖ := fun u hu h => by
      have h1 := hκb u ⟨hu.1, hu.2.trans htT⟩
      have h2 : ‖1 - b u * cis (-W u.toNNReal)‖ ≤ ‖1 - radialMap W u.toNNReal z * cis (-W u.toNNReal)‖ + dist (radialMap W u.toNNReal z) (b u) := by
        have h3 : 1 - b u * cis (-W u.toNNReal) = (1 - radialMap W u.toNNReal z * cis (-W u.toNNReal)) +
          (radialMap W u.toNNReal z - b u) * cis (-W u.toNNReal) := by ring
        rw [h3]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_cis, mul_one, dist_eq_norm]
      linarith
    have h00 : radialMap W (0:ℝ).toNNReal z = z := by
      obtain ⟨y', h'⟩ := hzt
      rw [N21_3.radialMap_toNNReal h' (left_mem_Icc.2 t.2)]; exact h'.1
    have h0 : dist (radialMap W (0:ℝ).toNNReal z) (b 0) * Real.exp (K * t) < κ/2 := by
      rw [h00]
      calc dist z (b 0) * Real.exp (K * t) < κ/2 * Real.exp (-(K * T)) * Real.exp (K * t) := by gcongr
        _ ≤ κ/2 * Real.exp (-(K * T)) * Real.exp (K * T) := by gcongr
        _ = κ/2 := by rw [mul_assoc, ← Real.exp_add]; simp
    have key := gronwall_exit (v := radField W) (S := fun u => {ζ | κ/2 ≤ ‖1 - ζ * cis (-W u.toNNReal)‖})
      (f := fun u : ℝ => radialMap W u.toNNReal z) (g := b) (T := t)
      (fun u _ => radQ_field_lipschitz_far (cis (-W u.toNNReal)) (half_pos hκ))
      (fun u hu => N24_1Fin.hasDerivWithinAt_radialMap hzt hu)
      (fun u hu => (hb u ⟨hu.1, hu.2.trans htT⟩).mono (Icc_subset_Icc_right htT))
      (fun u hu => by show κ/2 ≤ _; linarith [hκb u ⟨hu.1, hu.2.trans htT⟩]) hS h0
    exact fun u hu => hS u hu ((key u hu).trans_lt h0)
  -- the uniform distance to the circle
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hz2 : 0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  set m : ℝ := (1 - ‖z‖^2) * Real.exp (-(2/(κ/2)^2) * T) with hm
  have m0 : 0 < m := by positivity
  have m1 : m ≤ 1 := by
    have : Real.exp (-(2/(κ/2)^2) * T) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ 2/(κ/2)^2 * (T:ℝ) := by positivity
      linarith)
    nlinarith [sq_nonneg ‖z‖, Real.exp_pos (-(2/(κ/2)^2) * T)]
  have hr : ∀ t : ℝ≥0, t ≤ T → z ∈ radialDomain W t → ‖radialMap W t z‖ ≤ Real.sqrt (1 - m) := fun t ht hzt => by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := norm_bound (half_pos hκ) hzt (hsep t ht hzt)
    have h2 : m ≤ (1 - ‖z‖^2) * Real.exp (-(2/(κ/2)^2) * t) := by
      rw [hm]
      have ht' : (t:ℝ) ≤ T := ht
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hz2.le
      have : 0 ≤ 2/(κ/2)^2 := by positivity
      nlinarith
    linarith
  obtain ⟨τ, hτ, hs⟩ := survive_short (Real.sqrt_nonneg (1 - m)) (by
    rw [Real.sqrt_lt' one_pos]; linarith)
  have hstep : ∀ n : ℕ, z ∈ radialDomain W (min (n * τ.toNNReal) T) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨τ', hτ', h1⟩ := survive_short (norm_nonneg z) hz1
      rw [Nat.cast_zero, zero_mul, min_eq_left zero_le]
      exact h1 W hW z le_rfl 0 hτ'.le
    | succ n ih =>
      set t := min (n * τ.toNNReal) T with ht
      set t' := min ((n+1 : ℕ) * τ.toNNReal) T with ht'
      have h1 : t ≤ t' := min_le_min_right _ (by push_cast; gcongr; simp)
      have h2 : t' ≤ t + τ.toNNReal := by
        rcases le_total (n * τ.toNNReal) T with h | h
        · rw [ht, min_eq_left h]
          refine (min_le_left _ _).trans_eq ?_
          push_cast; rw [add_mul, one_mul]
        · rw [ht, min_eq_right h]
          exact (min_le_right _ _).trans le_self_add
      have h3 : t + (t' - t) = t' := add_tsub_cancel_of_le h1
      rw [← h3]
      refine RadSew.mem_radialDomain_add_iff.2 ⟨ih, hs _ (hW.comp (by fun_prop)) _ (hr t (min_le_right _ _) ih) _ ?_⟩
      have h4 : t' - t ≤ τ.toNNReal := tsub_le_iff_left.2 h2
      exact (NNReal.coe_le_coe.2 h4).trans_eq (Real.coe_toNNReal _ hτ.le)
  obtain ⟨n, hn⟩ := exists_nat_ge (T / τ.toNNReal)
  have h1 : T ≤ n * τ.toNNReal := (div_le_iff₀ (Real.toNNReal_pos.2 hτ)).1 hn
  have h2 := hstep n
  rwa [min_eq_right h1] at h2

end IGBlueprint.Lib.N36_2Fin
