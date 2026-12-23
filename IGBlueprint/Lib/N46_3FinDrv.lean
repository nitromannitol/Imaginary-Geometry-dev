import IGBlueprint.Lib.N46_3FinCht
import IGBlueprint.Lib.N46_3FinJnt

/-!
# Node 46.3: the driver is read from the charts

`inv_slope`: the right derivative at time zero of the inverse radial flow. `drv_lim`: the difference quotients of the chart in the time at
the point `1/2` have a limit from which the driver is read; `drv_val`: its lift is read from the logarithm of the chart at that point of the
circle and the lift of the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib InwardLift
open IGBlueprint.Lib.N45_1Fin (drives_pre chart lg bd)
open IGBlueprint.Lib.N34_5Fin (chart_val chart_diff chart_inj)

variable {W : Angle} {z : ℂ}

theorem one_sub_le {u ζ : ℂ} (hu : ‖u‖ = 1) : 1 - ‖ζ‖ ≤ ‖1 - ζ * u‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (ζ * u)
  rwa [norm_one, norm_mul, hu, mul_one] at h

theorem fld_bound {r : ℝ} {ζ : ℂ} (h : ‖ζ‖ ≤ ‖z‖) (hz : z ∈ D) : ‖radField W r ζ‖ ≤ 2 / (1 - ‖z‖) := by
  have hz1 := mem_ball_zero_iff.1 hz
  have hu := norm_cis (-W r.toNNReal)
  have h1 := one_sub_le (ζ := ζ) hu
  have h2 : 0 < 1 - ‖z‖ := by linarith
  unfold radField radQ
  rw [norm_mul, norm_div]
  have h3 : ‖1 + ζ * cis (-W r.toNNReal)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, hu]; linarith
  have h4 : ‖1 + ζ * cis (-W r.toNNReal)‖ / ‖1 - ζ * cis (-W r.toNNReal)‖ ≤ 2 / (1 - ‖z‖) :=
    div_le_div₀ (by norm_num) h3 h2 (by linarith)
  calc ‖ζ‖ * _ ≤ 1 * (2 / (1 - ‖z‖)) := mul_le_mul (by linarith) h4 (by positivity) zero_le_one
    _ = _ := one_mul _

/-- **The right derivative of the inverse flow at time zero.** -/
theorem inv_slope (hW : Continuous W) (hz : z ∈ D) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ t : ℝ≥0, (t : ℝ) < δ →
    ‖z - radialInv W t z - (t : ℝ) • radField W 0 z‖ ≤ ε * t := by
  have hz1 := mem_ball_zero_iff.1 hz
  have hW' : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  set c := cis (-W 0) with hc
  have hc1 : ‖c‖ = 1 := norm_cis _
  have hcont : ContinuousAt (fun q : ℂ × ℂ => q.2 * radQ (q.2 * q.1)) (c, z) := by
    unfold radQ
    have h1 : (1 : ℂ) - z * c ≠ 0 := norm_pos_iff.1 (by linarith [one_sub_le (ζ := z) hc1])
    exact continuousAt_snd.mul ((continuousAt_const.add (continuousAt_snd.mul continuousAt_fst)).div
      (continuousAt_const.sub (continuousAt_snd.mul continuousAt_fst)) h1)
  obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.1 hcont ε hε
  have hu : Continuous fun r : ℝ => cis (-W r.toNNReal)  :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hW'.neg).mul continuous_const)
  obtain ⟨δ₁, hδ₁, h2⟩ := Metric.continuousAt_iff.1 (hu.continuousAt (x := (0 : ℝ))) η hη
  set M := 2 / (1 - ‖z‖) with hM
  have hM0 : 0 < M := div_pos two_pos (by linarith)
  refine ⟨min δ₁ (η / M), lt_min hδ₁ (div_pos hη hM0), fun t ht => ?_⟩
  obtain ⟨y, hyT, hy⟩ := backward_exists (T := t) hW'.continuousOn hz
  have h0 : (0 : ℝ) ∈ Icc 0 (t : ℝ) := ⟨le_rfl, t.2⟩
  have hT : (t : ℝ) ∈ Icc 0 (t : ℝ) := ⟨t.2, le_rfl⟩
  have hinv : radialInv W t z = y 0 := radialInv_eq_of_solOn hW'.continuousOn hz hy hyT
  have hn : ∀ r ∈ Icc 0 (t : ℝ), ‖y r‖ ≤ ‖z‖ := fun r hr => hyT ▸ hy.norm_mono hr hT hr.2
  have hd : ∀ r ∈ Icc 0 (t : ℝ), ‖y r - z‖ < η := fun r hr => by
    have h3 := (convex_Icc 0 (t : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x hx => (hy x hx).2)
      (fun x hx => fld_bound (W := W) (r := x) (hn x hx) hz) hT hr
    rw [hyT, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [hr.2])] at h3
    have h4 : (t : ℝ) < η / M := ht.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hM0] at h4
    refine h3.trans_lt (lt_of_le_of_lt ?_ h4)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [hr.1]) hM0.le
  have h5 := (convex_Icc 0 (t : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => y r - r • radField W 0 z)
    (f' := fun r => radField W r (y r) - radField W 0 z) (C := ε)
    (fun x hx => (hy x hx).2.sub (by simpa using ((hasDerivAt_id x).smul_const (radField W 0 z)).hasDerivWithinAt)) (fun x hx => ?_) h0 hT
  · rw [hinv]
    simp only [hyT, zero_smul, sub_zero, Real.norm_eq_abs] at h5
    rw [abs_of_nonneg (NNReal.coe_nonneg t)] at h5
    rw [sub_right_comm]; exact h5
  · have h6 : dist (cis (-W x.toNNReal), y x) (c, z) < η := by
      rw [Prod.dist_eq]
      refine max_lt ?_ (by rw [dist_eq_norm]; exact hd x hx)
      have := h2 (x := x) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2.trans_lt (ht.trans_le (min_le_left _ _)))
      simpa [hc] using this
    have h7 := h1 h6
    rw [dist_eq_norm] at h7
    have e : radField W 0 z = z * radQ (z * c) := by unfold radField; rw [Real.toNNReal_zero]
    rw [e]; exact h7.le

theorem half_D : (1/2 : ℂ) ∈ D := mem_ball_zero_iff.2 (by norm_num)

variable {d : InwardLift} {w : ℝ → ℝ} {s : ℝ}

/-- The increments of the time. -/
def inc (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

theorem inc_pos (n : ℕ) : (0 : ℝ) < inc n := by unfold inc; positivity

theorem inc_lim : Tendsto (fun n => (inc n : ℝ)) atTop (𝓝 0) := by
  unfold inc
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- **The quotients of the chart in the time.** -/
theorem drv_lim (hw : d.drives w) (hz : z ∈ D) : Tendsto (fun n => ((inc n : ℝ) : ℂ)⁻¹ * (localCoord (d.f (s + inc n)) z - localCoord (d.f s) z)) atTop
    (𝓝 (deriv (localCoord (d.f s)) z * -(z * radQ (z * cis (-w s))))) := by
  have hp := drives_pre hw
  have hc := (hp.allGen s).cont
  have hC := chart hw.1 s
  have e : ∀ t : ℝ≥0, localCoord (d.f (s + t)) z = localCoord (d.f s) (radialInv (N45_1Fin.drv w s) t z) := fun t =>
    congrArg value (hp.read s t z (subset_closure hz))
  have hF : HasDerivAt (localCoord (d.f s)) (deriv (localCoord (d.f s)) z) z :=
    ((chart_diff hC.norm).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h1 : Tendsto (fun n => ((inc n : ℝ) : ℂ)⁻¹ * (radialInv (N45_1Fin.drv w s) (inc n) z - z)) atTop (𝓝 (-(z * radQ (z * cis (-w s))))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, h2⟩ := inv_slope hc hz (half_pos hε)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 inc_lim) δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hp0 := inc_pos n
    have h3 := h2 (inc n) (by have := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_pos hp0] at this)
    have e0 : radField (N45_1Fin.drv w s) 0 z = z * radQ (z * cis (-w s)) := by
      unfold radField N45_1Fin.drv; simp
    rw [e0] at h3
    have h4 : ((inc n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    rw [dist_eq_norm, show ((inc n : ℝ) : ℂ)⁻¹ * (radialInv (N45_1Fin.drv w s) (inc n) z - z) - -(z * radQ (z * cis (-w s))) =
      -(((inc n : ℝ) : ℂ)⁻¹ * (z - radialInv (N45_1Fin.drv w s) (inc n) z - (inc n : ℝ) • (z * radQ (z * cis (-w s))))) by
        rw [Complex.real_smul]; field_simp; ring, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]
    calc _ ≤ (inc n : ℝ)⁻¹ * (ε / 2 * inc n) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have h0 : Tendsto (fun n => radialInv (N45_1Fin.drv w s) (inc n) z - z) atTop (𝓝 0) := by
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp inc_lim).mul h1
    rw [Complex.ofReal_zero, zero_mul] at h2
    refine h2.congr fun n => ?_
    have h4 : ((inc n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inc_pos n).ne'
    show ((inc n : ℝ) : ℂ) * (((inc n : ℝ) : ℂ)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ h4]
  have h5 := (hF.hasFDerivAt.hasFDerivWithinAt (s := univ)).lim h0 (Eventually.of_forall fun _ => mem_univ _) (by simpa only [smul_eq_mul] using h1)
  refine (h5.congr fun n => ?_).trans_eq ?_
  · rw [e, add_sub_cancel, smul_eq_mul]
  · congr 1; simp [mul_comm]

/-- The point of the circle from the limit. -/
def cre (F' G : ℂ) : ℂ := let q := -2 * (G / F'); 2 * ((q - 1) / (q + 1))

theorem cre_eq {F' u : ℂ} (hF : F' ≠ 0) (hu : ‖u‖ = 1) : cre F' (F' * -((1/2 : ℂ) * radQ ((1/2 : ℂ) * u))) = u := by
  have h1 : (1 : ℂ) - 1/2 * u ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (one_sub_le (ζ := (1/2 : ℂ)) hu))
  have h2 : (2 : ℂ) - u ≠ 0 := fun h => h1 (by linear_combination h / 2)
  unfold cre radQ
  have e : -2 * (F' * -((1/2 : ℂ) * ((1 + 1/2 * u) / (1 - 1/2 * u))) / F') = (2 + u) / (2 - u) := by field_simp
  simp only [e]
  rw [div_sub_one h2, div_add_one h2, div_div_div_cancel_right₀ h2]
  ring_nf

/-- **The driver.** The value `u` is the point of the circle, `l` the limit of the logarithm there. -/
theorem drv_val (hw : d.drives w) : (Tendsto (fun n : ℕ => lg (d.f s) s ((1 - (inc n / 2 : ℝ) : ℝ) * cis (w s))) atTop
    (𝓝 (bd (d.f s) s (cis (w s))))) ∧ w s = (d.liftAt s - bd (d.f s) s (cis (w s))).im := by
  have hC := chart hw.1 s
  obtain ⟨h1, h2, -, -⟩ := hw.2.2 s
  have hcl : cis (w s) ∈ closure D := N45_1Fin.mem_cl_D.2 (norm_cis _).le
  have hp : d.f s (pt (cis (w s))) ≠ pole := by
    rw [show d.f s (pt (cis (w s))) = d.f s (cpt (w s)) from rfl, h1]; exact OnePoint.coe_ne_infty _
  refine ⟨((hC.bd_spec hcl hp).1).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩), ?_⟩
  · have h3 : Tendsto (fun n : ℕ => (((1 - (inc n / 2 : ℝ) : ℝ) : ℂ)) * cis (w s)) atTop (𝓝 (((1 - 0 / 2 : ℝ) : ℂ) * cis (w s))) :=
      ((Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub (inc_lim.div_const 2))).mul_const _
    simpa using h3
  · refine mem_ball_zero_iff.2 ?_
    have h3 := inc_pos n
    have h4 : (inc n : ℝ) ≤ 1 := by
      unfold inc; push_cast; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  · rw [← h2]
    show _ = ((w s : ℂ) * Complex.I + bd (d.f s) s (cis (w s)) - bd (d.f s) s (cis (w s))).im
    simp

end IGBlueprint.Lib.N46_3Fin
