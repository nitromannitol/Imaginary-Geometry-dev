import IGBlueprint.Lib.ArcFlow
import IGBlueprint.Lib.N21_1DiskLogFlow

/-!
# Node 79.1, second line: trajectories which end near a boundary point

`flow_near`: the interior trajectories of the radial equation which end near the end of a trajectory `b` off the driver stay near `b` on the whole time interval.
`flow_lim`: integrals along them converge. `real_lim`: along the cotangent flow of a real angle the two logarithms of the radial chart have the limit `i (Θ T - Θ 0)` in the
imaginary part.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fbi

open IGBlueprint IGBlueprint.Lib

variable {W : Angle} {T : ℝ≥0}

/-- Closeness on the whole interval (the first half of `tracking`). -/
theorem flow_near (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {b : ℝ → ℂ} (hb : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt b (radField W u (b u)) (Icc 0 T) u)
    (hb1 : ∀ u ∈ Icc (0 : ℝ) T, b u * cis (-W u.toNNReal) ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[D] (b T), ∀ u ∈ Icc (0 : ℝ) T, ‖traj W T z u - b u‖ < ε := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hc := cis_continuousOn hW
  have hbc : ContinuousOn b (Icc 0 (T : ℝ)) := fun u hu => (hb u hu).continuousWithinAt
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (⟨0, ⟨le_rfl, hT⟩⟩ : (Icc (0 : ℝ) T).Nonempty)
    (continuousOn_const.sub (hbc.mul hc)).norm
  obtain ⟨m, hme⟩ : ∃ m : ℝ, m = ‖1 - b u₀ * cis (-W u₀.toNNReal)‖ := ⟨_, rfl⟩
  have hm_le : ∀ u ∈ Icc (0 : ℝ) T, m ≤ ‖1 - b u * cis (-W u.toNNReal)‖ := by
    intro u hu
    rw [hme]
    exact hmin hu
  have hm : 0 < m := by
    rw [hme]
    exact norm_pos_iff.2 (sub_ne_zero.2 (hb1 u₀ hu₀).symm)
  obtain ⟨κ, hκe⟩ : ∃ κ : ℝ, κ = m / 2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκe]; linarith
  obtain ⟨K, hKe⟩ : ∃ K : ℝ≥0, K = Real.toNNReal (1 + 2 / (κ * κ)) := ⟨_, rfl⟩
  have hmaps : MapsTo (fun r : ℝ => (T : ℝ) - r) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) :=
    fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hrevb : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun r => b ((T : ℝ) - r))
      (revField W T r (b ((T : ℝ) - r))) (Icc 0 T) r := by
    intro r hr
    have hh : HasDerivWithinAt (fun r : ℝ => (T : ℝ) - r) (-1) (Icc 0 (T : ℝ)) r :=
      ((hasDerivAt_id r).const_sub (T : ℝ)).hasDerivWithinAt
    exact ((hb _ (hmaps hr)).scomp r hh hmaps).congr_deriv (neg_one_smul ℝ _)
  have hball : ball (b T) (min κ ε / Real.exp (K * T)) ∈ 𝓝 (b T) :=
    ball_mem_nhds _ (div_pos (lt_min hκ hε) (Real.exp_pos _))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with z hz hzb
  have hzs : ‖z - b T‖ * Real.exp (K * T) < min κ ε := by
    rw [mem_ball, dist_eq_norm] at hzb
    exact (lt_div_iff₀ (Real.exp_pos _)).1 hzb
  obtain ⟨hyT, hy⟩ := traj_spec hW hz
  set y := traj W T z with hyd
  have hgS : ∀ r ∈ Icc (0 : ℝ) T,
      b ((T : ℝ) - r) ∈ {ζ | κ ≤ ‖1 - ζ * cis (-W ((T : ℝ) - r).toNNReal)‖} := by
    intro r hr
    show κ ≤ _
    have := hm_le _ (hmaps hr)
    linarith
  have hfS : ∀ r ∈ Icc (0 : ℝ) T, dist (y ((T : ℝ) - r)) (b ((T : ℝ) - r)) < κ →
      y ((T : ℝ) - r) ∈ {ζ | κ ≤ ‖1 - ζ * cis (-W ((T : ℝ) - r).toNNReal)‖} := by
    intro r hr hd
    show κ ≤ _
    have h1 := hm_le _ (hmaps hr)
    have h2 := norm_sub_norm_le (1 - b ((T : ℝ) - r) * cis (-W ((T : ℝ) - r).toNNReal))
      ((y ((T : ℝ) - r) - b ((T : ℝ) - r)) * cis (-W ((T : ℝ) - r).toNNReal))
    rw [norm_mul, norm_cis, mul_one] at h2
    rw [dist_eq_norm] at hd
    have e : 1 - b ((T : ℝ) - r) * cis (-W ((T : ℝ) - r).toNNReal) -
        (y ((T : ℝ) - r) - b ((T : ℝ) - r)) * cis (-W ((T : ℝ) - r).toNNReal) =
        1 - y ((T : ℝ) - r) * cis (-W ((T : ℝ) - r).toNNReal) := by ring
    rw [e] at h2
    linarith
  have h0 : dist (y ((T : ℝ) - 0)) (b ((T : ℝ) - 0)) * Real.exp (K * T) < κ := by
    rw [sub_zero, hyT, dist_eq_norm]
    exact hzs.trans_le (min_le_left _ _)
  have gx := gronwall_exit (v := revField W T)
    (S := fun r => {ζ | κ ≤ ‖1 - ζ * cis (-W ((T : ℝ) - r).toNNReal)‖}) (K := K) (ε := κ)
    (fun r _ => by rw [hKe]; exact revField_lipschitz_far W T r hκ)
    (solOn_rev hy) hrevb hgS hfS h0
  rw [sub_zero, hyT, dist_eq_norm] at gx
  intro u hu
  have := gx ((T : ℝ) - u) (hmaps hu)
  rw [sub_sub_cancel, dist_eq_norm] at this
  exact this.trans_lt (hzs.trans_le (min_le_right _ _))

/-- Integrals along the trajectories converge. -/
theorem flow_lim (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {b : ℝ → ℂ} (hb : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt b (radField W u (b u)) (Icc 0 T) u)
    (hb1 : ∀ u ∈ Icc (0 : ℝ) T, b u * cis (-W u.toNNReal) ≠ 1) {f : ℂ → ℂ} (hf : ∀ x ≠ 1, ContinuousAt f x) :
    Tendsto (fun z => ∫ u in (0 : ℝ)..T, f (traj W T z u * cis (-W u.toNNReal))) (𝓝[D] (b T))
      (𝓝 (∫ u in (0 : ℝ)..T, f (b u * cis (-W u.toNNReal)))) := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hc := cis_continuousOn hW
  have hbc : ContinuousOn b (Icc 0 (T : ℝ)) := fun u hu => (hb u hu).continuousWithinAt
  set S : Set ℂ := (fun u : ℝ => b u * cis (-W u.toNNReal)) '' Icc 0 (T : ℝ) with hS
  have hSc : IsCompact S := isCompact_Icc.image_of_continuousOn (hbc.mul hc)
  have hS1 : ∀ x ∈ S, x ≠ 1 := by rintro x ⟨u, hu, rfl⟩; exact hb1 u hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (T + 1) := by positivity
  have huc := hSc.uniformContinuousAt_of_continuousAt f (fun x hx => hf x (hS1 x hx)) (Metric.dist_mem_uniformity hη)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_uniformity_dist.1 huc
  filter_upwards [flow_near hW hb hb1 hδ, self_mem_nhdsWithin] with z hz hzD
  obtain ⟨-, hy⟩ := traj_spec hW hzD
  have hyc : ContinuousOn (traj W T z) (Icc 0 (T : ℝ)) := fun u hu => (hy u hu).2.continuousWithinAt
  have hpt : ∀ u ∈ Icc (0 : ℝ) T, ‖f (traj W T z u * cis (-W u.toNNReal)) - f (b u * cis (-W u.toNNReal))‖ ≤ ε / (T + 1) := by
    intro u hu
    have hd : dist (b u * cis (-W u.toNNReal)) (traj W T z u * cis (-W u.toNNReal)) < δ := by
      rw [dist_comm, dist_eq_norm, ← sub_mul, norm_mul, norm_cis, mul_one]
      exact hz u hu
    have h := @hδs (b u * cis (-W u.toNNReal)) (traj W T z u * cis (-W u.toNNReal)) hd ⟨u, hu, rfl⟩
    have h' : dist (f (b u * cis (-W u.toNNReal))) (f (traj W T z u * cis (-W u.toNNReal))) < ε / (T + 1) := h
    rw [dist_comm, dist_eq_norm] at h'
    exact h'.le
  have i1 : IntervalIntegrable (fun u : ℝ => f (traj W T z u * cis (-W u.toNNReal))) volume 0 T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT fun u hu => ?_
    refine ContinuousAt.comp_continuousWithinAt (f := fun u : ℝ => traj W T z u * cis (-W u.toNNReal)) (hf _ ?_) ((hyc.mul hc) u hu)
    intro h
    have h1 : ‖traj W T z u * cis (-W u.toNNReal)‖ < 1 := by
      rw [norm_mul, norm_cis, mul_one]; exact mem_ball_zero_iff.1 (hy u hu).1
    rw [h, norm_one] at h1
    exact lt_irrefl _ h1
  have i2 : IntervalIntegrable (fun u : ℝ => f (b u * cis (-W u.toNNReal))) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT fun u hu =>
      ContinuousAt.comp_continuousWithinAt (f := fun u : ℝ => b u * cis (-W u.toNNReal)) (hf _ (hb1 u hu)) ((hbc.mul hc) u hu)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub i1 i2]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T) (C := ε / (T + 1))
    (f := fun u : ℝ => f (traj W T z u * cis (-W u.toNNReal)) - f (b u * cis (-W u.toNNReal))) fun u hu => by
      rw [uIoc_of_le hT] at hu
      exact hpt u (Ioc_subset_Icc_self hu)
  refine h.trans_lt ?_
  rw [sub_zero, abs_of_nonneg hT, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- `Θ` solves the cotangent equation on `[s,t]` and stays between the driver and the driver plus a turn. -/
structure Back (W : Angle) (s t : ℝ≥0) (Θ : ℝ → ℝ) : Prop where
  le : s ≤ t
  der : ∀ u ∈ Icc (s : ℝ) t, HasDerivWithinAt Θ (Real.cot ((Θ u - W u.toNNReal) / 2)) (Icc (s : ℝ) t) u
  gap : ∀ u ∈ Icc (s : ℝ) t, Θ u - W u.toNNReal ∈ Ioo 0 (2 * π)

theorem sin_ne {x : ℝ} (h : x ∈ Ioo 0 (2 * π)) : Real.sin (x / 2) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])).ne'

theorem cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

namespace Back
variable {Θ : ℝ → ℝ} (h : Back W 0 T Θ)
include h

theorem circ : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => cis (Θ u)) (radField W u (cis (Θ u))) (Icc 0 T) u := by
  intro u hu
  refine cis_flow_hasDerivWithinAt ?_ (sin_ne (h.gap u (by simpa using hu)))
  have h1 := h.der u (by simpa using hu)
  rw [NNReal.coe_zero] at h1
  refine h1.congr_deriv ?_
  rw [← cot_neg]; congr 1; ring

theorem off : ∀ u ∈ Icc (0 : ℝ) T, cis (Θ u) * cis (-W u.toNNReal) ≠ 1 := by
  intro u hu h1
  rw [cis_mul_cis, ← sub_eq_add_neg] at h1
  exact one_sub_cis_ne (sin_ne (h.gap u (by simpa using hu))) (by rw [h1, sub_self])

theorem cotc (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    ContinuousOn (fun u : ℝ => Real.cot ((Θ u - W u.toNNReal) / 2)) (Icc 0 (T : ℝ)) := by
  have hc : ContinuousOn Θ (Icc 0 (T : ℝ)) := fun u hu => by
    have := (h.der u (by simpa using hu)).continuousWithinAt
    rwa [NNReal.coe_zero] at this
  have h1 : ContinuousOn (fun u : ℝ => (Θ u - W u.toNNReal) / 2) (Icc 0 (T : ℝ)) := (hc.sub hW).div_const 2
  have := (Real.continuous_cos.comp_continuousOn h1).div (Real.continuous_sin.comp_continuousOn h1)
    fun u hu => sin_ne (h.gap u (by simpa using hu))
  exact this.congr fun u _ => by simp only [Real.cot_eq_cos_div_sin, Function.comp, Pi.div_apply]

theorem ang (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    ∫ u in (0 : ℝ)..T, Real.cot ((Θ u - W u.toNNReal) / 2) = Θ T - Θ 0 := by
  have hd : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt Θ (Real.cot ((Θ u - W u.toNNReal) / 2)) (Icc 0 T) u := by simpa using h.der
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.coe_nonneg (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)) ((h.cotc hW).intervalIntegrable_of_Icc T.coe_nonneg)

theorem q_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    radQ (cis (Θ u) * cis (-W u.toNNReal)) = ((Real.cot ((Θ u - W u.toNNReal) / 2) : ℝ) : ℂ) * Complex.I := by
  rw [radQ_flow (sin_ne (h.gap u (by simpa using hu))), ← cot_neg]
  congr 3; ring

/-- The first logarithm along the real flow. -/
theorem ratio (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    ∫ u in (0 : ℝ)..T, radQ (cis (Θ u) * cis (-W u.toNNReal)) = ((Θ T - Θ 0 : ℝ) : ℂ) * Complex.I := by
  rw [← h.ang hW, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le T.coe_nonneg] at hu
  exact h.q_eq hu

omit h in
theorem fac_eq {x : ℂ} (hx : x ≠ 1) : N21_1Pair.radialDerivFactor x = (radQ x ^ 2 + 2 * radQ x - 1) / 2 := by
  have : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 hx.symm
  unfold N21_1Pair.radialDerivFactor radQ
  field_simp
  ring

/-- The second logarithm along the real flow has the same imaginary part. -/
theorem deriv (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    (∫ u in (0 : ℝ)..T, N21_1Pair.radialDerivFactor (cis (Θ u) * cis (-W u.toNNReal))).im = Θ T - Θ 0 := by
  set c : ℝ → ℝ := fun u => Real.cot ((Θ u - W u.toNNReal) / 2) with hc
  have hcc := h.cotc hW
  have e : ∫ u in (0 : ℝ)..T, N21_1Pair.radialDerivFactor (cis (Θ u) * cis (-W u.toNNReal)) =
      ∫ u in (0 : ℝ)..T, (((-(c u ^ 2) - 1) / 2 : ℝ) : ℂ) + ((c u : ℝ) : ℂ) * Complex.I := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le T.coe_nonneg] at hu
    show N21_1Pair.radialDerivFactor (cis (Θ u) * cis (-W u.toNNReal)) = _
    rw [fac_eq (h.off u hu), h.q_eq hu, show Real.cot ((Θ u - W u.toNNReal) / 2) = c u from rfl, mul_pow, Complex.I_sq]
    push_cast
    ring
  have i1 : IntervalIntegrable (fun u : ℝ => (((-(c u ^ 2) - 1) / 2 : ℝ) : ℂ)) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc T.coe_nonneg
      (Complex.continuous_ofReal.comp_continuousOn (((hcc.pow 2).neg.sub continuousOn_const).div_const 2))
  have i2 : IntervalIntegrable (fun u : ℝ => ((c u : ℝ) : ℂ) * Complex.I) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc T.coe_nonneg ((Complex.continuous_ofReal.comp_continuousOn hcc).mul continuousOn_const)
  rw [e, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, h.ang hW]
  simp

end Back

theorem cont_radQ : ∀ x : ℂ, x ≠ 1 → ContinuousAt radQ x := fun _ hx =>
  (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hx.symm)

theorem cont_fac : ∀ x : ℂ, x ≠ 1 → ContinuousAt N21_1Pair.radialDerivFactor x := fun _ hx =>
  (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) (pow_ne_zero 2 (sub_ne_zero.2 hx.symm))).sub continuousAt_const

/-- The logarithm of the inverse chart near the real access. -/
theorem lim_int {Θ : ℝ → ℝ} (h : Back W 0 T Θ) (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    Tendsto (trajInt W T) (𝓝[D] cis (Θ T)) (𝓝 (((Θ T - Θ 0 : ℝ) : ℂ) * Complex.I)) := by
  rw [← h.ratio hW]
  exact flow_lim hW h.circ h.off cont_radQ

theorem lim_der {Θ : ℝ → ℝ} (h : Back W 0 T Θ) (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    Tendsto (fun z => (∫ u in (0 : ℝ)..T, N21_1Pair.radialDerivFactor (traj W T z u * cis (-W u.toNNReal))).im) (𝓝[D] cis (Θ T))
      (𝓝 (Θ T - Θ 0)) := by
  rw [← h.deriv hW]
  exact (Complex.continuous_im.tendsto _).comp (flow_lim hW h.circ h.off cont_fac)

theorem lim_start {Θ : ℝ → ℝ} (h : Back W 0 T Θ) (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    Tendsto (radialInv W T) (𝓝[D] cis (Θ T)) (𝓝 (cis (Θ 0))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [flow_near hW h.circ h.off hε, self_mem_nhdsWithin] with z hz hzD
  obtain ⟨h1, h2⟩ := traj_spec hW hzD
  rw [radialInv_eq_of_solOn hW hzD h2 h1, dist_eq_norm]
  exact hz 0 ⟨le_rfl, T.coe_nonneg⟩

end IGBlueprint.Lib.N79_1Fbi
