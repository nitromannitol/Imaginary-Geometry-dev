import IGBlueprint.Lib.RadialLog
import IGBlueprint.Lib.N34_1

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib

/-! Step 3 of `backwardArc_flow`: tracking. A boundary trajectory that stays
strictly between the driver copies solves the complex radial equation; nearby
interior trajectories converge to it uniformly (Grönwall with an exit
argument), so `x + Im logRatio` tends to its starting angle. -/

/-- Grönwall with an exit argument: `f` stays in the Lipschitz region while
it is `ε`-close to `g`, and the Grönwall bound keeps it closer than `ε`. -/
theorem gronwall_exit {v : ℝ → ℂ → ℂ} {S : ℝ → Set ℂ} {K : ℝ≥0} {f g : ℝ → ℂ} {T ε : ℝ}
    (hv : ∀ r ∈ Icc 0 T, LipschitzOnWith K (v r) (S r))
    (hf : ∀ r ∈ Icc 0 T, HasDerivWithinAt f (v r (f r)) (Icc 0 T) r)
    (hg : ∀ r ∈ Icc 0 T, HasDerivWithinAt g (v r (g r)) (Icc 0 T) r)
    (hgS : ∀ r ∈ Icc 0 T, g r ∈ S r)
    (hfS : ∀ r ∈ Icc 0 T, dist (f r) (g r) < ε → f r ∈ S r)
    (h0 : dist (f 0) (g 0) * Real.exp (K * T) < ε) :
    ∀ r ∈ Icc 0 T, dist (f r) (g r) ≤ dist (f 0) (g 0) * Real.exp (K * T) := by
  have gr : ∀ a ∈ Icc 0 T, (∀ r ∈ Ico 0 a, f r ∈ S r) →
      dist (f a) (g a) ≤ dist (f 0) (g 0) * Real.exp (K * T) := by
    intro a ha hS
    have hsub : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc le_rfl ha.2
    have key := dist_le_of_trajectories_ODE_of_mem (v := v) (s := S) (K := K)
      (fun r hr => hv r (hsub (Ico_subset_Icc_self hr)))
      (fun r hr => ((hf r (hsub hr)).continuousWithinAt).mono hsub)
      (fun r hr => (hf r (hsub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hr.1, lt_of_lt_of_le hr.2 ha.2⟩))
      hS
      (fun r hr => ((hg r (hsub hr)).continuousWithinAt).mono hsub)
      (fun r hr => (hg r (hsub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hr.1, lt_of_lt_of_le hr.2 ha.2⟩))
      (fun r hr => hgS r (hsub (Ico_subset_Icc_self hr)))
      (le_refl (dist (f 0) (g 0))) a ⟨ha.1, le_rfl⟩
    rw [sub_zero] at key
    exact key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ha.2 K.coe_nonneg)) dist_nonneg)
  have hfc : ContinuousOn f (Icc 0 T) := fun r hr => (hf r hr).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 T) := fun r hr => (hg r hr).continuousWithinAt
  have hcont : ContinuousOn (fun r => dist (f r) (g r)) (Icc 0 T) :=
    continuous_dist.comp_continuousOn (hfc.prodMk hgc)
  have hall : ∀ r ∈ Icc 0 T, dist (f r) (g r) < ε := by
    by_contra hne
    push Not at hne
    obtain ⟨r₀, hr₀, hr₀'⟩ := hne
    have hBc : IsClosed (Icc 0 T ∩ (fun r => dist (f r) (g r)) ⁻¹' Ici ε) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBb : BddBelow (Icc 0 T ∩ (fun r => dist (f r) (g r)) ⁻¹' Ici ε) :=
      ⟨0, fun r hr => hr.1.1⟩
    have hmem := hBc.csInf_mem ⟨r₀, hr₀, hr₀'⟩ hBb
    have hlow : ∀ r ∈ Ico 0 (sInf (Icc 0 T ∩ (fun r => dist (f r) (g r)) ⁻¹' Ici ε)),
        f r ∈ S r := by
      intro r hr
      have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.le.trans hmem.1.2⟩
      apply hfS r hrT
      by_contra hc
      push_neg at hc
      exact absurd (csInf_le hBb ⟨hrT, hc⟩) (not_le.2 hr.2)
    have h1 := gr _ hmem.1 hlow
    have h2 := hmem.2
    simp only [mem_preimage, mem_Ici] at h2
    linarith
  exact fun r hr => gr r hr (fun r' hr' => hfS r' ⟨hr'.1, hr'.2.le.trans hr.2⟩
    (hall r' ⟨hr'.1, hr'.2.le.trans hr.2⟩))

theorem radQ_field_lipschitz_far (c : ℂ) {κ : ℝ} (hκ : 0 < κ) :
    LipschitzOnWith (Real.toNNReal (1 + 2 / (κ * κ))) (fun ζ : ℂ => ζ * radQ (ζ * c))
      {ζ | κ ≤ ‖1 - ζ * c‖} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  have hp : κ ≤ ‖1 - a * c‖ := ha
  have hq : κ ≤ ‖1 - b * c‖ := hb
  have hp0 : (1 : ℂ) - a * c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    linarith
  have hq0 : (1 : ℂ) - b * c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    linarith
  have key : a * radQ (a * c) - b * radQ (b * c) =
      (a - b) * (2 / ((1 - a * c) * (1 - b * c)) - 1) := by
    unfold radQ
    rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ hp0 hq0,
      div_sub_one (mul_ne_zero hp0 hq0), mul_div_assoc']
    congr 1
    ring
  have hK : (0 : ℝ) ≤ 1 + 2 / (κ * κ) := by positivity
  rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
  show ‖a * radQ (a * c) - b * radQ (b * c)‖ ≤ _
  rw [key, norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc ‖2 / ((1 - a * c) * (1 - b * c)) - 1‖
      ≤ ‖2 / ((1 - a * c) * (1 - b * c))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 / (‖1 - a * c‖ * ‖1 - b * c‖) + 1 := by simp [norm_div, norm_mul]
    _ ≤ 2 / (κ * κ) + 1 := by
        have := div_le_div_of_nonneg_left (zero_le_two (α := ℝ)) (mul_pos hκ hκ)
          (mul_le_mul hp hq hκ.le (norm_nonneg _))
        linarith
    _ = 1 + 2 / (κ * κ) := by ring

theorem revField_lipschitz_far (W : Angle) (T r : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    LipschitzOnWith (Real.toNNReal (1 + 2 / (κ * κ))) (revField W T r)
      {ζ | κ ≤ ‖1 - ζ * cis (-W (T - r).toNNReal)‖} := by
  have hl := radQ_field_lipschitz_far (cis (-W (T - r).toNNReal)) hκ
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  show dist (-radField W (T - r) a) (-radField W (T - r) b) ≤ _
  rw [dist_neg_neg]
  exact hl.dist_le_mul a ha b hb

theorem radQ_sub_far (c : ℂ) (hc : ‖c‖ = 1) {κ : ℝ} (hκ : 0 < κ) {a b : ℂ}
    (ha : κ ≤ ‖1 - a * c‖) (hb : κ ≤ ‖1 - b * c‖) :
    ‖radQ (a * c) - radQ (b * c)‖ ≤ 2 / (κ * κ) * ‖a - b‖ := by
  have hp0 : (1 : ℂ) - a * c ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    linarith
  have hq0 : (1 : ℂ) - b * c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hb
    linarith
  have key : radQ (a * c) - radQ (b * c) = 2 * c * (a - b) / ((1 - a * c) * (1 - b * c)) := by
    unfold radQ
    rw [div_sub_div _ _ hp0 hq0]
    congr 1
    ring
  rw [key]
  simp only [norm_div, norm_mul, hc, mul_one, Complex.norm_two]
  calc 2 * ‖a - b‖ / (‖1 - a * c‖ * ‖1 - b * c‖) ≤ 2 * ‖a - b‖ / (κ * κ) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hκ hκ)
          (mul_le_mul ha hb hκ.le (norm_nonneg _))
    _ = 2 / (κ * κ) * ‖a - b‖ := by ring

theorem radQ_comp_continuousOn {b c : ℝ → ℂ} {S : Set ℝ} (hb : ContinuousOn b S)
    (hc : ContinuousOn c S) (h1 : ∀ u ∈ S, b u * c u ≠ 1) :
    ContinuousOn (fun u => radQ (b u * c u)) S := by
  unfold radQ
  exact (continuousOn_const.add (hb.mul hc)).div (continuousOn_const.sub (hb.mul hc))
    (fun u hu => sub_ne_zero.2 (h1 u hu).symm)

/-- Tracking: interior trajectories near the endpoint of a solution `b` that
stays off the driver give `logRatio → -∫ radQ (b c)`. -/
theorem tracking {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {b : ℝ → ℂ} (hb : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt b (radField W u (b u)) (Icc 0 T) u)
    (hb1 : ∀ u ∈ Icc (0 : ℝ) T, b u * cis (-W u.toNNReal) ≠ 1) :
    Tendsto (logRatio D (radialInv W T) (-(T : ℝ))) (𝓝[D] (b T))
      (𝓝 (-∫ u in (0 : ℝ)..T, radQ (b u * cis (-W u.toNNReal)))) := by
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
  have hRc : ContinuousOn (fun u => radQ (b u * cis (-W u.toNNReal))) (Icc 0 (T : ℝ)) :=
    radQ_comp_continuousOn hbc hc hb1
  have est : ∀ z ∈ D, ‖z - b T‖ * Real.exp (K * T) < κ →
      ‖logRatio D (radialInv W T) (-(T : ℝ)) z -
        -∫ u in (0 : ℝ)..T, radQ (b u * cis (-W u.toNNReal))‖ ≤
        2 / (κ * κ) * (‖z - b T‖ * Real.exp (K * T)) * T := by
    intro z hz hzs
    obtain ⟨y, hyT, hy⟩ := backward_exists hW hz
    rw [logRatio_eq_neg_integral hW hz hy hyT]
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
      exact hzs
    have gx := gronwall_exit (v := revField W T)
      (S := fun r => {ζ | κ ≤ ‖1 - ζ * cis (-W ((T : ℝ) - r).toNNReal)‖}) (K := K) (ε := κ)
      (fun r _ => by rw [hKe]; exact revField_lipschitz_far W T r hκ)
      (solOn_rev hy) hrevb hgS hfS h0
    rw [sub_zero, hyT, dist_eq_norm] at gx
    have hclose : ∀ u ∈ Icc (0 : ℝ) T, ‖y u - b u‖ ≤ ‖z - b T‖ * Real.exp (K * T) := by
      intro u hu
      have := gx ((T : ℝ) - u) (hmaps hu)
      rw [sub_sub_cancel, dist_eq_norm] at this
      exact this
    have hpt : ∀ u ∈ uIoc (0 : ℝ) T, ‖radQ (b u * cis (-W u.toNNReal)) -
        radQ (y u * cis (-W u.toNNReal))‖ ≤
        2 / (κ * κ) * (‖z - b T‖ * Real.exp (K * T)) := by
      intro u hu
      rw [uIoc_of_le hT] at hu
      have hu' : u ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self hu
      have hbu : κ ≤ ‖1 - b u * cis (-W u.toNNReal)‖ := by
        have := hm_le u hu'
        linarith
      have hyu : κ ≤ ‖1 - y u * cis (-W u.toNNReal)‖ := by
        have h1 := hm_le u hu'
        have h2 := norm_sub_norm_le (1 - b u * cis (-W u.toNNReal))
          ((y u - b u) * cis (-W u.toNNReal))
        rw [norm_mul, norm_cis, mul_one] at h2
        have e : 1 - b u * cis (-W u.toNNReal) - (y u - b u) * cis (-W u.toNNReal) =
            1 - y u * cis (-W u.toNNReal) := by ring
        rw [e] at h2
        have := hclose u hu'
        linarith
      refine (radQ_sub_far _ (norm_cis _) hκ hbu hyu).trans ?_
      rw [← norm_neg (b u - y u), neg_sub]
      exact mul_le_mul_of_nonneg_left (hclose u hu') (div_nonneg zero_le_two (mul_self_nonneg _))
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [intervalIntegral.integral_sub (hRc.intervalIntegrable_of_Icc hT)
      ((radQ_traj_continuousOn hW hy).intervalIntegrable_of_Icc hT), sub_zero,
      abs_of_nonneg hT] at hint
    rw [neg_sub_neg]
    exact hint
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨E, hEe⟩ : ∃ E : ℝ, E = 2 / (κ * κ) * Real.exp (K * T) * T := ⟨_, rfl⟩
  have hE : 0 ≤ E := by
    rw [hEe]
    exact mul_nonneg (mul_nonneg (div_nonneg zero_le_two (mul_self_nonneg _))
      (Real.exp_pos _).le) hT
  refine ⟨min (κ / Real.exp (K * T)) (ε / (E + 1)),
    lt_min (div_pos hκ (Real.exp_pos _)) (div_pos hε (by linarith)), fun ⦃z⦄ hz hzd => ?_⟩
  rw [dist_eq_norm] at hzd ⊢
  have h1 : ‖z - b T‖ < κ / Real.exp (K * T) := lt_of_lt_of_le hzd (min_le_left _ _)
  have h2 : ‖z - b T‖ < ε / (E + 1) := lt_of_lt_of_le hzd (min_le_right _ _)
  have h1' : ‖z - b T‖ * Real.exp (K * T) < κ := (lt_div_iff₀ (Real.exp_pos _)).1 h1
  calc _ ≤ 2 / (κ * κ) * (‖z - b T‖ * Real.exp (K * T)) * T := est z hz h1'
    _ = E * ‖z - b T‖ := by rw [hEe]; ring
    _ ≤ E * (ε / (E + 1)) := mul_le_mul_of_nonneg_left h2.le hE
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

/-! ### The boundary flow solves the complex radial equation -/

theorem one_sub_cis_ne {ψ : ℝ} (h : Real.sin (ψ / 2) ≠ 0) : (1 : ℂ) - cis ψ ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  unfold cis at hre
  rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hre
  have e : ψ = 2 * (ψ / 2) := by ring
  have h2 : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
    conv_lhs => rw [e]
    exact Real.cos_two_mul _
  have := Real.sin_sq_add_cos_sq (ψ / 2)
  have h3 : Real.sin (ψ / 2) ^ 2 = 0 := by linarith
  exact h ((pow_eq_zero_iff two_ne_zero).1 h3)

theorem radQ_cis {ψ : ℝ} (h : Real.sin (ψ / 2) ≠ 0) :
    radQ (cis ψ) = Complex.I * (Real.cot (ψ / 2) : ℂ) := by
  have hne := one_sub_cis_ne h
  have e : ψ = 2 * (ψ / 2) := by ring
  have hc2 : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
    conv_lhs => rw [e]
    exact Real.cos_two_mul _
  have hs2 : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by
    conv_lhs => rw [e]
    exact Real.sin_two_mul _
  have hc3 : Real.cos ψ = 1 - 2 * Real.sin (ψ / 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (ψ / 2)
    linarith
  have hre : (cis ψ).re = Real.cos ψ := by
    unfold cis
    exact Complex.exp_ofReal_mul_I_re ψ
  have him : (cis ψ).im = Real.sin ψ := by
    unfold cis
    exact Complex.exp_ofReal_mul_I_im ψ
  unfold radQ
  rw [div_eq_iff hne, Real.cot_eq_cos_div_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, hre, him]
    rw [hc2, hs2]
    field_simp
    ring
  · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, hre, him]
    rw [hs2, hc3]
    field_simp
    ring

theorem cis_mul_cis (a b : ℝ) : cis a * cis b = cis (a + b) := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Along the boundary flow, `radQ` is `i` times the angular speed. -/
theorem radQ_flow {a w : ℝ} (hs : Real.sin ((a - w) / 2) ≠ 0) :
    radQ (cis a * cis (-w)) = ((-Real.cot ((w - a) / 2) : ℝ) : ℂ) * Complex.I := by
  rw [cis_mul_cis, ← sub_eq_add_neg, radQ_cis hs]
  have hcot : Real.cot ((a - w) / 2) = -Real.cot ((w - a) / 2) := by
    rw [show (a - w) / 2 = -((w - a) / 2) by ring, Real.cot_eq_cos_div_sin,
      Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
  rw [hcot]
  ring

theorem cis_flow_hasDerivWithinAt {W : Angle} {T : ℝ} {Θ : ℝ → ℝ} {u : ℝ}
    (hΘ : HasDerivWithinAt Θ (-Real.cot ((W u.toNNReal - Θ u) / 2)) (Icc 0 T) u)
    (hs : Real.sin ((Θ u - W u.toNNReal) / 2) ≠ 0) :
    HasDerivWithinAt (fun u => cis (Θ u)) (radField W u (cis (Θ u))) (Icc 0 T) u := by
  have h1 := ((hΘ.ofReal_comp).mul_const Complex.I).cexp
  have e : radField W u (cis (Θ u)) = Complex.exp (↑(Θ u) * Complex.I) *
      (((-Real.cot ((W u.toNNReal - Θ u) / 2) : ℝ) : ℂ) * Complex.I) := by
    unfold radField
    rw [radQ_flow hs]
    rfl
  rw [e]
  exact h1

/-- Step (3b): the limit of `x + Im logRatio` at an arc point whose boundary
trajectory stays between the driver copies is the trajectory's start. -/
theorem arc_tracking (w : ℝ → ℝ) (s t : ℝ) (hst : s < t) (hw : ContinuousOn w (Icc s t))
    (x : ℝ) (θ : ℝ → ℝ) (hθt : θ t = x)
    (hθb : ∀ r ∈ Icc s t, θ r ∈ Ioo (w r - 2 * π) (w r))
    (hθd : ∀ r ∈ Icc s t, HasDerivWithinAt θ (-Real.cot ((w r - θ r) / 2)) (Icc s t) r) :
    Tendsto (fun z => x + (logRatio D (radialInv (fun u => w (s+u)) (t-s).toNNReal) (s-t) z).im)
      (𝓝[D] (cis x)) (𝓝 (θ s)) := by
  obtain ⟨T, hTe⟩ : ∃ T : ℝ≥0, T = (t - s).toNNReal := ⟨_, rfl⟩
  have hTv : (T : ℝ) = t - s := by
    rw [hTe]
    exact Real.coe_toNNReal _ (by linarith)
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  rw [← hTe, show s - t = -(T : ℝ) by rw [hTv]; ring]
  obtain ⟨W, hWe⟩ : ∃ W : Angle, W = fun u : ℝ≥0 => w (s + (u : ℝ)) := ⟨_, rfl⟩
  rw [← hWe]
  have hWu : ∀ u : ℝ, 0 ≤ u → W u.toNNReal = w (s + u) := fun u hu => by
    rw [hWe]
    show w (s + ((u.toNNReal : ℝ≥0) : ℝ)) = w (s + u)
    rw [Real.coe_toNNReal _ hu]
  have hmap : MapsTo (fun u : ℝ => s + u) (Icc 0 (T : ℝ)) (Icc s t) :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) := by
    have : ContinuousOn (fun r : ℝ => w (s + r)) (Icc 0 (T : ℝ)) :=
      hw.comp (continuousOn_const.add continuousOn_id) hmap
    exact this.congr (fun u hu => hWu u hu.1)
  have hΘd : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => θ (s + u))
      (-Real.cot ((W u.toNNReal - θ (s + u)) / 2)) (Icc 0 T) u := by
    intro u hu
    rw [hWu u hu.1]
    have hh : HasDerivWithinAt (fun u : ℝ => s + u) 1 (Icc 0 (T : ℝ)) u :=
      ((hasDerivAt_id u).const_add s).hasDerivWithinAt
    exact ((hθd _ (hmap hu)).scomp u hh hmap).congr_deriv (one_smul ℝ _)
  have hsin : ∀ u ∈ Icc (0 : ℝ) T, Real.sin ((θ (s + u) - W u.toNNReal) / 2) ≠ 0 := by
    intro u hu
    rw [hWu u hu.1]
    have hb := hθb _ (hmap hu)
    exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hb.2]) (by linarith [hb.1])).ne
  have hb : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => cis (θ (s + u)))
      (radField W u (cis (θ (s + u)))) (Icc 0 T) u :=
    fun u hu => cis_flow_hasDerivWithinAt (hΘd u hu) (hsin u hu)
  have hb1 : ∀ u ∈ Icc (0 : ℝ) T, cis (θ (s + u)) * cis (-W u.toNNReal) ≠ 1 := by
    intro u hu h
    rw [cis_mul_cis, ← sub_eq_add_neg] at h
    exact one_sub_cis_ne (hsin u hu) (by rw [h, sub_self])
  have key := tracking hW hb hb1
  have hsT : s + (T : ℝ) = t := by rw [hTv]; ring
  rw [hsT, hθt] at key
  have key2 := tendsto_const_nhds (x := x).add ((Complex.continuous_im.tendsto _).comp key)
  have hΘc : ContinuousOn (fun u => θ (s + u)) (Icc 0 (T : ℝ)) :=
    fun u hu => (hΘd u hu).continuousWithinAt
  have hFTC : ∫ u in (0 : ℝ)..T, radQ (cis (θ (s + u)) * cis (-W u.toNNReal)) =
      (θ (s + T) : ℂ) * Complex.I - (θ (s + 0) : ℂ) * Complex.I := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun u : ℝ => (θ (s + u) : ℂ) * Complex.I) hT ?_ ?_ ?_
    · exact (Complex.continuous_ofReal.comp_continuousOn hΘc).mul continuousOn_const
    · intro u hu
      have hu' : u ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hu
      have hd := (((hΘd u hu').hasDerivAt (Icc_mem_nhds hu.1 hu.2)).ofReal_comp).mul_const
        Complex.I
      rw [← radQ_flow (hsin u hu')] at hd
      exact hd.hasDerivWithinAt
    · exact (radQ_comp_continuousOn (fun u hu => (hb u hu).continuousWithinAt)
        (cis_continuousOn hW) hb1).intervalIntegrable_of_Icc hT
  have hv : x + (-∫ u in (0 : ℝ)..T, radQ (cis (θ (s + u)) * cis (-W u.toNNReal))).im = θ s := by
    rw [hFTC, hsT, hθt, add_zero]
    simp
  rw [hv] at key2
  exact key2

/-- `backwardArc_flow` from the survival step (3a). -/
theorem backwardArc_flow_of_survive (w v : ℝ → ℝ) (s t : ℝ) (hst : s < t)
    (hw : ContinuousOn w (Icc s t)) (e : Side) (h : backwardArc w v s t e)
    (hsurv : ∀ δ > 0,
      ContinuousOn (radialInv (fun u => w (s+u)) (t-s).toNNReal)
        (D ∪ cis '' {x | e.sign*(x-v t) ∈ Ioo 0 δ}) →
      MapsTo (radialInv (fun u => w (s+u)) (t-s).toNNReal)
        (cis '' {x | e.sign*(x-v t) ∈ Ioo 0 δ}) circle →
      ∀ x, e.sign * (x - v t) ∈ Ioo 0 δ → x ∈ Ioo (w t - 2 * π) (w t) →
        ∃ θ : ℝ → ℝ, θ t = x ∧ (∀ r ∈ Icc s t, θ r ∈ Ioo (w r - 2 * π) (w r)) ∧
          ∀ r ∈ Icc s t, HasDerivWithinAt θ (-Real.cot ((w r - θ r) / 2)) (Icc s t) r) :
    BackwardFlow w v s t e := by
  obtain ⟨δ, hδ, hF, hM, y, -, hy⟩ := h
  refine ⟨δ, hδ, y, fun x hx => ⟨(hy x hx).2.2, fun hband => ?_⟩⟩
  obtain ⟨θ, hθt, hθb, hθd⟩ := hsurv δ hδ hF hM x hx hband
  have hθc : ContinuousOn θ (Icc s t) := fun r hr => (hθd r hr).continuousWithinAt
  refine ⟨θ, hθc, hθt, ?_, hθb, hθd⟩
  have hcl : cis x ∈ closure D := by
    rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 (norm_cis x).le
  haveI : (𝓝[D] (cis x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact tendsto_nhds_unique (arc_tracking w s t hst hw x θ hθt hθb hθd) (hy x hx).2.1

end IGBlueprint.Lib
