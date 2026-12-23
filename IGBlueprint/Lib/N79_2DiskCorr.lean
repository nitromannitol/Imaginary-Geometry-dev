import IGBlueprint.Lib.N79_2DiskCM

/-! The field of the unit disk and the field of a window of the disk which contains a full annulus at
the circle are equivalent on every part of the window that stays away from the rest of the disk, when the
two means differ by a harmonic function vanishing on the circle. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped ENNReal

namespace IGBlueprint.Lib.N79_2

open IGBlueprint LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2 IGBlueprint.Lib.N4_1

/-- **Linear vanishing near a point of the circle.** -/
theorem exists_circle_point_bound {r0 : ℝ} (hr0 : r0 < 1) {g : ℂ → ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g {z : ℂ | r0 < ‖z‖ ∧ ‖z‖ < 1})
    (hg0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto g (𝓝[ball 0 1] ζ) (𝓝 0)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1, dist z ζ < ε →
      |g z| ≤ M * rho z ∧ ‖fderiv ℝ g z‖ ≤ M := by
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by rw [hζ]; exact one_pos)
  set φ : ℂ → ℂ := fun w => ζ * (I - w) / (I + w) with hφ
  set ψ : ℂ → ℂ := fun z => I * (ζ - z) / (ζ + z) with hψ
  have hden (w : ℂ) (hw : ‖w‖ < 1 / 2) : I + w ≠ 0 := by
    intro h
    have : w = -I := by linear_combination h
    rw [this, norm_neg, norm_I] at hw
    norm_num at hw
  have hrho (w : ℂ) (hw : I + w ≠ 0) : rho (φ w) = 4 * w.im / normSq (I + w) := by
    have h0 : normSq (I + w) ≠ 0 := (normSq_pos.2 hw).ne'
    have h1 : normSq (I + w) - normSq (I - w) = 4 * w.im := by
      simp only [normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]
      ring
    unfold rho
    rw [← normSq_eq_norm_sq, hφ, normSq_div, normSq_mul, normSq_eq_norm_sq ζ, hζ, one_pow,
      one_mul, ← h1]
    field_simp
  have hφa (w : ℂ) (hw : I + w ≠ 0) : AnalyticAt ℂ φ w :=
    (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
      (analyticAt_const.add analyticAt_id) hw
  have hφ0 : φ 0 = ζ := by
    simp only [hφ, sub_zero, add_zero]
    field_simp
  have hφc : ContinuousAt φ 0 := (hφa 0 (by simp)).continuousAt
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ ball (0 : ℂ) δ, r0 < ‖φ w‖ := by
    have h : ∀ᶠ w in 𝓝 (0 : ℂ), r0 < ‖φ w‖ :=
      hφc.norm.eventually_const_lt (by
        show r0 < ‖φ 0‖
        rw [hφ0, hζ]; exact hr0)
    exact Metric.eventually_nhds_iff_ball.1 h
  set r := min δ (1 / 2) with hr
  have hr_pos : 0 < r := lt_min hδ (by norm_num)
  have hsmall (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : ‖w‖ < 1 / 2 ∧ r0 < ‖φ w‖ := by
    rw [mem_ball_zero_iff] at hw
    exact ⟨lt_of_lt_of_le hw (min_le_right _ _),
      hδr w (mem_ball_zero_iff.2 (lt_of_lt_of_le hw (min_le_left _ _)))⟩
  have hmaps (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) (hi : 0 < w.im) : φ w ∈ ball (0 : ℂ) 1 := by
    have h := hden w (hsmall w hw).1
    refine mem_ball_of_rho_pos ?_
    rw [hrho w h]
    exact div_pos (by linarith) (normSq_pos.2 h)
  have hh : InnerProductSpace.HarmonicOnNhd (g ∘ φ)
      (QuantumZipper.H ∩ ball (((0 : ℝ) : ℂ)) r) := by
    intro w ⟨hwH, hwb⟩
    rw [ofReal_zero] at hwb
    refine N4_1.harmonicAt_comp (hg _ ⟨(hsmall w hwb).2, ?_⟩) (hφa w (hden w (hsmall w hwb).1))
    exact mem_ball_zero_iff.1 (hmaps w hwb hwH)
  have hh0 : ∀ t ∈ Ioo ((0 : ℝ) - r) (0 + r),
      Tendsto (g ∘ φ) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
    intro t ht
    have htb : (t : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htd := hden _ (hsmall _ htb).1
    have hn : ‖φ t‖ = 1 := by
      have h := hrho _ htd
      rw [ofReal_im, mul_zero, zero_div] at h
      unfold rho at h
      nlinarith [norm_nonneg (φ t)]
    refine (hg0 _ hn).comp (tendsto_nhdsWithin_iff.2
      ⟨(hφa _ htd).continuousAt.continuousWithinAt, ?_⟩)
    have hb : ∀ᶠ w in 𝓝[QuantumZipper.H] (t : ℂ), w ∈ ball (0 : ℂ) r :=
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb)
    filter_upwards [hb, self_mem_nhdsWithin] with w hwb hwH
    exact hmaps w hwb hwH
  obtain ⟨ρ, hρ, hρr, V, hVh, hVg, hV0⟩ := exists_local_reflection hr_pos hh hh0
  obtain ⟨L, hL0, hL⟩ := exists_local_bound hρ hVh hV0
  have hψζ : ψ ζ = 0 := by simp [hψ]
  have hψc : ContinuousAt ψ ζ := by
    have h2 : ζ + ζ ≠ 0 := by
      intro h
      exact hζ0 (by linear_combination h / 2)
    exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
      (continuousAt_const.add continuousAt_id) h2
  obtain ⟨ε, hε, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ ball ζ ε, ψ z ∈ ball (0 : ℂ) (ρ / 2) := by
    have h : ∀ᶠ z in 𝓝 ζ, ψ z ∈ ball (0 : ℂ) (ρ / 2) := by
      refine hψc.eventually_mem ?_
      rw [hψζ]
      exact ball_mem_nhds _ (by linarith)
    exact Metric.eventually_nhds_iff_ball.1 h
  refine ⟨min ε 1, lt_min hε one_pos, L * 2 + L, by positivity, ?_⟩
  -- the inverse chart near `ζ`
  have key : ∀ z ∈ ball (0 : ℂ) 1, dist z ζ < min ε 1 →
      ψ z ∈ QuantumZipper.H ∩ ball (0 : ℂ) (ρ / 2) ∧ φ (ψ z) = z ∧ (ψ z).im ≤ rho z ∧
        1 ≤ ‖ζ + z‖ := by
    intro z hz hd
    have h2 : 1 ≤ ‖ζ + z‖ := by
      have h3 : ‖ζ + ζ‖ = 2 := by rw [← two_mul, norm_mul, hζ]; simp
      have h4 : ‖ζ - z‖ < 1 := by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact lt_of_lt_of_le hd (min_le_right _ _)
      have h5 := norm_sub_norm_le (ζ + ζ) (ζ - z)
      rw [show ζ + ζ - (ζ - z) = ζ + z by ring, h3] at h5
      linarith
    have h0 : ζ + z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos h2)
    have hw := hεb z (mem_ball.2 (lt_of_lt_of_le hd (min_le_left _ _)))
    have hwr : ψ z ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) hw
    have hwd := hden _ (hsmall _ hwr).1
    have h2I : (2 : ℂ) * I * ζ ≠ 0 := by simp [hζ0, I_ne_zero]
    have e1 : I + ψ z = 2 * I * ζ / (ζ + z) := by
      simp only [hψ]; field_simp; ring
    have e2 : I - ψ z = 2 * I * z / (ζ + z) := by
      simp only [hψ]; field_simp; ring
    have hinv : φ (ψ z) = z := by
      change ζ * (I - ψ z) / (I + ψ z) = z
      rw [e1, e2]
      field_simp
    have hr1 := hrho _ hwd
    rw [hinv] at hr1
    have hpos := rho_pos_of_mem hz
    have hns := normSq_pos.2 hwd
    have him : 0 < (ψ z).im := by
      rw [hr1] at hpos
      have := (div_pos_iff_of_pos_right hns).1 hpos
      linarith
    have hle : normSq (I + ψ z) ≤ 4 := by
      rw [normSq_eq_norm_sq]
      have h := norm_add_le I (ψ z)
      rw [norm_I] at h
      nlinarith [norm_nonneg (I + ψ z), (hsmall _ hwr).1]
    refine ⟨⟨him, hw⟩, hinv, ?_, h2⟩
    rw [hr1, le_div_iff₀ hns]
    nlinarith
  intro z hz hd
  obtain ⟨⟨hwH, hwb⟩, hinv, hle, h2⟩ := key z hz hd
  have h0 : ζ + z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos h2)
  have hwρ : ψ z ∈ ball (((0 : ℝ) : ℂ)) (ρ / 2) := by rwa [ofReal_zero]
  have hev : g =ᶠ[𝓝 z] V ∘ ψ := by
    have ho : IsOpen (ball (0 : ℂ) 1 ∩ ball ζ (min ε 1)) := isOpen_ball.inter isOpen_ball
    filter_upwards [ho.mem_nhds ⟨hz, mem_ball.2 hd⟩] with y ⟨hy, hyd⟩
    obtain ⟨⟨hyH, hyb⟩, hyinv, -, -⟩ := key y hy (mem_ball.1 hyd)
    have hmem : ψ y ∈ QuantumZipper.H ∩ ball (((0 : ℝ) : ℂ)) ρ :=
      ⟨hyH, by rw [ofReal_zero]; exact ball_subset_ball (by linarith) hyb⟩
    rw [Function.comp_apply, hVg _ hmem, Function.comp_apply, hyinv]
  obtain ⟨hV1, hV2⟩ := hL _ hwρ
  have him : (0 : ℝ) < (ψ z).im := hwH
  rw [abs_of_pos him] at hV1
  have hψd : HasDerivAt ψ ((I * (-1) * (ζ + z) - I * (ζ - z) * 1) / (ζ + z) ^ 2) z :=
    (((hasDerivAt_id z).const_sub ζ).const_mul I).div ((hasDerivAt_id z).const_add ζ) h0
  have hnorm : ‖(I * (-1) * (ζ + z) - I * (ζ - z) * 1) / (ζ + z) ^ 2‖ ≤ 2 := by
    rw [show I * (-1) * (ζ + z) - I * (ζ - z) * 1 = -(2 * I * ζ) by ring, norm_div, norm_neg,
      norm_mul, norm_mul, norm_I, hζ, norm_pow]
    rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le one_pos h2) 2)]
    simp only [RCLike.norm_ofNat, mul_one]
    nlinarith
  have hVd : DifferentiableAt ℝ V (ψ z) :=
    ((contDiffOn_of_harmonic isOpen_ball hVh).contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by linarith) hwρ))).differentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · have hgz : g z = V (ψ z) := hev.eq_of_nhds
    rw [hgz]
    refine hV1.trans ((mul_le_mul_of_nonneg_left hle hL0).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (rho_pos_of_mem hz).le
  · have hψr := hψd.complexToReal_fderiv
    rw [hev.fderiv_eq, (hVd.hasFDerivAt.comp z hψr).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖((I * (-1) * (ζ + z) - I * (ζ - z) * 1) / (ζ + z) ^ 2) •
        (1 : ℂ →L[ℝ] ℂ)‖ ≤ 2 := by
      rw [norm_smul]
      exact (mul_le_mul hnorm ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_two).trans
        (mul_one _).le
    exact (mul_le_mul hV2 h1 (norm_nonneg _) hL0).trans (by linarith)

/-- **Linear vanishing on a whole annulus at the circle.** -/
theorem exists_circle_bound {r0 : ℝ} (hr0 : r0 < 1) {g : ℂ → ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g {z : ℂ | r0 < ‖z‖ ∧ ‖z‖ < 1})
    (hg0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto g (𝓝[ball 0 1] ζ) (𝓝 0)) :
    ∃ r1 : ℝ, r0 ≤ r1 ∧ 0 ≤ r1 ∧ r1 < 1 ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, r1 < ‖z‖ → ‖z‖ < 1 →
      |g z| ≤ M * rho z ∧ ‖fderiv ℝ g z‖ ≤ M := by
  have h (ζ : sphere (0 : ℂ) 1) := exists_circle_point_bound hr0 hg hg0 (ζ := ζ.1)
    (mem_sphere_zero_iff_norm.1 ζ.2)
  choose ε hε M hM0 hM using h
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover
    (fun ζ : sphere (0 : ℂ) 1 => ball ζ.1 (ε ζ)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hε _)⟩)
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    (isOpen_biUnion fun (i : sphere (0 : ℂ) 1) (_ : i ∈ t) => isOpen_ball) ht
  set r1 := max (max r0 0) (1 - min δ 1) with hr1
  have h1 : r1 < 1 := by
    refine max_lt (max_lt hr0 one_pos) ?_
    have : 0 < min δ 1 := lt_min hδ one_pos
    linarith
  refine ⟨r1, (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), h1, ∑ i ∈ t, M i,
    Finset.sum_nonneg fun i _ => hM0 i, fun z hz1 hz2 => ?_⟩
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hz1
  have hznear : z ∈ thickening δ (sphere (0 : ℂ) 1) := by
    rw [mem_thickening_iff]
    refine ⟨(‖z‖⁻¹ : ℝ) • z, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']
    · have e : z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹ : ℝ) • z := by rw [sub_smul, one_smul]
      have h2 : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ hz0).2 hz2.le
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith),
        neg_sub, sub_mul, inv_mul_cancel₀ hz0.ne', one_mul]
      have h3 : 1 - min δ 1 < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz1
      linarith [min_le_left δ 1]
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hδN hznear)
  obtain ⟨ha, hb⟩ := hM i z (mem_ball_zero_iff.2 hz2) (mem_ball.1 hzi)
  have hsum : M i ≤ ∑ j ∈ t, M j := Finset.single_le_sum (fun j _ => hM0 j) hi
  refine ⟨ha.trans (mul_le_mul_of_nonneg_right hsum ?_), hb.trans hsum⟩
  exact (rho_pos_of_mem (mem_ball_zero_iff.2 hz2)).le

/-- **The cut.** A harmonic function of the window which vanishes on the circle agrees on `Ob` with a
function cut off inside the window. -/
theorem exists_diskCut {O Ob : Window} (hOD : points O ⊆ ball 0 1) (hObO : points Ob ⊆ points O)
    (hclO : closure (points Ob) ∩ ball 0 1 ⊆ points O) {r0 : ℝ} (hr0 : r0 < 1)
    (hann : ∀ z : ℂ, r0 < ‖z‖ → ‖z‖ < 1 → z ∈ points O) {g : ℂ → ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g (points O))
    (hg0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto g (𝓝[ball 0 1] ζ) (𝓝 0)) :
    ∃ G : ℂ → ℝ, DiskCut O G ∧ ∀ z ∈ points Ob, G z = g z := by
  set F : Set ℂ := closedBall 0 r0 ∩ (points O)ᶜ with hF
  have hFc : IsCompact F := (isCompact_closedBall _ _).inter_right O.isOpen.isClosed_compl
  have hdisj : Disjoint F (closure (points Ob)) := by
    refine disjoint_left.2 fun z hzF hzC => hzF.2 (hclO ⟨hzC, ?_⟩)
    exact closedBall_subset_ball hr0 hzF.1
  obtain ⟨δ, hδ, hδd⟩ := hdisj.exists_cthickenings hFc isClosed_closure
  set Ω : Set ℂ := (cthickening δ F)ᶜ with hΩ
  have hΩo : IsOpen Ω := isClosed_cthickening.isOpen_compl
  have hCΩ : closure (points Ob) ⊆ Ω := fun z hz h =>
    hδd.le_bot ⟨h, self_subset_cthickening _ hz⟩
  obtain ⟨χ, hχs, hχr, hχsupp, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hΩo isClosed_closure hCΩ
  have hχ01 (z : ℂ) : |χ z| ≤ 1 := by
    have h := hχr (mem_range_self z)
    rw [abs_of_nonneg h.1]
    exact h.2
  have hχ0 (z : ℂ) (hz : z ∉ Ω) : χ z = 0 := by
    by_contra h
    exact hz (hχsupp ▸ (h : z ∈ Function.support χ))
  have hFnbhd (z : ℂ) (hz : z ∈ F) : thickening δ F ∈ 𝓝 z :=
    isOpen_thickening.mem_nhds (self_subset_thickening hδ F hz)
  have hnF (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hzO : z ∉ points O) : z ∈ F := by
    refine ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun h => hzO ?_), hzO⟩
    exact hann z h (mem_ball_zero_iff.1 hz)
  set G : ℂ → ℝ := fun z => χ z * g z with hG
  have hgc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (points O) := contDiffOn_of_harmonic O.isOpen hg
  have hGs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (ball 0 1) := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hzO : z ∈ points O
    · exact hχs.contDiffAt.mul (hgc.contDiffAt (O.isOpen.mem_nhds hzO))
    · refine contDiffAt_const.congr_of_eventuallyEq (?_ : G =ᶠ[𝓝 z] fun _ => 0)
      filter_upwards [hFnbhd z (hnF z hz hzO)] with y hy
      rw [hG]
      simp only
      rw [hχ0 y fun h => h (thickening_subset_cthickening _ _ hy), zero_mul]
  refine ⟨G, ⟨hGs, ?_, ?_⟩, fun z hz => ?_⟩
  · -- the bounds
    have hga : InnerProductSpace.HarmonicOnNhd g {z : ℂ | r0 < ‖z‖ ∧ ‖z‖ < 1} :=
      hg.mono fun z hz => hann z hz.1 hz.2
    obtain ⟨r1, hr01, hr10, hr11, M, hM0, hM⟩ := exists_circle_bound hr0 hga hg0
    have hsub : closedBall (0 : ℂ) r1 ⊆ ball 0 1 := closedBall_subset_ball hr11
    have hGd : ContinuousOn (fderiv ℝ G) (ball 0 1) :=
      hGs.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
    obtain ⟨B1, hB1⟩ := (isCompact_closedBall (0 : ℂ) r1).exists_bound_of_continuousOn
      (hGs.continuousOn.mono hsub)
    obtain ⟨B2, hB2⟩ := (isCompact_closedBall (0 : ℂ) r1).exists_bound_of_continuousOn
      (hGd.mono hsub)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hχs.continuous_fderiv (by simp)).continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
    have hk : 0 < 1 - r1 ^ 2 := by nlinarith
    set N := M * (1 + C) + |B1| / (1 - r1 ^ 2) + |B2| with hN
    have hq : 0 ≤ |B1| / (1 - r1 ^ 2) := div_nonneg (abs_nonneg _) hk.le
    have hMC : M ≤ M * (1 + C) := le_mul_of_one_le_right hM0 (by linarith)
    refine ⟨N, by positivity, fun z hz => ?_⟩
    have hρ := rho_pos_of_mem hz
    have hzn := mem_ball_zero_iff.1 hz
    rcases le_or_gt ‖z‖ r1 with hle | hlt
    · have hzc : z ∈ closedBall (0 : ℂ) r1 := mem_closedBall_zero_iff.2 hle
      have hρ1 : 1 - r1 ^ 2 ≤ rho z := by
        unfold rho
        nlinarith [norm_nonneg z]
      refine ⟨?_, ?_⟩
      · have h1 : |G z| ≤ |B1| := by
          rw [← Real.norm_eq_abs]
          exact (hB1 z hzc).trans (le_abs_self _)
        have h2 : |B1| ≤ |B1| / (1 - r1 ^ 2) * rho z := by
          have := mul_le_mul_of_nonneg_left hρ1 hq
          rwa [div_mul_cancel₀ _ hk.ne'] at this
        refine h1.trans (h2.trans (mul_le_mul_of_nonneg_right ?_ hρ.le))
        rw [hN]
        linarith [abs_nonneg B2, hMC]
      · refine (hB2 z hzc).trans ((le_abs_self _).trans ?_)
        rw [hN]
        linarith [hMC]
    · obtain ⟨hgb, hgd⟩ := hM z hlt hzn
      have hzO : z ∈ points O := hann z (lt_of_le_of_lt hr01 hlt) hzn
      have hNM : M * (1 + C) ≤ N := by
        rw [hN]
        linarith [abs_nonneg B2]
      refine ⟨?_, ?_⟩
      · have h1 : |G z| ≤ |g z| := by
          rw [hG]
          simp only
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hχ01 z)
        exact h1.trans (hgb.trans (mul_le_mul_of_nonneg_right (hMC.trans hNM) hρ.le))
      · have hd1 : DifferentiableAt ℝ χ z := hχs.differentiable (by simp) z
        have hd2 : DifferentiableAt ℝ g z :=
          (hgc.contDiffAt (O.isOpen.mem_nhds hzO)).differentiableAt (by simp)
        have e : fderiv ℝ G z = χ z • fderiv ℝ g z + g z • fderiv ℝ χ z := fderiv_mul hd1 hd2
        rw [e]
        refine (norm_add_le _ _).trans (le_trans ?_ hNM)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |χ z| * ‖fderiv ℝ g z‖ ≤ M :=
          (mul_le_of_le_one_left (norm_nonneg _) (hχ01 z)).trans hgd
        have hρ1 : rho z ≤ 1 := by
          unfold rho
          nlinarith [norm_nonneg z]
        have h2 : |g z| * ‖fderiv ℝ χ z‖ ≤ M * C :=
          mul_le_mul (hgb.trans (mul_le_of_le_one_right hM0 hρ1))
            (hC z (mem_closedBall_zero_iff.2 hzn.le)) (norm_nonneg _) hM0
        linarith
  · refine ⟨closedBall 0 1 ∩ closure Ω, (isCompact_closedBall _ _).inter_right isClosed_closure,
      ?_, fun z hz hne => ⟨ball_subset_closedBall hz, subset_closure ?_⟩⟩
    · rintro z ⟨⟨-, hzΩ⟩, hz⟩
      by_contra hzO
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hzΩ _ (hFnbhd z (hnF z hz hzO))
      exact hy2 (thickening_subset_cthickening _ _ hy1)
    · by_contra h
      exact hne (by rw [hG]; simp only; rw [hχ0 z h, zero_mul])
  · have : χ z = 1 := (hχ1 z).1 (subset_closure hz)
    rw [hG]
    simp only
    rw [this, one_mul]

/-- **The Markov step.** The field of the disk, read in `Ob`, is equivalent to the field of the
window plus the mean of the disk. -/
theorem equivalent_restrict_disk {O Ob : Window} {M : ℂ → ℝ}
    (hM : LocallyIntegrableOn M (points dWin))
    (hOD : points O ⊆ ball 0 1) (hObO : points Ob ⊆ points O)
    (hclO : closure (points Ob) ∩ ball 0 1 ⊆ points O) {r0 : ℝ} (hr0 : r0 < 1)
    (hann : ∀ z : ℂ, r0 < ‖z‖ → ‖z‖ < 1 → z ∈ points O) (hne : (points Ob).Nonempty) :
    Equivalent ((gffLaw dWin M).map (restrictField Ob))
      ((gffLaw O fun _ => 0).map fun T => restrictField Ob T + regular Ob M) := by
  have hdW : points dWin = ball (0 : ℂ) 1 := N21_1Pair.points_diskWin
  have hdW' : (dWin : Set ℂ) = ball (0 : ℂ) 1 := hdW
  have hWZ : ZBAdmissible dWin := N21_1Pair.diskWin_admissible
  have hOZ : ZBAdmissible O := zbAdmissible_of_subset_disk hOD
  have hOle : O ≤ dWin := fun z hz => by
    change z ∈ (dWin : Set ℂ)
    rw [hdW']
    exact hOD hz
  have hObW : Ob ≤ O := fun z hz => hObO hz
  have hObH : Ob ≤ dWin := hObW.trans hOle
  have := isProbabilityMeasure_gffLaw hWZ hM
  set μ := gffLaw dWin M with hμ
  set A : Fld dWin → Fld dWin := fun T => T - regular dWin M with hAdef
  have hA : IsZeroBoundaryGFF dWin A μ := isZeroBoundaryGFF_gffLaw hWZ hM
  have hAm : Measurable A := hA.measurable
  obtain ⟨G, hGm, hG⟩ := exists_markovMap hOle hWZ
  have hd := hG hA
  set Z : Fld dWin → Fld O := fun T => restrictDist O (G (A T)) with hZdef
  set K : Fld dWin → Fld O := fun T => restrictDist O (A T - G (A T)) with hKdef
  have hZm : Measurable Z := (measurable_restrictDist O).comp (hGm.comp hAm)
  have hsub : Measurable fun T : Fld dWin => A T - G (A T) :=
    measurable_distOn_iff.2 fun φ =>
      ((measurable_distOn_apply φ).comp hAm).sub ((measurable_distOn_apply φ).comp (hGm.comp hAm))
  have hKm : Measurable K := (measurable_restrictDist O).comp hsub
  have hZ : IsZeroBoundaryGFF O Z μ := hd.isZeroBoundaryGFF
  have hind : IndepFun Z K μ := hd.indepFun.comp (measurable_restrictDist O) (measurable_restrictDist O)
  have hrO : Measurable (restrictField (U := O) Ob) := measurable_restrictField hObW
  have : MeasurableAdd₂ (Fld Ob) := measurableAdd₂_fld
  have hΦ : Measurable fun p : Fld O × Fld O => restrictField Ob p.1 + restrictField Ob p.2 :=
    (hrO.comp measurable_fst).add (hrO.comp measurable_snd)
  have hbv := ae_tendsto_markov_sub_frontier hOle
    (by rw [hdW']; exact (convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
    (by
      rw [hdW']
      have : ContractibleSpace (ball (0 : ℂ) 1) :=
        (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
      exact SimplyConnectedSpace.ofContractible _)
    (by
      rw [hdW']
      intro h
      have h2 : (2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [h]; trivial
      rw [mem_ball_zero_iff] at h2
      norm_num at h2) hA hd
  have hfib : ∀ᵐ T ∂μ, Equivalent ((μ.map Z).map fun z => restrictField Ob (z, K T).1 +
      restrictField Ob (z, K T).2) ((μ.map Z).map (restrictField Ob)) := by
    filter_upwards [hd.ae_harmonic, hbv] with T ⟨g, hg, hgT⟩ hT
    have hg0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto g (𝓝[ball 0 1] ζ) (𝓝 0) := by
      intro ζ hζ
      have hfr : ζ ∈ frontier (dWin : Set ℂ) \ closure ((dWin : Set ℂ) \ O) := by
        rw [hdW', frontier_ball (0 : ℂ) one_ne_zero]
        refine ⟨mem_sphere_zero_iff_norm.2 hζ, fun h => ?_⟩
        have hs : ball (0 : ℂ) 1 \ (O : Set ℂ) ⊆ closedBall 0 r0 := fun z hz =>
          mem_closedBall_zero_iff.2 (not_lt.1 fun h =>
            hz.2 (hann z h (mem_ball_zero_iff.1 hz.1)))
        have h2 := mem_closedBall_zero_iff.1 (closure_minimal hs isClosed_closedBall h)
        linarith
      have h := hT g hg hgT ζ hfr
      refine h.mono_left (nhdsWithin_le_of_mem ?_)
      rw [mem_nhdsWithin]
      refine ⟨{z : ℂ | r0 < ‖z‖}, isOpen_lt continuous_const continuous_norm,
        show r0 < ‖ζ‖ by rw [hζ]; exact hr0, fun z hz => ?_⟩
      exact hann z hz.1 (mem_ball_zero_iff.1 hz.2)
    obtain ⟨G', hG'c, hG'eq⟩ := exists_diskCut hOD hObO hclO hr0 hann hg hg0
    have hgc : ContinuousOn g (points O) := continuousOn_of_harmonic hg
    have hG'cont : ContinuousOn G' (points O) := hG'c.smooth.continuousOn.mono hOD
    have hgl : LocallyIntegrableOn g (points Ob) :=
      (hgc.mono hObO).locallyIntegrableOn Ob.isOpen.measurableSet
    have hG'l : LocallyIntegrableOn G' (points O) :=
      hG'cont.locallyIntegrableOn O.isOpen.measurableSet
    have hKT : restrictField Ob (K T) = restrictField Ob (regular O G') := by
      rw [restrictField_of_rep hObW hgl hgT, restrictField_regular hObW hG'l]
      exact regular_congr hgl (hG'l.mono_set hObO) fun z hz => (hG'eq z hz).symm
    have e : (fun z : Fld O => restrictField Ob (z, K T).1 + restrictField Ob (z, K T).2) =
        restrictField Ob ∘ fun z => z + regular O G' := by
      funext z
      simp only [Function.comp, restrictField_add hObW, hKT]
    rw [e, ← Measure.map_map hrO (measurable_add_fld _)]
    exact N25_2.equivalent_map hrO
      (equivalent_shift_disk hOD (hne.mono hObO) hZ hG'c)
  have hmix := equivalent_map_indep hZm hKm hind hΦ hrO hfib
  have hc := N25_2.equivalent_map (measurable_add_fld (regular Ob M)) hmix
  have hsplit : ∀ T, restrictField Ob T =
      restrictField Ob (Z T) + restrictField Ob (K T) + regular Ob M := fun T => by
    rw [← restrictField_add hObW, restrictField_eq hObW, restrictField_eq hObH]
    have hZK : Z T + K T = restrictDist O (A T) := by
      simp only [hZdef, hKdef]
      rw [← N25_2.restrictDist_add, add_sub_cancel]
    rw [hZK, N25_2.restrictDist_restrictDist hObW hOle, ← restrictField_regular hObH hM,
      restrictField_eq hObH, ← N25_2.restrictDist_add]
    simp only [hAdef, sub_add_cancel]
  have hS : Measurable fun T => restrictField Ob (Z T) + restrictField Ob (K T) :=
    (hrO.comp hZm).add (hrO.comp hKm)
  have eL : (μ.map fun T => restrictField Ob (Z T) + restrictField Ob (K T)).map
      (· + regular Ob M) = μ.map (restrictField Ob) := by
    rw [Measure.map_map (measurable_add_fld _) hS]
    exact congrArg (fun f => μ.map f) (funext fun T => (hsplit T).symm)
  have eR : ((μ.map Z).map (restrictField Ob)).map (· + regular Ob M) =
      (gffLaw O fun _ => 0).map fun T => restrictField Ob T + regular Ob M := by
    rw [map_eq_gffLaw_zero hOZ hZ, Measure.map_map (measurable_add_fld _) hrO]
    rfl
  rw [eL, eR] at hc
  exact hc

/-- **The comparison.** The fields of the disk and of the window, with means which differ by a
harmonic function of the window vanishing on the circle, are equivalent in `Ob`. -/
theorem equivalent_disk_window {O Ob : Window} {M m : ℂ → ℝ}
    (hM : LocallyIntegrableOn M (points dWin))
    (hOD : points O ⊆ ball 0 1) (hObO : points Ob ⊆ points O)
    (hclO : closure (points Ob) ∩ ball 0 1 ⊆ points O) {r0 : ℝ} (hr0 : r0 < 1)
    (hann : ∀ z : ℂ, r0 < ‖z‖ → ‖z‖ < 1 → z ∈ points O) (hne : (points Ob).Nonempty)
    (hMc : ContinuousOn M (points O)) (hmc : ContinuousOn m (points O))
    (hd : InnerProductSpace.HarmonicOnNhd (fun z => m z - M z) (points O))
    (hd0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto (fun z => m z - M z) (𝓝[ball 0 1] ζ) (𝓝 0)) :
    Equivalent ((gffLaw O m).map (restrictField Ob)) ((gffLaw dWin M).map (restrictField Ob)) := by
  have hOZ : ZBAdmissible O := zbAdmissible_of_subset_disk hOD
  have hObW : Ob ≤ O := fun z hz => hObO hz
  have hrO : Measurable (restrictField (U := O) Ob) := measurable_restrictField hObW
  have hΦ : Measurable fun T : Fld O => restrictField Ob T + regular Ob M :=
    (measurable_add_fld _).comp hrO
  have := isProbabilityMeasure_gffLaw hOZ (m := fun _ => 0) locallyIntegrableOn_zero
  have hZ := isZeroBoundaryGFF_gffLaw_zero hOZ
  have hml : LocallyIntegrableOn m (points O) := hmc.locallyIntegrableOn O.isOpen.measurableSet
  -- the field of the window with mean `m`
  have hWm : (gffLaw O m).map (restrictField Ob) =
      (gffLaw O fun _ => 0).map fun T => restrictField Ob T + regular Ob m := by
    have h0 := isZeroBoundaryGFF_gffLaw hOZ hml
    have hm0 : Measurable fun T : Fld O => T - regular O m := h0.measurable
    have hΨ : Measurable fun T : Fld O => restrictField Ob T + regular Ob m :=
      (measurable_add_fld _).comp hrO
    rw [← map_eq_gffLaw_zero hOZ h0, Measure.map_map hΨ hm0]
    refine congrArg (fun f => (gffLaw O m).map f) (funext fun T => ?_)
    simp only [Function.comp]
    rw [← restrictField_regular hObW hml, ← restrictField_add hObW, sub_add_cancel]
  -- the shift by the difference
  obtain ⟨G', hG'c, hG'eq⟩ := exists_diskCut hOD hObO hclO hr0 hann hd hd0
  have hG'l : LocallyIntegrableOn G' (points O) :=
    (hG'c.smooth.continuousOn.mono hOD).locallyIntegrableOn O.isOpen.measurableSet
  have hdl : LocallyIntegrableOn (fun z => m z - M z) (points Ob) :=
    ((hmc.sub hMc).mono hObO).locallyIntegrableOn Ob.isOpen.measurableSet
  have key : (fun T : Fld O => restrictField Ob T + regular Ob m) =
      (fun T : Fld O => restrictField Ob T + regular Ob M) ∘ fun T => T + regular O G' := by
    funext T
    simp only [Function.comp]
    rw [restrictField_add hObW, restrictField_regular hObW hG'l,
      regular_congr (hG'l.mono_set hObO) hdl hG'eq, add_assoc,
      regular_add_sub (hmc.mono hObO) (hMc.mono hObO)]
  have h := N25_2.equivalent_map hΦ (equivalent_shift_disk hOD (hne.mono hObO) hZ hG'c)
  rw [Measure.map_id, Measure.map_map hΦ (measurable_add_fld _), ← key, ← hWm] at h
  have h' := equivalent_restrict_disk hM hOD hObO hclO hr0 hann hne
  exact ⟨h.1.trans h'.2, h'.1.trans h.2⟩

#print axioms equivalent_disk_window

end IGBlueprint.Lib.N79_2
