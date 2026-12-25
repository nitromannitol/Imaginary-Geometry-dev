import IGBlueprint.Fields

/-!
# The Green form does not see the closure of a removed set

A test function which vanishes on `S` vanishes on the closure of `S`, and cutting off its small
values gives test functions off the closure which converge to it, with no more energy in the
limit. Hence `greenCov (A \ S) = greenCov (A \ closure S)` for all sets `A` and `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology QuantumZipper
open scoped Real ContDiff ENNReal

namespace IGBlueprint.PrintedIV.Holes

theorem dirichletEnergyOn_eq {D : Set ℂ} {f : ℂ → ℝ} (hf : tsupport f ⊆ D) :
    dirichletEnergyOn D f = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
  unfold dirichletEnergyOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  rw [fderiv_of_notMem_tsupport ℝ fun h => hz (hf h), norm_zero, zero_pow two_ne_zero]

theorem int_sq_fderiv {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
  have hcont : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 := (hf.continuous_fderiv (by simp)).norm.pow 2
  exact hcont.integrable_of_hasCompactSupport
    ((hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp))

theorem energy_pos {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hne : f ≠ 0) :
    0 < ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
  have hcont : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 := (hf.continuous_fderiv (by simp)).norm.pow 2
  have hi : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 :=
    hcont.integrable_of_hasCompactSupport ((hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp))
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => hne ?_
  have h1 : (fun z => ‖fderiv ℝ f z‖ ^ 2) = fun _ => 0 :=
    ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1 h0.symm |> fun h =>
      (hcont.ae_eq_iff_eq volume continuous_const).1 h)
  have h2 : ∀ z, fderiv ℝ f z = 0 := fun z => by
    have := congrFun h1 z
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have h3 : ∀ z w, f z = f w := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hf.differentiable (by simp)) h2
  funext z
  obtain ⟨w, hw⟩ : ∃ w, w ∉ tsupport f := by
    by_contra h
    push Not at h
    exact noncompact_univ ℂ (hc.isCompact.of_isClosed_subset isClosed_univ fun z _ => h z)
  exact (h3 z w).trans (image_eq_zero_of_notMem_tsupport hw)

theorem exists_cut1 : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ (∀ x, |x| ≤ 1 → β x = 1) ∧
    (∀ x, 2 ≤ |x| → β x = 0) ∧ ∀ x, β x ∈ Icc (0:ℝ) 1 := by
  set b : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩ with hb
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x hx => b.one_of_mem_closedBall ?_,
    fun x hx => b.zero_of_le_dist ?_, fun x => ⟨b.nonneg, b.le_one⟩⟩
  · show dist x 0 ≤ 1
    rwa [dist_zero_right, Real.norm_eq_abs]
  · show (2:ℝ) ≤ dist x 0
    rwa [dist_zero_right, Real.norm_eq_abs]

set_option maxHeartbeats 1000000 in
theorem dualNormSq_closure (A S : Set ℂ) (μ : Measure ℂ) [IsFiniteMeasureOnCompacts μ] :
    dualNormSq (A \ S) (zeroSpace (A \ S)) μ =
      dualNormSq (A \ closure S) (zeroSpace (A \ closure S)) μ := by
  have hsub : A \ closure S ⊆ A \ S := sdiff_subset_sdiff_right subset_closure
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_le fun f hf => ?_)
  swap
  · refine le_iSup₂_of_le f ⟨⟨hf.1.1, hf.1.2.1, hf.1.2.2.trans hsub⟩, ?_⟩ (le_of_eq ?_)
    · rw [dirichletEnergyOn_eq (hf.1.2.2.trans hsub), ← dirichletEnergyOn_eq hf.1.2.2]; exact hf.2
    · rw [dirichletEnergyOn_eq hf.1.2.2, dirichletEnergyOn_eq (hf.1.2.2.trans hsub)]
  obtain ⟨⟨hfs, hfc, hft⟩, hfe⟩ := hf
  rw [dirichletEnergyOn_eq hft] at hfe ⊢
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∫ z, ‖fderiv ℝ f z‖ ^ 2 := ⟨_, rfl⟩
  rw [← hE] at hfe ⊢
  have hpi := Real.pi_pos
  by_cases hI : ∫ x, f x ∂μ = 0
  · rw [hI]; simp
  obtain ⟨β, hbs, hbc, hb1, hb0, hbm⟩ := exists_cut1
  obtain ⟨C, hC⟩ := (hbs.continuous_deriv (by simp)).bounded_above_of_compact_support hbc.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have he0 : ∀ n, 0 < e n := fun n => by rw [he]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ → ℝ, θ = fun n t => t * (1 - β (t / e n)) := ⟨_, rfl⟩
  have hθs : ∀ n, ContDiff ℝ ∞ (θ n) := fun n => by
    rw [hθ]; exact contDiff_id.mul (contDiff_const.sub (hbs.comp (contDiff_id.div_const _)))
  have hnorm : ∀ n t, ‖t / e n‖ = |t| / e n := fun n t => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (he0 n)]
  have hθ0 : ∀ n t, |t| ≤ e n → θ n t = 0 := fun n t ht => by
    have : β (t / e n) = 1 := hb1 _ (by rw [← Real.norm_eq_abs, hnorm, div_le_one (he0 n)]; exact ht)
    simp only [hθ, this, sub_self, mul_zero]
  have hθid : ∀ n t, 2 * e n ≤ |t| → θ n t = t := fun n t ht => by
    have : β (t / e n) = 0 := hb0 _ (by rw [← Real.norm_eq_abs, hnorm, le_div_iff₀ (he0 n)]; exact ht)
    simp only [hθ, this, sub_zero, mul_one]
  have hθle : ∀ n t, |θ n t| ≤ |t| := fun n t => by
    simp only [hθ, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [(hbm (t / e n)).2]
    · linarith [(hbm (t / e n)).1]
  have hθd : ∀ n t, ‖deriv (θ n) t‖ ≤ 1 + 2 * C := by
    intro n t
    have h1 : HasDerivAt (fun t => β (t / e n)) (deriv β (t / e n) * (1 / e n)) t :=
      ((hbs.differentiable (by simp)) (t / e n)).hasDerivAt.comp t ((hasDerivAt_id t).div_const (e n))
    have h2 : HasDerivAt (θ n) (1 * (1 - β (t / e n)) + t * -(deriv β (t / e n) * (1 / e n))) t :=
      by rw [hθ]; exact (hasDerivAt_id t).mul (h1.const_sub 1)
    rw [h2.deriv, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hbm (t / e n)).2], by linarith [(hbm (t / e n)).1]⟩
    · rw [show t * -(deriv β (t / e n) * (1 / e n)) = -((t / e n) * deriv β (t / e n)) by ring, norm_neg,
        norm_mul]
      by_cases h : ‖t / e n‖ ≤ 2
      · exact mul_le_mul h (hC _) (norm_nonneg _) zero_le_two
      · have : deriv β (t / e n) = 0 := by
          have h2 : β =ᶠ[𝓝 (t / e n)] fun _ => 0 := by
            have : ∀ᶠ x in 𝓝 (t / e n), 2 < ‖x‖ := continuous_norm.tendsto _ |>.eventually_const_lt (not_le.1 h)
            filter_upwards [this] with x hx using hb0 x (by rw [← Real.norm_eq_abs]; exact hx.le)
          rw [h2.deriv_eq, deriv_const]
        rw [this, norm_zero, mul_zero]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ → ℝ, ∀ n, g n = θ n ∘ f := ⟨fun n => θ n ∘ f, fun _ => rfl⟩
  have hgv : ∀ n z, g n z = θ n (f z) := fun n z => congrFun (hg n) z
  have hgs : ∀ n, ContDiff ℝ ∞ (g n) := fun n => by rw [hg]; exact (hθs n).comp hfs
  have hθz : ∀ n, θ n 0 = 0 := fun n => hθ0 n 0 (by rw [abs_zero]; exact (he0 n).le)
  have hgc : ∀ n, HasCompactSupport (g n) := fun n => by rw [hg]; exact hfc.comp_left (hθz n)
  have hgt : ∀ n, tsupport (g n) ⊆ A \ closure S := by
    intro n z hz
    have h1 : tsupport (g n) ⊆ tsupport f := by rw [hg]; exact tsupport_comp_subset (hθz n) f
    refine ⟨(hft (h1 hz)).1, fun hzS => ?_⟩
    have hfz : f z = 0 := by
      have hcl : IsClosed {w | f w = 0} := isClosed_eq hfs.continuous continuous_const
      refine closure_minimal (fun w hw => ?_) hcl hzS
      exact image_eq_zero_of_notMem_tsupport fun c => (hft c).2 hw
    have h2 : g n =ᶠ[𝓝 z] 0 := by
      have : ∀ᶠ w in 𝓝 z, |f w| < e n :=
        (hfs.continuous.abs.tendsto z).eventually_lt_const (by rw [hfz, abs_zero]; exact he0 n)
      filter_upwards [this] with w hw using (hgv n w).trans (hθ0 n _ hw.le)
    exact (notMem_tsupport_iff_eventuallyEq.2 h2) hz
  have he' : Tendsto e atTop (𝓝 0) := by rw [he]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hev : ∀ t : ℝ, t ≠ 0 → ∀ᶠ n in atTop, 4 * e n < |t| := fun t ht => by
    have : Tendsto (fun n => 4 * e n) atTop (𝓝 (4 * 0)) := he'.const_mul 4
    rw [mul_zero] at this
    exact this.eventually_lt_const (abs_pos.2 ht)
  have hint : Integrable f μ := hfs.continuous.integrable_of_hasCompactSupport hfc
  have t1 : Tendsto (fun n => ∫ z, g n z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun n => (hgs n).continuous.aestronglyMeasurable) hint.norm
      (fun n => ae_of_all _ fun z => by rw [hgv, Real.norm_eq_abs, Real.norm_eq_abs]; exact hθle n (f z))
      (ae_of_all _ fun z => ?_)
    by_cases h : f z = 0
    · simp only [hgv, h, hθz]; exact tendsto_const_nhds
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev _ h] with n hn
      exact ((hgv n z).trans (hθid n _ (by linarith [he0 n]))).symm
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℝ, F = {z | f z = 0}ᶜ.indicator fun z => ‖fderiv ℝ f z‖ ^ 2 := ⟨_, rfl⟩
  have hEi := int_sq_fderiv hfs hfc
  have t2 : Tendsto (fun n => ∫ z, ‖fderiv ℝ (g n) z‖ ^ 2) atTop (𝓝 (∫ z, F z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => (1 + 2 * C) ^ 2 * ‖fderiv ℝ f z‖ ^ 2)
      (fun n => (((hgs n).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
      (hEi.const_mul _) (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · have hd : fderiv ℝ (g n) z = deriv (θ n) (f z) • fderiv ℝ f z := by
        rw [hg]
        exact (((hθs n).differentiable (by simp) (f z)).hasDerivAt.comp_hasFDerivAt z
          ((hfs.differentiable (by simp)) z).hasFDerivAt).fderiv
      rw [Real.norm_of_nonneg (sq_nonneg _), hd, norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hθd n _) 2) (sq_nonneg _)
    · by_cases h : f z = 0
      · rw [hF, indicator_of_notMem (by simpa using h)]
        refine tendsto_const_nhds.congr fun n => ?_
        have h2 : g n =ᶠ[𝓝 z] 0 := by
          have : ∀ᶠ w in 𝓝 z, |f w| < e n :=
            (hfs.continuous.abs.tendsto z).eventually_lt_const (by rw [h, abs_zero]; exact he0 n)
          filter_upwards [this] with w hw using (hgv n w).trans (hθ0 n _ hw.le)
        rw [h2.fderiv_eq]
        simp
      · rw [hF, indicator_of_mem (by simpa using h)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev _ h] with n hn
        have h2 : g n =ᶠ[𝓝 z] f := by
          have : ∀ᶠ w in 𝓝 z, 2 * e n < |f w| :=
            (hfs.continuous.abs.tendsto z).eventually_const_lt (by linarith [he0 n])
          filter_upwards [this] with w hw using (hgv n w).trans (hθid n _ hw.le)
        rw [h2.fderiv_eq]
  have hFE : ∫ z, F z ≤ E := by
    rw [hE, hF]
    exact integral_mono_of_nonneg (ae_of_all _ fun z => indicator_nonneg (fun _ _ => sq_nonneg _) _) hEi
      (ae_of_all _ fun z => indicator_le_self' (fun _ _ => sq_nonneg _) _)
  -- the quotients of the cut functions
  refine le_of_forall_lt fun c hc => ?_
  have hc' : c ≠ ⊤ := hc.ne_top
  set q := c.toReal with hq
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hE0 : 0 < E := pos_of_mul_pos_right hfe (by positivity)
  have hqI : q * ((2 * π)⁻¹ * E) < (∫ x, f x ∂μ) ^ 2 := by
    rw [← lt_div_iff₀ hfe]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hc').1 hc
  have t3 : Tendsto (fun n => (∫ z, g n z ∂μ) ^ 2 - q * ((2 * π)⁻¹ * ∫ z, ‖fderiv ℝ (g n) z‖ ^ 2)) atTop
      (𝓝 ((∫ z, f z ∂μ) ^ 2 - q * ((2 * π)⁻¹ * ∫ z, F z))) :=
    (t1.pow 2).sub ((t2.const_mul _).const_mul q)
  have hlim : 0 < (∫ z, f z ∂μ) ^ 2 - q * ((2 * π)⁻¹ * ∫ z, F z) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFE (by positivity : 0 ≤ (2 * π)⁻¹)) hq0
    linarith
  obtain ⟨n, hn, hn1⟩ := ((t3.eventually_const_lt hlim).and (t1.eventually_ne hI)).exists
  have hne : g n ≠ 0 := fun h => hn1 (by simp [h])
  have hpos : 0 < (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ (g n) z‖ ^ 2 :=
    mul_pos (by positivity) (energy_pos (hgs n) (hgc n) hne)
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (g n) ⟨⟨hgs n, hgc n, hgt n⟩, ?_⟩ le_rfl)
  · rw [dirichletEnergyOn_eq (hgt n), ENNReal.lt_ofReal_iff_toReal_lt hc', ← hq, lt_div_iff₀ hpos]
    linarith
  · rw [dirichletEnergyOn_eq (hgt n)]; exact hpos

/-- **The Green form does not see the closure of a removed set.** -/
theorem greenCov_closure (A S : Set ℂ) {ρ σ : ℂ → ℝ} (hρ : Continuous ρ) (hσ : Continuous σ) :
    greenCov (A \ S) ρ σ = greenCov (A \ closure S) ρ σ := by
  have hfin : ∀ ψ : ℂ → ℝ, Continuous ψ → IsFiniteMeasureOnCompacts (volume.withDensity fun z => ENNReal.ofReal (ψ z)) :=
    fun ψ hψ => by
      have : IsLocallyFiniteMeasure (volume.withDensity fun z => ENNReal.ofReal (ψ z)) :=
        IsLocallyFiniteMeasure.withDensity_ofReal hψ
      infer_instance
  have h1 := hfin ρ hρ
  have h2 := hfin σ hσ
  have h3 := hfin (fun z => -ρ z) hρ.neg
  have h4 := hfin (fun z => -σ z) hσ.neg
  have key : ∀ (μ ν : Measure ℂ) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν],
      dualCov (A \ S) (zeroSpace (A \ S)) μ ν = dualCov (A \ closure S) (zeroSpace (A \ closure S)) μ ν := by
    intro μ ν _ _
    have : IsFiniteMeasureOnCompacts (μ + ν) := ⟨fun K hK => by
      rw [Measure.add_apply]; exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
    unfold dualCov
    rw [dualNormSq_closure A S μ, dualNormSq_closure A S ν, dualNormSq_closure A S (μ + ν)]
  show zeroGFFTestCov (A \ S) ρ σ = zeroGFFTestCov (A \ closure S) ρ σ
  unfold zeroGFFTestCov testMeasPos testMeasNeg
  rw [key, key, key, key]

end IGBlueprint.PrintedIV.Holes
