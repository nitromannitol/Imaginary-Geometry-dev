import IGBlueprint.Lib.N39_3FinTrc

/-!
# Node 39.3: the trace step

`traceStep : TraceStep`, from the parts in `N39_3FinTrc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_2Fin (mem_base)
open IGBlueprint.Lib.N25_2 (prof integral_prof_one_pos)

variable {D U : Window}

/-- The pairing bound for one orthonormal family. -/
theorem family_le (hD : Bornology.IsBounded (points D)) (hne : (points D).Nonempty) (hU : U ≤ D) {J : Set ℂ}
    (hUJ : points U = points D \ J) {χ : ℂ → ℝ} (hχ : smooth χ) (hχc : HasCompactSupport χ) (hχJ : Disjoint (tsupport χ) J)
    {m : ℕ} (ψ : Fin m → Test D) (hψ : ∀ i, ∀ x ∈ tsupport (ψ i), χ x = 1)
    (hG : ∀ u, greenCov (points D) (cmb ψ u) (cmb ψ u) ≤ ∑ i, u i ^ 2) {T : ℝ}
    (hT : ∀ (n : ℕ) (e : Fin n → EH D) (u : Fin n → ℕ → zsSub (D : Set ℂ)) (w gh : Fin n → ℂ → ℝ), Orthonormal ℝ e →
      (∀ l, Tendsto (fun k => gradLin D (u l k)) atTop (𝓝 (e l))) → (∀ l, MemLp (w l) 2) →
      (∀ l, ∀ᵐ y, y ∈ points U → w l y = gh l y) → (∀ l, ∀ᵐ y, y ∉ points D → w l y = 0) →
      (∀ l (y : ℂ) (δ : ℝ), 0 < δ → closedBall y δ ⊆ points U →
        Tendsto (fun k => avg (u l k).1 y δ) atTop (𝓝 (gh l y * ∫ z, prof 1 z))) →
      ∑ l, ∫ z, w l z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 ≤ T) :
    ∑ i, (greenCov (points D) (ψ i) (ψ i) - greenCov (points U) (ψ i) (ψ i)) ≤ (2 * π)⁻¹ * (2 * T) := by
  have hA := adm_bdd hD
  refine (Finset.sum_le_sum fun i _ => cov_sub_le hA hne hU (ψ i)).trans (hs_le _ _ fun n e he heM => ?_)
  have hex : ∀ l, ∃ u : ℕ → zsSub (D : Set ℂ), Tendsto (fun k => gradLin D (u k)) atTop (𝓝 (e l)) := by
    intro l
    obtain ⟨x, hx, hxl⟩ := mem_closure_iff_seq_limit.1 (denseRange_gradLin D (e l))
    choose u hu using hx
    exact ⟨u, by simpa only [hu] using hxl⟩
  choose u hu using hex
  choose w gh h1 h2 h3 h4 h5 h6 using fun l => lim_rep hD hne hU (heM l) (hu l)
  have hTT := hT n e u w gh he hu h1 h4 h5 h6
  obtain ⟨b, hb⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  have hDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  let X : Fin n → ℕ → zsSub (D : Set ℂ) := fun l k => ⟨fun z => χ z * (u l k).1 z, mul_zs hχ (u l k).2⟩
  let Y : Fin n → ℕ → zsSub (D : Set ℂ) := fun l k => ⟨fun z => χ z ^ 2 * (u l k).1 z, mul_zs (hχ.pow 2) (u l k).2⟩
  have g1 : Tendsto (fun k => ∑ l, ∑ i, ⟪rz (ψ i), gradLin D (u l k)⟫ ^ 2) atTop (𝓝 (∑ l, ∑ i, ⟪rz (ψ i), e l⟫ ^ 2)) :=
    tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun i _ => (tendsto_const_nhds.inner (hu l)).pow 2
  have g2 : ∀ k, ∑ l, ∑ i, ⟪rz (ψ i), gradLin D (u l k)⟫ ^ 2 ≤ ∑ l, (⟪gradLin D (u l k), gradLin D (Y l k)⟫ +
      (2 * π)⁻¹ * (2 * (∫ z, w l z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2) + 2 * b ^ 2 * ∫ z, ((u l k).1 z - w l z) ^ 2)) := by
    intro k
    refine Finset.sum_le_sum fun l _ => ?_
    have e1 : ∀ i, ⟪rz (ψ i), gradLin D (u l k)⟫ = ⟪rz (ψ i), gradLin D (X l k)⟫ := by
      intro i
      rw [rz_inner hA hne, rz_inner hA hne]
      refine integral_congr_ae (.of_forall fun z => ?_)
      change (u l k).1 z * ψ i z = χ z * (u l k).1 z * ψ i z
      by_cases hz : z ∈ tsupport (ψ i)
      · rw [hψ i z hz, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
    simp only [e1]
    refine (bessel hA hne ψ hG _).trans ?_
    have e2 : ‖gradLin D (X l k)‖ ^ 2 = ⟪gradLin D (u l k), gradLin D (Y l k)⟫ +
        (2 * π)⁻¹ * ∫ z, (u l k).1 z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 := by
      rw [lin_norm, lin_inner, ← mul_add]
      congr 1
      exact cut_en hχ (u l k).2.1 (u l k).2.2.1
    rw [e2]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sq_le_lim (zs_memLp (u l k).2) (h1 l) (fun _ => sq_nonneg _)
      (fun z => pow_le_pow_left₀ (norm_nonneg _) (hb z) 2) (hDχ.norm.pow 2)
  have g3 : Tendsto (fun k => ∑ l, (⟪gradLin D (u l k), gradLin D (Y l k)⟫ +
      (2 * π)⁻¹ * (2 * (∫ z, w l z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2) + 2 * b ^ 2 * ∫ z, ((u l k).1 z - w l z) ^ 2))) atTop
      (𝓝 (∑ l, (0 + (2 * π)⁻¹ * (2 * (∫ z, w l z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2) + 2 * b ^ 2 * 0)))) :=
    tendsto_finsetSum _ fun l _ => (cut_lim hD hU hUJ hχ hχc hχJ (heM l) (hu l)).add
      ((tendsto_const_nhds.add ((h2 l).const_mul _)).const_mul _)
  refine (le_of_tendsto_of_tendsto' g1 g3 g2).trans ?_
  simp only [mul_zero, add_zero, zero_add, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTT (by norm_num)) (by positivity)

/-- **A fork of small cost.** -/
theorem traceStep : TraceStep := by
  intro V A O hVA hAO
  have hA := hVA.2.1
  obtain ⟨c₁, hc₁, hhit⟩ := hit O.hi
  obtain ⟨C, hC, hbump⟩ := bump_bound A hA
  obtain ⟨S, hS, hS0, hS1, CS, hCS, hSd⟩ := exists_step
  set m₀ := ∫ z, prof 1 z with hm₀
  have hm0 : 0 < m₀ := integral_prof_one_pos
  set K := C * (2 * π) / m₀ ^ 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min c₁ (2 * π / (16 * K * CS ^ 2)), lt_min hc₁ (by positivity), fun g hg hgc hgO J hJ hJ0 hJV hcost => ?_⟩
  have hc1 : cost g J ≤ ENNReal.ofReal c₁ := hcost.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hc2 : cost g J ≤ ENNReal.ofReal (2 * π / (16 * K * CS ^ 2)) := hcost.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hhalf := hhit g hg hgc (hgO.trans fun z hz => by
    rw [mem_ball, dist_zero_right]; exact (mem_base.1 hz).2) J hc1
  refine ⟨hhalf, fun m ψ N hN hgN hψN hG => ?_⟩
  have hD : Bornology.IsBounded (points A.base) := isBounded_iff_forall_norm_le.2 ⟨A.hi, fun _ hv => (mem_base.1 hv).2.le⟩
  have hJD : J ⊆ points A.base := fun z hz => by
    have := mem_base.1 (hJV hz)
    exact mem_base.2 ⟨hVA.2.2.1.trans this.1, this.2.trans hVA.2.2.2⟩
  have hne : (points A.base).Nonempty := hJ0.mono hJD
  let U : Window := win (points A.base \ J)
  have hUJ : points U = points A.base \ J := (A.base.isOpen.sdiff hJ.isClosed).interior_eq
  have hU : U ≤ A.base := fun z hz => (hUJ ▸ hz : z ∈ points A.base \ J).1
  let χ : ℂ → ℝ := S ∘ g
  have hχ : smooth χ := hS.comp hg
  have hχc : HasCompactSupport χ := hgc.comp_left (hS0 0 (by norm_num))
  have hnear : ∀ z ∈ J, χ =ᶠ[𝓝 z] 0 := fun z hz => by
    filter_upwards [(hg.continuous.isOpen_preimage _ isOpen_Iio).mem_nhds (show g z ∈ Iio (1 / 2) from hhalf z hz)] with x hx
    exact hS0 _ (le_of_lt hx)
  have hχJ : Disjoint (tsupport χ) J := Set.disjoint_left.2 fun z hz hzJ => notMem_tsupport_iff_eventuallyEq.2 (hnear z hzJ) hz
  have hdχ : ∀ z, ‖fderiv ℝ χ z‖ ≤ CS * ‖fderiv ℝ g z‖ := by
    intro z
    have h1 : HasFDerivAt χ (deriv S (g z) • fderiv ℝ g z) z :=
      ((hS.differentiable (by simp)) (g z)).hasDerivAt.comp_hasFDerivAt z ((hg.differentiable (by simp)) z).hasFDerivAt
    rw [h1.fderiv, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hSd _) (norm_nonneg _)
  have hDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hDg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  obtain ⟨b, hb⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous hDχ
  have hmain := family_le hD hne hU hUJ hχ hχc hχJ ψ (fun i x hx => by
    change S (g x) = 1
    rw [hgN (hψN i hx)]; exact hS1) hG (T := K * CS ^ 2 * (2 * π / (16 * K * CS ^ 2))) ?_
  · rw [hUJ] at hmain
    refine hmain.trans (le_of_eq ?_)
    field_simp
    norm_num
  intro n e u w gh he hu hw hae hzero hval
  have hint : ∀ l, Integrable fun z => w l z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 := fun l => by
    refine ((hw l).integrable_sq.mul_const (b ^ 2)).mono' (((hw l).1.pow 2).mul (hDχ.norm.pow 2).aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2) (sq_nonneg _)
  rw [← integral_finsetSum _ fun l _ => hint l, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun l _ => hint l)
      (.of_forall fun z => Finset.sum_nonneg fun l _ => by positivity),
    ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_right hc2 _)
  rw [cost, ← lintegral_const_mul _ (show Measurable fun w => ‖fderiv ℝ g w‖ₑ ^ 2 * lam J w from
    (hDg.enorm.measurable.pow_const 2).mul (measurable_lam J))]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_all_iff.2 hae, ae_all_iff.2 hzero] with y hy1 hy2
  by_cases hyJ : y ∈ J
  · have h1 : fderiv ℝ χ y = 0 := by
      rw [(hnear y hyJ).fderiv_eq]; exact fderiv_const_apply 0
    simp [h1]
  by_cases hyD : y ∈ points A.base
  swap
  · simp [fun l => hy2 l hyD]
  obtain ⟨δ, hδ, hB, Λ, hΛ0, hΛ, hav⟩ := hbump J hJ hJ0 y ⟨hyD, hyJ⟩
  have h1 := values_le he hu (mul_nonneg hC.le hΛ0) hav fun l => hval l y δ hδ (hUJ ▸ hB)
  have h2 : ∑ l, w l y ^ 2 ≤ K * Λ := by
    have h3 : ∑ l, (gh l y * m₀) ^ 2 = (∑ l, w l y ^ 2) * m₀ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by rw [hy1 l (hUJ ▸ ⟨hyD, hyJ⟩), mul_pow]
    rw [h3] at h1
    rw [hK, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h4 : ∑ l, w l y ^ 2 * ‖fderiv ℝ χ y‖ ^ 2 ≤ K * CS ^ 2 * (‖fderiv ℝ g y‖ ^ 2 * Λ) := by
    rw [← Finset.sum_mul]
    calc _ ≤ K * Λ * (CS * ‖fderiv ℝ g y‖) ^ 2 := mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) (hdχ y) 2)
          (sq_nonneg _) (by positivity)
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal h4).trans ?_
  have h5 : ENNReal.ofReal (‖fderiv ℝ g y‖ ^ 2 * Λ) = ‖fderiv ℝ g y‖ₑ ^ 2 * ENNReal.ofReal Λ := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [ENNReal.ofReal_mul (p := K * CS ^ 2) (by positivity), h5]
  gcongr

end IGBlueprint.Lib.N39_3Fin
