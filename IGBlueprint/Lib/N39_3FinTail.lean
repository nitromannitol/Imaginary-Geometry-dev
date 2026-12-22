import IGBlueprint.Lib.N39_3FinOp

/-!
# Node 39.3: the cut operator is of Hilbert and Schmidt type off the obstacle

`avg_sq`: an average over a disc is bounded by the energy. `tail`: the square norms of the cut vectors of an orthonormal family of
vectors orthogonal to the tests off `E` have a sum which is bounded by a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N25_2 (prof integral_prof_one_pos)
open IGBlueprint.Lib.N25_2 (integrable_norm_fderiv_sq)

variable {D U : Window}

theorem avg_sq (hD : Bornology.IsBounded (points D)) {δ : ℝ} (hδ : 0 < δ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ∀ v ∈ zeroSpace (D : Set ℂ),
    avg v y δ ^ 2 ≤ B * ∫ z, ‖fderiv ℝ v z‖ ^ 2 := by
  obtain ⟨P, hP, hPu⟩ := poinc hD
  refine ⟨(δ⁻¹) ^ 2 * (P * pnorm), mul_nonneg (sq_nonneg _) (mul_nonneg hP.le pnorm_nonneg), fun y v hv => ?_⟩
  have hc := hv.1.continuous
  have hE0 : 0 ≤ ∫ z, ‖fderiv ℝ v z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  set E := P * ∫ z, ‖fderiv ℝ v z‖ ^ 2 with hE
  have hEn : 0 ≤ E := mul_nonneg hP.le hE0
  have h1 := prof_cs (F := fun z => |v z|) hc.abs (fun z => abs_nonneg _) hEn (by simpa only [sq_abs] using sq_int hc hv.2.1)
    (by simpa only [sq_abs] using hPu v hv) y hδ
  have h2 : ‖avg v y δ‖ₑ ≤ ENNReal.ofReal (δ⁻¹ * √(E * pnorm)) := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (le_of_eq (lintegral_congr fun w => ?_)) h1)
    rw [← ofReal_norm, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (N25_2.prof_nonneg _ _)]
  have h3 : |avg v y δ| ≤ δ⁻¹ * √(E * pnorm) := by
    rw [← ofReal_norm, Real.norm_eq_abs] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  calc avg v y δ ^ 2 = |avg v y δ| ^ 2 := (sq_abs _).symm
    _ ≤ (δ⁻¹ * √(E * pnorm)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hEn pnorm_nonneg), hE]; ring

/-- **The tail.** -/
theorem tail (hD : Bornology.IsBounded (points D)) (hne : (points D).Nonempty) (hU : U ≤ D) {J : Set ℂ} (hUJ : points U = points D \ J)
    {χ : ℂ → ℝ} (hχ : smooth χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ points U)
    {h : ∀ u ∈ zeroSpace (D : Set ℂ), (fun z => χ z * u z) ∈ zeroSpace (U : Set ℂ)} {T : EH D →L[ℝ] EH U}
    (hT : ∀ u : zsSub (D : Set ℂ), T (gradLin D u) = gradLin U ⟨_, h u.1 u.2⟩) :
    ∃ B : ℝ, ∀ (n : ℕ) (e : Fin n → EH D), Orthonormal ℝ e → (∀ l, e l ∈ (sub hU)ᗮ) → ∑ l, ‖T (e l)‖ ^ 2 ≤ B := by
  have hχJ : Disjoint (tsupport χ) J := disjoint_left.2 fun x hx hxJ => by
    have := hχU hx
    rw [hUJ] at this
    exact this.2 hxJ
  obtain ⟨b, hb⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  have hDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  obtain ⟨δ, hδ, hδU⟩ := hχc.isCompact.exists_cthickening_subset_open U.isOpen hχU
  obtain ⟨B, hB, hav⟩ := avg_sq hD hδ
  set m₀ := ∫ z, prof 1 z with hm₀
  have hm0 : 0 < m₀ := integral_prof_one_pos
  have hi : Integrable fun z => ‖fderiv ℝ χ z‖ ^ 2 := integrable_norm_fderiv_sq (hχ.of_le (by simp)) hχc
  refine ⟨(2 * π)⁻¹ * (2 * (B * (2 * π) / m₀ ^ 2 * ∫ z, ‖fderiv ℝ χ z‖ ^ 2)), fun n e he heM => ?_⟩
  have hex : ∀ l, ∃ u : ℕ → zsSub (D : Set ℂ), Tendsto (fun k => gradLin D (u k)) atTop (𝓝 (e l)) := by
    intro l
    obtain ⟨x, hx, hxl⟩ := mem_closure_iff_seq_limit.1 (denseRange_gradLin D (e l))
    choose u hu using hx
    exact ⟨u, by simpa only [hu] using hxl⟩
  choose u hu using hex
  choose w gh h1 h2 h3 h4 h5 h6 using fun l => lim_rep hD hne hU (heM l) (hu l)
  let Y : Fin n → ℕ → zsSub (D : Set ℂ) := fun l k => ⟨fun z => χ z ^ 2 * (u l k).1 z, mul_zs (hχ.pow 2) (u l k).2⟩
  have hwi : ∀ l, Integrable fun z => w l z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 := fun l => by
    refine ((h1 l).integrable_sq.mul_const (b ^ 2)).mono' (((h1 l).1.pow 2).mul (hDχ.norm.pow 2).aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2) (sq_nonneg _)
  -- the values
  have hTT : ∑ l, ∫ z, w l z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 ≤ B * (2 * π) / m₀ ^ 2 * ∫ z, ‖fderiv ℝ χ z‖ ^ 2 := by
    rw [← integral_finsetSum _ fun l _ => hwi l, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun l _ => hwi l) (hi.const_mul _) ?_
    filter_upwards [ae_all_iff.2 h4] with y hy
    change ∑ l, w l y ^ 2 * ‖fderiv ℝ χ y‖ ^ 2 ≤ B * (2 * π) / m₀ ^ 2 * ‖fderiv ℝ χ y‖ ^ 2
    by_cases hyc : y ∈ tsupport χ
    · rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hball : closedBall y δ ⊆ points U := (closedBall_subset_cthickening hyc δ).trans hδU
      have h7 := values_le he hu hB (hav y) fun l => h6 l y δ hδ hball
      have h8 : ∑ l, w l y ^ 2 = (∑ l, (gh l y * m₀) ^ 2) / m₀ ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hy l (hχU hyc)]
        field_simp
      rw [h8]
      exact div_le_div_of_nonneg_right h7 (sq_nonneg _)
    · have h9 : fderiv ℝ χ y = 0 := fderiv_of_notMem_tsupport ℝ hyc
      have h10 : ‖fderiv ℝ χ y‖ ^ 2 = 0 := by rw [h9, norm_zero, zero_pow two_ne_zero]
      simp only [h10, mul_zero, Finset.sum_const_zero, le_refl]
  have g1 : Tendsto (fun k => ∑ l, ‖T (gradLin D (u l k))‖ ^ 2) atTop (𝓝 (∑ l, ‖T (e l)‖ ^ 2)) :=
    tendsto_finsetSum _ fun l _ => (((T.continuous.tendsto _).comp (hu l)).norm).pow 2
  have g2 : ∀ k, ∑ l, ‖T (gradLin D (u l k))‖ ^ 2 ≤ ∑ l, (⟪gradLin D (u l k), gradLin D (Y l k)⟫ +
      (2 * π)⁻¹ * (2 * (∫ z, w l z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2) + 2 * b ^ 2 * ∫ z, ((u l k).1 z - w l z) ^ 2)) := by
    intro k
    refine Finset.sum_le_sum fun l _ => ?_
    have e2 : ‖T (gradLin D (u l k))‖ ^ 2 = ⟪gradLin D (u l k), gradLin D (Y l k)⟫ +
        (2 * π)⁻¹ * ∫ z, (u l k).1 z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 := by
      rw [hT, lin_norm, lin_inner, ← mul_add]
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

end IGBlueprint.Lib.N39_3Fin
