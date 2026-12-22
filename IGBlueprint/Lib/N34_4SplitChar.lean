import IGBlueprint.Lib.N34_4CharShift

/-! Node 34.4, `bandNoise`, the factorization in `disk_gauss`: if a field is conditionally
Gaussian and the variance of a sum of two tests splits, then the characteristic function
of the first test factors off, also when the first test is chosen by the condition from a
countable family. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- A conditional Gaussian characteristic function with a variance which is not negative
has norm at most one. -/
theorem norm_charGaussian_le (m v : ℝ) (hv : 0 ≤ v) : ‖charGaussian m v‖ ≤ 1 := by
  rw [charGaussian, Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  have : (Complex.I * (m : ℂ) - (v : ℂ) / 2).re = -(v / 2) := by
    simp
  rw [this]
  linarith

/-- The Gaussian characteristic function of a sum of independent parts is the product. -/
theorem charGaussian_add (m m' v v' : ℝ) :
    charGaussian (m + m') (v + v') = charGaussian m v * charGaussian m' v' := by
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- One test. `Y` is the field at a test on the first part, `Z` at a test on the second
part, `a` and `b` are the conditional means and `v` and `w` the conditional variances. -/
theorem setIntegral_split_char {Ω : Type} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (hm : m ≤ mΩ) {J : Measure Ω} [IsFiniteMeasure J] {Y Z a b v w : Ω → ℝ}
    (hY : AEMeasurable Y J) (hZ : AEMeasurable Z J)
    (ha : AEStronglyMeasurable[m] a J) (hv : AEStronglyMeasurable[m] v J)
    (hv0 : ∀ᵐ ω ∂J, 0 ≤ v ω)
    (hsum : J[fun ω => cis (Y ω + Z ω)|m]
      =ᵐ[J] fun ω => charGaussian (a ω + b ω) (v ω + w ω))
    (hone : J[fun ω => cis (Z ω)|m] =ᵐ[J] fun ω => charGaussian (b ω) (w ω))
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫ ω in A, cis (Y ω) * cis (Z ω) ∂J
      = ∫ ω in A, charGaussian (a ω) (v ω) * cis (Z ω) ∂J := by
  have hcis : Measurable cis := by
    unfold cis
    exact Complex.measurable_exp.comp (Complex.measurable_ofReal.mul_const _)
  have hcg : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
    unfold charGaussian
    fun_prop
  set g : Ω → ℂ := fun ω => charGaussian (a ω) (v ω) with hg
  have hgm : AEStronglyMeasurable[m] g J := hcg.comp_aestronglyMeasurable (ha.prodMk hv)
  have hgb : ∀ᵐ ω ∂J, ‖g ω‖ ≤ 1 := by
    filter_upwards [hv0] with ω h
    exact norm_charGaussian_le _ _ h
  have hZi : Integrable (fun ω => cis (Z ω)) J :=
    Integrable.of_bound (hcis.comp_aemeasurable hZ).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_cis _).le)
  have hYZi : Integrable (fun ω => cis (Y ω + Z ω)) J :=
    Integrable.of_bound (hcis.comp_aemeasurable (hY.add hZ)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_cis _).le)
  have hgZ : Integrable (fun ω => g ω * cis (Z ω)) J := by
    refine Integrable.of_bound ((hgm.mono hm).mul hZi.1) 1 ?_
    filter_upwards [hgb] with ω h
    rw [norm_mul, norm_cis, mul_one]
    exact h
  have hpull : J[fun ω => g ω * cis (Z ω)|m] =ᵐ[J] fun ω => g ω * J[fun ω => cis (Z ω)|m] ω := by
    exact condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hgm
      hgZ hZi
  calc ∫ ω in A, cis (Y ω) * cis (Z ω) ∂J
      = ∫ ω in A, cis (Y ω + Z ω) ∂J := by simp only [cis_add]
    _ = ∫ ω in A, J[fun ω => cis (Y ω + Z ω)|m] ω ∂J := (setIntegral_condExp hm hYZi hA).symm
    _ = ∫ ω in A, J[fun ω => g ω * cis (Z ω)|m] ω ∂J := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hsum, hpull, hone] with ω h1 h2 h3
        rw [h1, h2, h3, charGaussian_add]
    _ = ∫ ω in A, g ω * cis (Z ω) ∂J := setIntegral_condExp hm hgZ hA

/-- The same for a test chosen by the condition `G` from a countable family. -/
theorem setIntegral_split_char_select {Ω X : Type} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [MeasurableSpace X] (hm : m ≤ mΩ) {J : Measure Ω}
    [IsFiniteMeasure J] {G : Ω → X} (hG : Measurable G)
    (hGm : ∀ A : Set X, MeasurableSet A → MeasurableSet[m] (G ⁻¹' A))
    {N : X → ℕ} (hN : Measurable N) {Y a v : ℕ → Ω → ℝ} {Z b w : Ω → ℝ}
    (hY : ∀ n, AEMeasurable (Y n) J) (hZ : AEMeasurable Z J)
    (ha : ∀ n, AEStronglyMeasurable[m] (a n) J) (hv : ∀ n, AEStronglyMeasurable[m] (v n) J)
    (hv0 : ∀ n, ∀ᵐ ω ∂J, 0 ≤ v n ω)
    (hsum : ∀ n, J[fun ω => cis (Y n ω + Z ω)|m]
      =ᵐ[J] fun ω => charGaussian (a n ω + b ω) (v n ω + w ω))
    (hone : J[fun ω => cis (Z ω)|m] =ᵐ[J] fun ω => charGaussian (b ω) (w ω))
    (hf : Integrable (fun ω => cis (Y (N (G ω)) ω) * cis (Z ω)) J)
    (hg : Integrable (fun ω => charGaussian (a (N (G ω)) ω) (v (N (G ω)) ω) * cis (Z ω)) J)
    (A : Set X) (hA : MeasurableSet A) :
    ∫ ω in G ⁻¹' A, cis (Y (N (G ω)) ω) * cis (Z ω) ∂J
      = ∫ ω in G ⁻¹' A, charGaussian (a (N (G ω)) ω) (v (N (G ω)) ω) * cis (Z ω) ∂J :=
  setIntegral_select (J := J) (G := G) hG (N := N) hN
    (f := fun n ω => cis (Y n ω) * cis (Z ω))
    (g := fun n ω => charGaussian (a n ω) (v n ω) * cis (Z ω)) hf hg
    (fun n B hB => setIntegral_split_char m hm (hY n) hZ (ha n) (hv n) (hv0 n) (hsum n)
      hone (hGm B hB)) A hA

end IGBlueprint.Lib.N34_4
