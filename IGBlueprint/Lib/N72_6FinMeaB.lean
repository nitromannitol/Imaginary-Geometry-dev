import IGBlueprint.Lib.N72_6FinMeaA
import IGBlueprint.Lib.N66_3FinCho

/-!
# Node 72.6, `MeanStep`: the kernels in the chart of a cell

`bank_mean`: given the banks, the mean in the chart of a cell is the mean of its word, if the field of the cell has the law of the word.
`char_chart`: the kernel given a record, in the chart. Both as in 66.3, for a field `h` over any probability space.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Mea
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_3Fin (cov_chart cis_two)
open IGBlueprint.Lib.N42_1Fin (Conf)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J] {h T : Ω → HField} {A : Ω → Set ℂ} {ρ : ℂ → ℂ} {a : ℂ → ℝ} {K : ℝ} {v : Word}

/-- **The mean given the banks is the mean of the word.** -/
theorem bank_mean (hρ : Conf ρ) (ha : Ang ρ a) (hT : AEMeasurable T J) {𝒢 : Unit → MeasurableSpace Ω} (hF : 𝒢 () ≤ mΩ)
    (hch : ∀ φ : HTest, ∀ᵐ g ∂J, condExp (𝒢 ()) J (fun x => cis (h x φ)) g = charGaussian (T g φ) (greenCov (A g) φ φ))
    (hA : ∀ᵐ g ∂J, IsOpen (A g) ∧ ρ '' H ⊆ A g ∧ IsComp (A g) (ρ '' H)) (hL : HasLawOn J (fun g => coordField hWin ρ a (chi K) (h g)) (v.field K)) :
    ∀ᵐ g ∂J, coordField hWin ρ a (chi K) (T g) = regular hWin (v.mean K) := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨E, hE⟩ := tgtA K hρ ha
  have hm := N7_1F.locInt_mean K v
  have hEm : AEMeasurable (fun g => coordField hWin ρ a (chi K) (T g)) J := hE.meas.comp_aemeasurable hT
  have hp : IsProbabilityMeasure (J.map fun g => coordField hWin ρ a (chi K) (T g)) := (Measure.isProbabilityMeasure_map_iff hEm).2 inferInstance
  -- the covariance in the chart
  have hcov : ∀ᵐ g ∂J, ∀ φ, greenCov (A g) (E φ) (E φ) = greenCov H φ φ := by
    filter_upwards [hA] with g ⟨h1, h2, h3⟩ φ
    rw [← hE.cov H QuantumZipper.isOpen_H Subset.rfl φ]
    exact N44_2Fin.green_part h1 h3 ((hE.supp φ).trans (image_mono φ.tsupport_subset))
  have hlaw : J.map (fun g => coordField hWin ρ a (chi K) (T g)) = Measure.dirac (regular hWin (v.mean K)) := by
    refine N37_4Fin.law_ext fun φ => ?_
    rw [integral_map hEm (N48_2Fin.meas_cis_apply φ).aestronglyMeasurable, integral_dirac, N25_2.regular_apply hm]
    -- the characters of the field of the cell
    have k1 : ∫ g, cis (coordField hWin ρ a (chi K) (h g) φ) ∂J = charGaussian (∫ z, v.mean K z * φ z) (greenCov H φ φ) := by
      rw [← N48_2Fin.char_gff hm φ]
      show _ = ∫ T, cis (T φ) ∂v.field K
      rw [← hL.2, integral_map hL.1 (N48_2Fin.meas_cis_apply φ).aestronglyMeasurable]
    have k2 : ∫ g, cis (coordField hWin ρ a (chi K) (h g) φ) ∂J = Real.exp (-greenCov H φ φ / 2) * ∫ g, cis (coordField hWin ρ a (chi K) (T g) φ) ∂J := by
      have e1 : ∀ g, cis (coordField hWin ρ a (chi K) (h g) φ) = cis (∫ z, -chi K * a z * φ z) * cis (h g (E φ)) := fun g => by
        rw [hE.val]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : ∀ g, cis (coordField hWin ρ a (chi K) (T g) φ) = cis (∫ z, -chi K * a z * φ z) * cis (T g (E φ)) := fun g => by
        rw [hE.val]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [e1, e2]
      rw [integral_const_mul, integral_const_mul, ← integral_condExp hF, integral_congr_ae (hch (E φ)), ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hcov] with g hg
      rw [hg]
      unfold charGaussian cis
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have k3 : charGaussian (∫ z, v.mean K z * φ z) (greenCov H φ φ) = Real.exp (-greenCov H φ φ / 2) * cis (∫ z, v.mean K z * φ z) := by
      unfold charGaussian cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have k4 : ((Real.exp (-greenCov H φ φ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    exact mul_left_cancel₀ k4 (by rw [← k2, k1, k3])
  have h1 : ∀ᵐ x ∂J.map (fun g => coordField hWin ρ a (chi K) (T g)), x = regular hWin (v.mean K) := by
    rw [hlaw]
    exact (ae_dirac_iff (measurableSet_singleton (regular hWin (v.mean K)))).2 rfl
  exact ae_of_ae_map hEm h1

omit [IsProbabilityMeasure J] in
/-- **The kernel in the chart of the cell.** -/
theorem char_chart (hρ : Conf ρ) (ha : Ang ρ a) {𝒢 : MeasurableSpace Ω} {M : Ω → HField}
    {A₀ A : Ω → Set ℂ} (h0 : ∀ᵐ g ∂J, IsOpen (A₀ g) ∧ IsComp (A₀ g) (ρ '' H)) (hA : ∀ᵐ g ∂J, IsOpen (A g)) (hs : ∀ g, A g ⊆ A₀ g)
    (hch : ∀ φ : HTest, ∀ᵐ g ∂J, condExp 𝒢 J (fun x => cis (h x φ)) g = charGaussian (M g φ) (greenCov (A g) φ φ)) (φ : HTest) :
    ∀ᵐ g ∂J, condExp 𝒢 J (fun x => cis (coordField hWin ρ a (chi K) (h x) φ)) g =
      charGaussian (coordField hWin ρ a (chi K) (M g) φ) (greenCov (H ∩ ρ ⁻¹' A g) φ φ) := by
  obtain ⟨T, hT⟩ := tgtA K hρ ha
  have e1 : (fun x => cis (coordField hWin ρ a (chi K) (h x) φ)) = cis (∫ z, -chi K * a z * φ z) • fun x => cis (h x (T φ)) := funext fun x => by
    rw [hT.val, cis_two]; rfl
  rw [e1]
  refine (condExp_smul _ _ _).trans ?_
  filter_upwards [hch (T φ), h0, hA] with x a1 a2 a3
  show cis _ * _ = _
  rw [a1, cov_chart hT hρ a2.1 a2.2 a3 (hs x), hT.val]
  unfold charGaussian cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

end IGBlueprint.Lib.N72_6Fin.Mea
