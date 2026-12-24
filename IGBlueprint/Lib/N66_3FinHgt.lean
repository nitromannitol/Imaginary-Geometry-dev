import IGBlueprint.Lib.N66_3FinTst
import IGBlueprint.Lib.N48_2FinKap
import IGBlueprint.Lib.N37_4FinLawInhA

/-!
# Node 66.3: the heights of the mean given the banks

`bank_mean`: if the field of the cell has the law of the word `v`, and given the banks it is a free field with the mean `T`, then for almost every field the
mean `T`, read in the chart of the cell, is the mean of the word. The law is a mixture of laws with one covariance, so the characters of the law of the mean are
those of a point mass. `bank_heights`: its limits at the boundary are the heights of the word.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (word harm_hvalue)
open IGBlueprint.Lib.N42_1Fin (Conf)

variable {J : Measure HField} [IsProbabilityMeasure J] {Y : Type} [MeasurableSpace Y] {F : HField → Y} {T : HField → HField} {A : HField → Set ℂ}
  {ρ : ℂ → ℂ} {a : ℂ → ℝ} {K : ℝ} {v : Word}

/-- The value of a field in the chart. -/
theorem coord_hvalue (hρ : Conf ρ) (ha : Lift H ρ a) {B : Set ℂ} (hB : IsOpen B) (hBH : B ⊆ H) (hs : ρ '' H ⊆ B) {M : HField} (hM : HarmonicDist M B) :
    Harmonic H (word ρ a (chi K) M) ∧ Represents (coordField hWin ρ a (chi K) M) H (word ρ a (chi K) M) := by
  obtain ⟨T, hT⟩ := tgtG K hρ ha
  obtain ⟨b1, b2⟩ := harm_hvalue hB hBH hM
  have c1 : Harmonic H fun z => hvalue M (ρ z) := fun z hz => N4_1.harmonicAt_comp (b1 _ (hs ⟨z, hz, rfl⟩)) (hρ.hol.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
  have c2 : Harmonic H fun z => -chi K * a z := fun z hz =>
    InteractingSLE.Impl.harmonicOnNhd_const_mul (-chi K) (N43_3Fin.Rst.lift_harm hρ.hol ha) z hz
  have e : word ρ a (chi K) M = (fun z => hvalue M (ρ z)) + fun z => -chi K * a z := funext fun z => by
    show hvalue M (ρ z) - chi K * a z = hvalue M (ρ z) + -chi K * a z; ring
  refine ⟨e ▸ c1.add c2, fun φ hφ => ?_⟩
  have d1 : ContinuousOn (fun z => hvalue M (ρ z)) H := fun z hz => (c1 z hz).1.continuousAt.continuousWithinAt
  have d2 : ContinuousOn (fun z => -chi K * a z) H := fun z hz => (c2 z hz).1.continuousAt.continuousWithinAt
  rw [hT.val, b2 _ (((hT.supp φ).trans (image_mono hφ)).trans hs), hT.int, ← integral_add (int_on QuantumZipper.isOpen_H hφ d1) (int_on QuantumZipper.isOpen_H hφ d2)]
  exact integral_congr_ae (ae_of_all _ fun z => by
    show hvalue M (ρ z) * φ z + -chi K * a z * φ z = (hvalue M (ρ z) - chi K * a z) * φ z; ring)

/-- **The mean given the banks is the mean of the word.** -/
theorem bank_mean (hρ : Conf ρ) (ha : Lift H ρ a) (hT : AEMeasurable T J) (hF : readSigma J F ≤ (inferInstance : MeasurableSpace HField))
    (hch : ∀ φ : HTest, ∀ᵐ g ∂J, condExp (readSigma J F) J (fun x : HField => cis (x φ)) g = charGaussian (T g φ) (greenCov (A g) φ φ))
    (hA : ∀ᵐ g ∂J, IsOpen (A g) ∧ ρ '' H ⊆ A g ∧ IsComp (A g) (ρ '' H)) (hL : HasLawOn J (coordField hWin ρ a (chi K)) (v.field K)) :
    ∀ᵐ g ∂J, coordField hWin ρ a (chi K) (T g) = regular hWin (v.mean K) := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨E, hE⟩ := tgtG K hρ ha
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
    have k1 : ∫ g, cis (coordField hWin ρ a (chi K) g φ) ∂J = charGaussian (∫ z, v.mean K z * φ z) (greenCov H φ φ) := by
      rw [← N48_2Fin.char_gff hm φ]
      show _ = ∫ T, cis (T φ) ∂v.field K
      rw [← hL.2, integral_map hL.1 (N48_2Fin.meas_cis_apply φ).aestronglyMeasurable]
    have k2 : ∫ g, cis (coordField hWin ρ a (chi K) g φ) ∂J = Real.exp (-greenCov H φ φ / 2) * ∫ g, cis (coordField hWin ρ a (chi K) (T g) φ) ∂J := by
      have e1 : ∀ g : HField, cis (coordField hWin ρ a (chi K) g φ) = cis (∫ z, -chi K * a z * φ z) * cis (g (E φ)) := fun g => by
        rw [hE.val]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [e1]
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

/-- **The limits of the mean at the boundary.** -/
theorem bank_heights (hρ : Conf ρ) (ha : Lift H ρ a) {B : Set ℂ} (hB : IsOpen B) (hBH : B ⊆ H) (hs : ρ '' H ⊆ B) {M : HField} (hM : HarmonicDist M B)
    (h : coordField hWin ρ a (chi K) M = regular hWin (v.mean K)) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, Tendsto (word ρ a (chi K) M) (𝓝[H] (x : ℂ)) (𝓝 (v.heights K x)) := by
  obtain ⟨h1, h2⟩ := coord_hvalue (K := K) hρ ha hB hBH hs hM
  obtain ⟨m1, m2, m3⟩ := N7_1F.mean_spec K v
  have h3 : Represents (coordField hWin ρ a (chi K) M) H (v.mean K) := fun φ _ => by rw [h, N25_2.regular_apply (N7_1F.locInt_mean K v)]
  refine ⟨v.marks, N7_1H.finite_marks v, fun x hx => (m3 x hx).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [← N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H Subset.rfl m1 h3 hy, N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H Subset.rfl h1 h2 hy]

end IGBlueprint.Lib.N66_3Fin
