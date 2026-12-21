import IGBlueprint.Lib.N2_2Noise
import InteractingSLE.Spec.Sec7.LocalExtDCov
import IGBlueprint.Fields

/-! Realize the centered Green noise of any surviving open subdomain on
countably many ambient tests. The Cholesky construction allows the law to
be singular and the tests to meet the boundary of the subdomain. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Complex
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N4_1

open InteractingSLE.LocalExt InteractingSLE.LocalSets QuantumZipper.Thm11Asm

private theorem ambient_green_psd {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H)
    (φ : ℕ → HTest) (S : Finset ℕ) :
    LQGDimension.PSDOn S (fun i j => greenCov D (φ i) (φ j)) := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact zeroGFFTestCov_comm hD hDH _ _
  · have he : dotProduct (star x) (Matrix.mulVec (Matrix.of (fun i j : S => greenCov D (φ i) (φ j))) x) =
        ‖∑ i : S, x i • covVec D (φ i)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial,
        sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        zeroGFFTestCov_eq_inner_covVec hD hDH, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm (covVec D (φ j)) (covVec D (φ i))]
      ring
    rw [he]
    positivity

/-- The exact Green variance of any finite linear combination of ambient tests. -/
theorem greenCov_ambient_sum {ι : Type*} {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H)
    (φ : ι → HTest) (S : Finset ι) (u : ι → ℝ) :
    greenCov D (∑ j ∈ S, u j • φ j : HTest) (∑ j ∈ S, u j • φ j : HTest) =
      ∑ i ∈ S, ∑ j ∈ S, u i * u j * greenCov D (φ i) (φ j) := by
  have hsum (S : Finset ι) : covVec D (∑ j ∈ S, u j • φ j : HTest) =
      ∑ j ∈ S, u j • covVec D (φ j) := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using covVec_zero D hD hDH
    | insert j S hj ih => simp only [Finset.sum_insert hj, covVec_add hD hDH, covVec_smul hD hDH, ih]
  unfold greenCov
  rw [zeroGFFTestCov_eq_inner_covVec hD hDH, hsum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← zeroGFFTestCov_eq_inner_covVec hD hDH]
  ring

/-- The probability law of the complete countable sequence of ambient
Green readings, with all finite tested characters. -/
theorem exists_ambient_noise {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H)
    (φ : ℕ → HTest) :
    ∃ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ ∧
      ∀ (u : ℕ → ℝ) (n : ℕ),
        (∫ x, cexp (I * ((∑ j ∈ Finset.range (n+1), u j * x j : ℝ) : ℂ)) ∂μ) =
          charGaussian 0 (greenCov D (∑ j ∈ Finset.range (n+1), u j • φ j : HTest)
            (∑ j ∈ Finset.range (n+1), u j • φ j : HTest)) := by
  let Q (i j : ℕ) := greenCov D (φ i) (φ j)
  let f (ξ : ℕ → ℝ) (n : ℕ) := N2_2Noise.noise (N2_2Gram.chol Q) ξ n
  have hf : Measurable f := measurable_pi_iff.2 fun n => by
    unfold f N2_2Noise.noise
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  refine ⟨N2_2Noise.gam.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, ?_⟩
  intro u n
  rw [integral_map hf.aemeasurable ((by fun_prop : Measurable (fun x : ℕ → ℝ =>
    cexp (I * ((∑ j ∈ Finset.range (n+1), u j * x j : ℝ) : ℂ)))).aestronglyMeasurable)]
  change (∫ ξ, cexp (I * ((∑ j ∈ Finset.range (n+1), u j * N2_2Noise.noise (N2_2Gram.chol Q) ξ j : ℝ) : ℂ)) ∂N2_2Noise.gam) = _
  rw [N2_2Noise.integral_cexp_noise (ambient_green_psd hD hDH φ)]
  have hvar := greenCov_ambient_sum hD hDH φ (Finset.range (n+1)) u
  rw [hvar]
  simp [charGaussian, Q]
  congr 1
  ring

end IGBlueprint.Lib.N4_1
