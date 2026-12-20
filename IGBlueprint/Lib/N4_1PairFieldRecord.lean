import IGBlueprint.Lib.N4_1PairFieldNoise
import IGBlueprint.Lib.N4_1NoiseSplit

/-! The fixed-record field comparison with the actual simultaneous finite
Gaussian characters. The two covariance matrices are split into their
active contributions and one common sealed Green form. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
namespace IGBlueprint.Lib.N4_1

/-- Convert the real finite characters of an actual conditional field
kernel to distribution-test characters with its active and sealed variances. -/
theorem char_of_record_green_split {U : Window} {μ : Measure (Fld U)}
    (M : Fld U) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H)
    (ψ : CoordJ → HTest) (C A : CoordJ → CoordJ → ℝ)
    (hC : ∀ i j, C i j = A i j + greenCov D (ψ i) (ψ j))
    (hχ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * M (comb U j)) (∑ i : J, ∑ j : J, v i * v j * C i j)) :
    ∀ J u, ∫ T, cis (T (observationTest U J u)) ∂μ =
      charGaussian (M (observationTest U J u))
        ((∑ i ∈ J, ∑ j ∈ J, u i * u j * A i j) +
          greenCov D (∑ j ∈ J, u j • ψ j : HTest) (∑ j ∈ J, u j • ψ j : HTest)) := by
  intro J u
  have h := hχ J (fun j => u j)
  simp only [observationTest,map_sum,map_smul,smul_eq_mul,cis,← mul_comm I]
  rw [greenCov_ambient_sum hD hDH ψ J u]
  simp only [← Finset.sum_coe_sort J]
  rw [h]
  congr 1
  simp only [hC,mul_add,Finset.sum_add_distrib]

/-- Actual conditional field comparison at a common stopped record, using
its two simultaneous Gaussian coordinate laws and common sealed covariance.
The field laws in the conclusion are the original ambient conditional laws. -/
theorem ac_of_record_green_fields {U V : Window}
    {μ ν : Measure (Fld U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β : Measure (Fld V)} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hαβ : α ≪ β) (M N : Fld U) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H)
    (ψ : CoordJ → HTest) (Cμ Cν Aμ Aν : CoordJ → CoordJ → ℝ)
    (hCμ : ∀ i j, Cμ i j = Aμ i j + greenCov D (ψ i) (ψ j))
    (hCν : ∀ i j, Cν i j = Aν i j + greenCov D (ψ i) (ψ j))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * N (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cμ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cν i j))
    {f : ℕ → Fld V → CoordJ → ℝ} (hf : ∀ n, Measurable (f n))
    (hi : ∀ n j, Integrable (fun x => f n x j) β)
    (hc : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ x, ‖f n x j - f k x j‖ ∂β) ≤ ε)
    (hactiveα : ∀ (J : Finset CoordJ) (u : CoordJ → ℝ), Tendsto (fun n => ∫ x, cexp (I * ((∑ j ∈ J, u j * f n x j : ℝ) : ℂ)) ∂α) atTop
      (𝓝 (charGaussian (N (observationTest U J u) - M (observationTest U J u))
        (∑ i ∈ J, ∑ j ∈ J, u i * u j * Aμ i j))))
    (hactiveβ : ∀ (J : Finset CoordJ) (u : CoordJ → ℝ), Tendsto (fun n => ∫ x, cexp (I * ((∑ j ∈ J, u j * f n x j : ℝ) : ℂ)) ∂β) atTop
      (𝓝 (charGaussian 0 (∑ i ∈ J, ∑ j ∈ J, u i * u j * Aν i j)))) : μ ≪ ν :=
  ac_of_conditional_green_split hαβ M N hD hDH ψ _ _
    (char_of_record_green_split N hD hDH ψ Cμ Aμ hCμ hμ)
    (char_of_record_green_split M hD hDH ψ Cν Aν hCν hν) hf hi hc hactiveα hactiveβ

end IGBlueprint.Lib.N4_1
