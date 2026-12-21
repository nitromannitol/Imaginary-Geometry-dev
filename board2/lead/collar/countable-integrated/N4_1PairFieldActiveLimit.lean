import IGBlueprint.Lib.N4_1PairFieldRecord
import MathFin.Probability.Analysis.FiniteMeasureCauchySchwarz

/-! The fixed-record comparison using linear common active test reads.
Actual Gaussian mean and variance limits give the required limiting
characters, and the centered variance controls the L¹ Cauchy condition. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
namespace IGBlueprint.Lib.N4_1

/-- Comparison of the actual conditional Gaussian fields from their
common active test reading and exact active mean/variance limits. -/
theorem ac_of_record_active_observations {U V : Window}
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
    (r : ℕ → Test U →ₗ[ℝ] Test V) (m vα vβ : Test V → ℝ)
    (hχA : ∀ φ, ∫ T, cis (T φ) ∂α = charGaussian (m φ) (vα φ))
    (hχB : ∀ φ, ∫ T, cis (T φ) ∂β = charGaussian 0 (vβ φ))
    (hMom : ∀ φ, MemLp (fun T => T φ) 2 β ∧ (∫ T, (T φ)^2 ∂β) = vβ φ)
    (hmean : ∀ (J : Finset CoordJ) (u : CoordJ → ℝ),
      Tendsto (fun n => m (r n (observationTest U J u))) atTop
        (𝓝 (N (observationTest U J u) - M (observationTest U J u))))
    (hvarA : ∀ (J : Finset CoordJ) (u : CoordJ → ℝ),
      Tendsto (fun n => vα (r n (observationTest U J u))) atTop
        (𝓝 (∑ i ∈ J, ∑ j ∈ J, u i * u j * Aμ i j)))
    (hvarB : ∀ (J : Finset CoordJ) (u : CoordJ → ℝ),
      Tendsto (fun n => vβ (r n (observationTest U J u))) atTop
        (𝓝 (∑ i ∈ J, ∑ j ∈ J, u i * u j * Aν i j)))
    (hCauchy : ∀ φ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K, ∀ k ≥ K, vβ (r n φ-r k φ) ≤ ε^2) :
    μ ≪ ν := by
  let f (n : ℕ) (T : Fld V) (j : CoordJ) := T (r n (comb U j))
  have hf (n : ℕ) : Measurable (f n) := measurable_pi_iff.2 fun j => measurable_distOn_apply _
  have hi (n : ℕ) (j : CoordJ) : Integrable (fun T => f n T j) β := (hMom _).1.integrable one_le_two
  have hc (j : CoordJ) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ n ≥ K, ∀ k ≥ K,
      (∫ T, ‖f n T j - f k T j‖ ∂β) ≤ ε := by
    obtain ⟨K,hK⟩ := hCauchy (comb U j) ε hε
    refine ⟨K,fun n hn k hk => ?_⟩
    let φ := r n (comb U j)-r k (comb U j)
    have he : (fun T : Fld V => ‖f n T j-f k T j‖) = fun T => |T φ| := by
      funext T
      simp [f,φ,map_sub,Real.norm_eq_abs]
    rw [he]
    exact (MathFin.integral_abs_le_sqrt_integral_sq (hMom φ).1).trans (by
      rw [(hMom φ).2]
      exact (Real.sqrt_le_sqrt (hK n hn k hk)).trans_eq (Real.sqrt_sq hε.le))
  have hread (n : ℕ) (J : Finset CoordJ) (u : CoordJ → ℝ) (T : Fld V) :
      cexp (I * ((∑ j ∈ J, u j * f n T j : ℝ) : ℂ)) = cis (T (r n (observationTest U J u))) := by
    unfold observationTest cis f
    simp only [map_sum,map_smul,smul_eq_mul]
    rw [mul_comm]
  have hG : Continuous (fun p : ℝ × ℝ => charGaussian p.1 p.2) := by unfold charGaussian; fun_prop
  refine ac_of_record_green_fields hαβ M N hD hDH ψ Cμ Cν Aμ Aν hCμ hCν hμ hν hf hi hc
    (fun J u => ?_) (fun J u => ?_)
  · simp_rw [hread,hχA]
    exact hG.continuousAt.tendsto.comp ((hmean J u).prodMk_nhds (hvarA J u))
  · simp_rw [hread,hχB]
    exact hG.continuousAt.tendsto.comp ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds (hvarB J u))

/-- The testwise form follows from the countable observation-coordinate comparison. -/
theorem ac_of_record_active_limits {U V : Window}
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
    (r : ℕ → Test U →ₗ[ℝ] Test V) (m vα vβ : Test V → ℝ)
    (hχA : ∀ φ, ∫ T, cis (T φ) ∂α = charGaussian (m φ) (vα φ))
    (hχB : ∀ φ, ∫ T, cis (T φ) ∂β = charGaussian 0 (vβ φ))
    (hMom : ∀ φ, MemLp (fun T => T φ) 2 β ∧ (∫ T, (T φ)^2 ∂β) = vβ φ)
    (hmean : ∀ φ, Tendsto (fun n => m (r n φ)) atTop (𝓝 (N φ - M φ)))
    (hvarA : ∀ (J : Finset CoordJ) (u : CoordJ → ℝ),
      Tendsto (fun n => vα (r n (observationTest U J u))) atTop
        (𝓝 (∑ i ∈ J, ∑ j ∈ J, u i * u j * Aμ i j)))
    (hvarB : ∀ (J : Finset CoordJ) (u : CoordJ → ℝ),
      Tendsto (fun n => vβ (r n (observationTest U J u))) atTop
        (𝓝 (∑ i ∈ J, ∑ j ∈ J, u i * u j * Aν i j)))
    (hCauchy : ∀ φ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K, ∀ k ≥ K, vβ (r n φ-r k φ) ≤ ε^2) :
    μ ≪ ν := by
  exact ac_of_record_active_observations hαβ M N hD hDH ψ Cμ Cν Aμ Aν hCμ hCν hμ hν
    r m vα vβ hχA hχB hMom (fun J u => hmean (observationTest U J u)) hvarA hvarB hCauchy

end IGBlueprint.Lib.N4_1
