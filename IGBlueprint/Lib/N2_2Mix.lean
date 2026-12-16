import IGBlueprint.Lib.N2_2Noise

/-!
# Node 2.2, item 6: Gaussian mixtures over a sample space

Over a probability space `(Ω, P)` and a measurable family of positive semidefinite kernels
`Q ω : ℕ → ℕ → ℝ`, the noise `Z(ω, ξ) = chol(Q ω) ξ` on `Ω × ℝ^ℕ` (with `ξ` i.i.d. standard Gaussian,
law `gam`) is, given `ω`, a centred Gaussian sequence with covariance `Q ω`. In integrated form
(`setIntegral_mix`): for a measurable `A ⊆ Ω` and an integrable `F`,
`∫_{A × ℝ^ℕ} F(ω) e^{i Σ u_n Z_n} = ∫_A F(ω) e^{-½ Σ u_m u_n Q ω m n}`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Complex Finset
open scoped ENNReal

namespace IGBlueprint.Lib.N2_2Mix

open N2_2Noise N2_2Gram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Gaussian noise over `Ω` with covariance `Q ω`. -/
def zfield (Q : Ω → ℕ → ℕ → ℝ) (p : Ω × (ℕ → ℝ)) (n : ℕ) : ℝ := noise (chol (Q p.1)) p.2 n

theorem measurable_zfield {Q : Ω → ℕ → ℕ → ℝ} (hQm : ∀ n k, Measurable fun ω => Q ω n k)
    (n : ℕ) : Measurable fun p : Ω × (ℕ → ℝ) => zfield Q p n :=
  measurable_noise (fun n k => measurable_chol hQm n k) n

theorem norm_cexp_I_mul (x : ℝ) : ‖cexp (I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

/-- **The mixture identity.** -/
theorem setIntegral_mix {Q : Ω → ℕ → ℕ → ℝ} (hQm : ∀ n k, Measurable fun ω => Q ω n k)
    (hQ : ∀ ω (F : Finset ℕ), LQGDimension.PSDOn F (Q ω)) {A : Set Ω} (hA : MeasurableSet A)
    {F : Ω → ℂ} (hF : Integrable F P) (u : ℕ → ℝ) (N : ℕ) :
    ∫ p in A ×ˢ univ, F p.1 * cexp (I * ((∑ n ∈ range (N + 1), u n * zfield Q p n : ℝ) : ℂ))
        ∂(P.prod gam) =
      ∫ ω in A, F ω * cexp (-((∑ m ∈ range (N + 1), ∑ n ∈ range (N + 1),
        u m * u n * Q ω m n : ℝ) : ℂ) / 2) ∂P := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hm : Measurable fun p : Ω × (ℕ → ℝ) =>
      cexp (I * ((∑ n ∈ range (N + 1), u n * zfield Q p n : ℝ) : ℂ)) := by
    refine Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp ?_))
    exact Finset.measurable_sum _ fun n _ => measurable_const.mul (measurable_zfield hQm n)
  have hint : Integrable (fun p : Ω × (ℕ → ℝ) =>
      F p.1 * cexp (I * ((∑ n ∈ range (N + 1), u n * zfield Q p n : ℝ) : ℂ)))
      ((P.restrict A).prod gam) := by
    have hF' : Integrable (fun p : Ω × (ℕ → ℝ) => F p.1) ((P.restrict A).prod gam) :=
      (hF.restrict (s := A)).comp_fst gam
    refine hF'.mul_bdd (c := 1) hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_cexp_I_mul]
  rw [integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [integral_const_mul]
  congr 1
  exact integral_cexp_noise (hQ ω) u N

end IGBlueprint.Lib.N2_2Mix
