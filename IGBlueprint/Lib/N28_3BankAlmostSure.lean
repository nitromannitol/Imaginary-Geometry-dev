import IGBlueprint.Lib.N28_3BankVariance
import IGBlueprint.Lib.N29_1BankCovTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- A sequence of measurable variables with summable second moments
converges to zero on one event of full probability. -/
theorem ae_zero_of_summable_second_moments {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    (hL : ∀ n, Integrable (fun ω => Y n ω ^ 2) P)
    (hs : Summable (fun n => ∫ ω, Y n ω ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
  let A := fun n (ω : Ω) => ENNReal.ofReal (Y n ω ^ 2)
  have hA (n : ℕ) : Measurable (A n) := ((hY n).pow_const 2).ennreal_ofReal
  have hI (n : ℕ) : ∫⁻ ω, A n ω ∂P = ENNReal.ofReal (∫ ω, Y n ω ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hL n) (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hsum : (∫⁻ ω, ∑' n, A n ω ∂P) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hA n).aemeasurable)]
    simp_rw [hI]
    refine ENNReal.tsum_coe_ne_top_iff_summable_coe.2 ?_
    have hn (n : ℕ) : 0 ≤ ∫ ω, Y n ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    simpa only [Real.coe_toNNReal',max_eq_left (hn _)] using hs
  have hfinite := ae_lt_top (Measurable.tsum hA) hsum
  filter_upwards [hfinite] with ω hω
  have hs' : Summable (fun n => Y n ω ^ 2) := by
    have h := ENNReal.tsum_coe_ne_top_iff_summable_coe.1 hω.ne
    simpa only [Real.coe_toNNReal',max_eq_left (sq_nonneg _)] using h
  have hlim := hs'.tendsto_atTop_zero
  have ht : Tendsto (fun n => Real.sqrt (Y n ω ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hlim
  apply tendsto_zero_iff_norm_tendsto_zero.2
  simpa only [Function.comp_apply,Real.sqrt_zero,Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using ht

/-- Centered GFF readings of any sequence of tests with an eventual
geometrically decaying Dirichlet variance converge almost surely. -/
theorem ae_centered_gff_geometric {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {g : Ω → Fld U} {m : ℂ → ℝ} (hg : GFF P g m)
    (φ : ℕ → Test U) (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ᶠ n in atTop, greenCov (points U) (φ n) (φ n) ≤ C*((1/2 : ℝ)^n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => g ω (φ n)-∫ z, m z*φ n z) atTop (𝓝 0) := by
  let X := fun (ψ : Test U) ω => g ω ψ-∫ z, m z*ψ z
  have hX : IsZBGFFProcess U X P := hg.2.2
  have hL (n : ℕ) : Integrable (fun ω => X (φ n) ω ^ 2) P :=
    (hX.gaussian.hasGaussianLaw_eval (φ n)).memLp_two.integrable_sq
  have hvar (n : ℕ) : (∫ ω, X (φ n) ω ^ 2 ∂P) = greenCov (points U) (φ n) (φ n) := by
    change (∫ ω, X (φ n) ω ^ 2 ∂P) = QuantumZipper.zeroGFFTestCov (U : Set ℂ) (φ n) (φ n)
    rw [← hX.covariance_eq (φ n) (φ n),covariance_self (hX.measurable (φ n)).aemeasurable,
      variance_of_integral_eq_zero (hX.measurable (φ n)).aemeasurable (hX.centered (φ n))]
  refine ae_zero_of_summable_second_moments (fun n => X (φ n)) (fun n => hX.measurable (φ n)) hL ?_
  have hg' : Summable (fun n => C*((1/2 : ℝ)^n)) := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)).mul_left _
  refine hg'.of_norm_bounded_eventually_nat ?_
  filter_upwards [hV] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),hvar]
  exact hn

end IGBlueprint.Lib.N28_3
