import Mathlib

/-!
# 2.Lap: the Laplace transform determines a finite measure on `[0,∞)`

The exponentials `x ↦ e^{-s x}`, `s ≥ 0`, are closed under products, contain `1` and separate points, so their integrals
determine a finite measure. The integral at `s = 0` follows from those at `s > 0` by dominated convergence.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MoT.Pf.S02_Lap

/-- `x ↦ e^{-s x}` as a bounded continuous function on `[0,∞)`. -/
noncomputable def expF (s : ℝ≥0) : ℝ≥0 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.exp (-((s : ℝ) * x))) (by fun_prop) 1 fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    positivity

@[simp] theorem expF_apply (s x : ℝ≥0) : expF s x = Real.exp (-((s : ℝ) * x)) := rfl

theorem expF_zero : expF 0 = 1 := by
  ext x; simp

theorem expF_mul (s t : ℝ≥0) : expF s * expF t = expF (s + t) := by
  ext x
  simp only [BoundedContinuousFunction.mul_apply, expF_apply, NNReal.coe_add, ← Real.exp_add]
  congr 1; ring

/-- The integral of `e^{-s x}` at `s = 0` is the limit of those at `s > 0`. -/
theorem tendsto_integral_expF (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ => ∫ x : ℝ≥0, Real.exp (-((1 / ((n : ℝ) + 1)) * x)) ∂μ) atTop (𝓝 (∫ _ : ℝ≥0, (1 : ℝ) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (by fun_prop : Continuous fun x : ℝ≥0 => Real.exp (-((1 / ((n : ℝ) + 1)) * x))).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    positivity
  · have h : Tendsto (fun n : ℕ => -((1 / ((n : ℝ) + 1)) * (x : ℝ))) atTop (𝓝 (-(0 * (x : ℝ)))) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _).neg
    rw [zero_mul, neg_zero] at h
    have h' := (Real.continuous_exp.tendsto 0).comp h
    rwa [Real.exp_zero] at h'

/-- **2.Lap.** Two finite measures on `[0,∞)` with the same Laplace transform on `(0,∞)` are equal. -/
theorem ext_of_laplace {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : ℝ, 0 < s → ∫ x : ℝ≥0, Real.exp (-(s * x)) ∂μ = ∫ x : ℝ≥0, Real.exp (-(s * x)) ∂ν) : μ = ν := by
  have h1 : ∫ _ : ℝ≥0, (1 : ℝ) ∂μ = ∫ _ : ℝ≥0, (1 : ℝ) ∂ν :=
    tendsto_nhds_unique (tendsto_integral_expF μ)
      ((tendsto_integral_expF ν).congr fun n => (h _ (by positivity)).symm)
  have hall : ∀ s : ℝ≥0, ∫ x, expF s x ∂μ = ∫ x, expF s x ∂ν := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simpa [expF_zero] using h1
    · exact h s (by exact_mod_cast pos_iff_ne_zero.2 hs)
  have hstar : ∀ a : ℝ≥0 →ᵇ ℝ, star a = a := fun a => by
    ext x; simp
  let A : StarSubalgebra ℝ (ℝ≥0 →ᵇ ℝ) :=
    { Algebra.adjoin ℝ (range expF) with
      star_mem' := fun {a} ha => by
        rw [hstar a]; exact ha }
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A) ?_ fun g hg => ?_
  · intro x y hxy
    refine ⟨_, ⟨_, ⟨expF 1, Algebra.subset_adjoin ⟨1, rfl⟩, rfl⟩, rfl⟩, fun he => hxy ?_⟩
    have he' : Real.exp (-(x : ℝ)) = Real.exp (-(y : ℝ)) := by simpa using he
    exact NNReal.coe_injective (neg_injective (Real.exp_injective he'))
  · have hclos : (Submonoid.closure (range expF) : Set (ℝ≥0 →ᵇ ℝ)) = range expF := by
      let M : Submonoid (ℝ≥0 →ᵇ ℝ) :=
        { carrier := range expF
          mul_mem' := by
            rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
            exact ⟨s + t, (expF_mul s t).symm⟩
          one_mem' := ⟨0, expF_zero⟩ }
      exact congrArg (fun N : Submonoid (ℝ≥0 →ᵇ ℝ) => (N : Set (ℝ≥0 →ᵇ ℝ))) (Submonoid.closure_eq M)
    have hg' : g ∈ Submodule.span ℝ (range expF) := by
      have : g ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ (range expF)) := hg
      rwa [Algebra.adjoin_eq_span, hclos] at this
    refine Submodule.span_induction (p := fun g _ => ∫ x, g x ∂μ = ∫ x, g x ∂ν) ?_ ?_ ?_ ?_ hg'
    · rintro _ ⟨s, rfl⟩
      exact hall s
    · simp
    · intro a b _ _ ha hb
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (a.integrable μ) (b.integrable μ), integral_add (a.integrable ν) (b.integrable ν), ha, hb]
    · intro c a _ ha
      simp only [BoundedContinuousFunction.coe_smul]
      rw [integral_smul, integral_smul, ha]

end MoT.Pf.S02_Lap
