import IGBlueprint.Lib.SemimartLoc

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # The generator of a function of one linear coordinate

For `F(x) = g(ℓ x)` with `ℓ` linear and `g` twice differentiable on `ℝ`:
`itoGen F x β α = g'(ℓ x) ℓ β + ½ g''(ℓ x) ∑ᵢⱼ αᵢⱼ ℓ(eᵢ) ℓ(eⱼ)`. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fderiv_comp_clm {g : ℝ → ℝ} (hg1 : Differentiable ℝ g) (ℓ : (ι → ℝ) →L[ℝ] ℝ) :
    fderiv ℝ (fun y => g (ℓ y)) = fun y => deriv g (ℓ y) • ℓ :=
  funext fun y => ((hg1 (ℓ y)).hasDerivAt.comp_hasFDerivAt y ℓ.hasFDerivAt).fderiv

theorem itoGen_comp_clm {g : ℝ → ℝ} (hg1 : Differentiable ℝ g)
    (hg2 : Differentiable ℝ (deriv g)) (ℓ : (ι → ℝ) →L[ℝ] ℝ) (x β : ι → ℝ)
    (α : ι → ι → ℝ) :
    itoGen (fun y => g (ℓ y)) x β α = deriv g (ℓ x) * ℓ β +
      (1 / 2) * deriv (deriv g) (ℓ x) * ∑ i, ∑ j, α i j * (ℓ (e i) * ℓ (e j)) := by
  have hd2 : HasFDerivAt (fun y => deriv g (ℓ y) • ℓ)
      ((deriv (deriv g) (ℓ x) • ℓ).smulRight ℓ) x :=
    ((hg2 (ℓ x)).hasDerivAt.comp_hasFDerivAt x ℓ.hasFDerivAt).smul_const ℓ
  simp only [itoGen, D2, fderiv_comp_clm hg1 ℓ, hd2.fderiv,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hrw : ∀ i j, α i j * (deriv (deriv g) (ℓ x) * ℓ (e i) * ℓ (e j)) =
      deriv (deriv g) (ℓ x) * (α i j * (ℓ (e i) * ℓ (e j))) := fun i j => by ring
  simp only [hrw, ← Finset.mul_sum]
  ring

/-- The coordinate functional. -/
abbrev coordL (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

theorem coordL_e (i k : ι) : coordL i (e k) = if k = i then 1 else 0 := by
  simp [coordL, e, Pi.single_apply, eq_comm]

/-- Generator of a function of one coordinate. -/
theorem itoGen_coord {g : ℝ → ℝ} (hg1 : Differentiable ℝ g)
    (hg2 : Differentiable ℝ (deriv g)) (i : ι) (x β : ι → ℝ) (α : ι → ι → ℝ) :
    itoGen (fun y => g (y i)) x β α =
      deriv g (x i) * β i + (1 / 2) * deriv (deriv g) (x i) * α i i := by
  have := itoGen_comp_clm hg1 hg2 (coordL i) x β α
  simp only [coordL_e, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  simpa [coordL] using this

/-- The difference functional `x ↦ x i - x j`. -/
abbrev diffL (i j : ι) : (ι → ℝ) →L[ℝ] ℝ := coordL i - coordL j

/-- Generator of a function of a difference of two coordinates. -/
theorem itoGen_diff {g : ℝ → ℝ} (hg1 : Differentiable ℝ g)
    (hg2 : Differentiable ℝ (deriv g)) {i j : ι} (hij : i ≠ j) (x β : ι → ℝ)
    (α : ι → ι → ℝ) :
    itoGen (fun y => g (y i - y j)) x β α =
      deriv g (x i - x j) * (β i - β j) +
        (1 / 2) * deriv (deriv g) (x i - x j) * (α i i - α i j - α j i + α j j) := by
  have := itoGen_comp_clm hg1 hg2 (diffL i j) x β α
  have hl : ∀ k, diffL i j (e k) = (if k = i then 1 else 0) - (if k = j then 1 else 0) :=
    fun k => by rw [ContinuousLinearMap.sub_apply, coordL_e, coordL_e]
  simp only [hl] at this
  have hs : ∑ k, ∑ l, α k l * (((if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)) *
      ((if l = i then (1 : ℝ) else 0) - (if l = j then 1 else 0))) =
      α i i - α i j - α j i + α j j := by
    simp only [mul_sub, sub_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [hs] at this
  simpa [diffL, coordL] using this

end IGBlueprint.Lib.Semimart
