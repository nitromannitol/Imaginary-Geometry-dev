import IGBlueprint.Lib.N81_1FinRot
import IGBlueprint.Lib.N81_2FinWnd

/-!
# Node 81.1: `WindingMeasurable`

Taken over from `81.1/P16_windingMeasurable.lean` of the other group, text and names unchanged; what is in `N81_2FinWnd` and `N81_1FinRot` is left out.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### Winding of a curve: the facts behind piece `WindingMeasurable`

The argument change between two times is a limit of sums of principal angles, and the first and last times on a circle
are measurable in the curve. So the two statistics are limits of measurable functions along sequences of radii. -/

namespace IGBlueprint.Piece

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped unitInterval Real

/-! ### The winding between two times -/

/-! ### The first and the last time at a radius -/

/-! ### Measurability of these times -/

/-! ### The statistic as a measurable function of the curve -/

theorem winding_measurable_fun (g : ℝ) :
    ∃ f : Curve → ℝ × ℝ, Measurable f ∧ ∀ A ∈ properCurves, ∀ j₀ j₁ : ℝ, ∀ θ : ℝ → ℝ, A.argLift θ →
      Tendsto (fun r => -g*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 j₀) →
      Tendsto (fun r => -g*θ (A.lastRadius r)/Real.log r) atTop (𝓝 j₁) → f A = (j₀, j₁) := by
  set r0 : ℕ → ℝ := fun n => 1/((n:ℝ)+2) with hr0
  set r1 : ℕ → ℝ := fun n => (n:ℝ)+2 with hr1
  refine ⟨fun c => (limUnder atTop fun n => -g * wind c (1/2) (c.firstRadius (r0 n)) / Real.log (r0 n),
    limUnder atTop fun n => -g * wind c (1/2) (c.lastRadius (r1 n)) / Real.log (r1 n)), ?_, ?_⟩
  · have h : ∀ (τ : ℕ → Curve → ℝ) (a : ℕ → ℝ), (∀ n, Measurable (τ n)) →
        Measurable fun c : Curve => limUnder atTop fun n => -g * wind c (1/2) (τ n c) / a n := by
      intro τ a hτ
      refine (StronglyMeasurable.limUnder fun n => ?_).measurable
      exact ((measurable_const.mul (measurable_wind measurable_const (hτ n))).div_const _).stronglyMeasurable
    exact (h _ _ fun n => measurable_firstRadius _).prodMk (h _ _ fun n => measurable_lastRadius _)
  intro A hA j₀ j₁ θ hθ h0 h1
  have h2 : Tendsto r1 atTop atTop := tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have h3 : Tendsto r0 atTop (𝓝[>] 0) := by
    have : r0 = fun n => (r1 n)⁻¹ := by
      funext n; simp only [hr0, hr1, one_div]
    rw [this]
    exact tendsto_inv_atTop_nhdsGT_zero.comp h2
  have hhalf : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have key : ∀ (s t : ℕ → ℝ) (j : ℝ), (∀ n, s n ∈ Ioo (0 : ℝ) 1) →
      Tendsto (fun n => -g * θ (s n) / Real.log (t n)) atTop (𝓝 j) →
      Tendsto (fun n => (Real.log (t n))⁻¹) atTop (𝓝 0) →
      (limUnder atTop fun n => -g * wind A (1/2) (s n) / Real.log (t n)) = j := by
    intro s t j hs h hl
    refine Tendsto.limUnder_eq ?_
    have h' := h.add (hl.const_mul (g * θ (1/2)))
    rw [mul_zero, add_zero] at h'
    refine h'.congr fun n => ?_
    rw [wind_eq hθ hhalf (hs n)]
    ring
  have hl1 : Tendsto (fun n => (Real.log (r1 n))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp h2).inv_tendsto_atTop
  have hl0 : Tendsto (fun n => (Real.log (r0 n))⁻¹) atTop (𝓝 0) := by
    have : (fun n => (Real.log (r0 n))⁻¹) = fun n => -(Real.log (r1 n))⁻¹ := by
      funext n
      simp only [hr0, hr1, one_div, Real.log_inv, inv_neg]
    rw [this]
    simpa using hl1.neg
  refine Prod.ext (key _ _ _ (fun n => (first_mem hA ?_).2) (h0.comp h3) hl0)
    (key _ _ _ (fun n => (last_mem hA ?_).2) (h1.comp h2) hl1)
  · exact div_pos one_pos (by positivity)
  · change (0:ℝ) < (n:ℝ)+2
    positivity

end IGBlueprint.Piece

namespace IGBlueprint.Root811

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

/-! ### Node text, word for word -/

/-! ### Pieces -/

theorem windingMeasurable : WindingMeasurable := by
  intro p _
  obtain ⟨f, hf, h⟩ := IGBlueprint.Piece.winding_measurable_fun (AnnularCut.γ p)
  refine ⟨f, hf, fun A hA j hj => ?_⟩
  obtain ⟨θ, hθ, h0, h1⟩ := hj
  exact h A hA j.1 j.2 θ hθ h0 h1

end IGBlueprint.Root811
