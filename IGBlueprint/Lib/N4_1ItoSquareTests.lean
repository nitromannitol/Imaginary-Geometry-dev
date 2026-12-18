import IGBlueprint.Lib.N4_1ItoSquareStep

/-! Bounded adapted test coefficients for the image bracket. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M D G H I : ℝ≥0 → Ω → ℝ} {K : ℝ}

theorem square_adapted (hm : StronglyAdapted 𝓕 M) (hd : StronglyAdapted 𝓕 D)
    (hg : StronglyAdapted 𝓕 G) (hh : StronglyAdapted 𝓕 H) (hi : StronglyAdapted 𝓕 I) :
    StronglyAdapted 𝓕 (squareLinear M G (fun t ω => D t ω - 2*H t ω*M t ω) D) ∧
    StronglyAdapted 𝓕 (squareSecond G H D) ∧
    StronglyAdapted 𝓕 (fun t ω => G t ω ^ 2 - I t ω) := by
  have hp : StronglyAdapted 𝓕 (fun t ω => D t ω - 2*H t ω*M t ω) :=
    fun t => (hd t).sub ((stronglyMeasurable_const.mul (hh t)).mul (hm t))
  have hd2 (t) : StronglyMeasurable[𝓕 t] (fun x => D t x ^ 2) := by
    simp only [sq]
    exact (hd t).mul (hd t)
  simp only [StronglyAdapted,squareLinear,squareSecond,sq]
  exact ⟨fun t => ((stronglyMeasurable_const.mul (hg t)).mul (hp t)).sub
      ((stronglyMeasurable_const.mul (hm t)).mul (hd2 t)),
    fun t => ((stronglyMeasurable_const.mul (hg t)).mul (hh t)).add (hd2 t),
    fun t => ((hg t).mul (hg t)).sub (hi t)⟩

theorem square_bounds (hk : 0 ≤ K)
    (hm : ∀ t ω, |M t ω| ≤ K) (hd : ∀ t ω, |D t ω| ≤ K)
    (hg : ∀ t ω, |G t ω| ≤ K) (hh : ∀ t ω, |H t ω| ≤ K)
    (hi : ∀ t ω, |I t ω| ≤ K) :
    (∀ t ω, |squareLinear M G (fun r x => D r x - 2*H r x*M r x) D t ω| ≤
      2*K*(K+2*K*K) + 2*K*K^2) ∧
    (∀ t ω, |squareSecond G H D t ω| ≤ 2*K*K + K^2) ∧
    (∀ t ω, |G t ω ^ 2 - I t ω| ≤ K^2 + K) := by
  have two {x y L : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ L) : |2*x*y| ≤ 2*K*L := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hy (abs_nonneg _) (by positivity)
  have hs {x : ℝ} (h : |x| ≤ K) : |x^2| ≤ K^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  refine ⟨fun t ω => ?_,fun t ω => ?_,fun t ω => ?_⟩
  · exact (abs_sub _ _).trans (add_le_add
      (two (hg t ω) ((abs_sub _ _).trans (add_le_add (hd t ω) (two (hh t ω) (hm t ω)))))
      (two (hm t ω) (hs (hd t ω))))
  · exact (abs_add_le _ _).trans (add_le_add (two (hg t ω) (hh t ω)) (hs (hd t ω)))
  · exact (abs_sub _ _).trans (add_le_add (hs (hg t ω)) (hi t ω))

end IGBlueprint.Lib.N4_1
