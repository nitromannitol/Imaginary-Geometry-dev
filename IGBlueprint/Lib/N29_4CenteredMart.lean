import IGBlueprint.Lib.N29_4ExteriorMoments

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Affine rescaling preserves the mean martingale and converts its
second-moment martingale to the corresponding centered bracket identity. -/
theorem centered_martingales {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {Y Z : ℝ≥0 → Ω → ℝ}
    (hY : Martingale Y F P) (hZ : Martingale Z F P)
    (hYc : ∀ x, Continuous (Y · x)) (hZc : ∀ x, Continuous (Z · x))
    {M Q : ℝ≥0 → Ω → ℝ} (hYZ : ∀ᵐ x ∂P, ∀ t, Y t x = M t x ∧ Z t x = M t x^2-Q t x)
    (a b : ℝ) :
    ∃ U V : ℝ≥0 → Ω → ℝ, Martingale U F P ∧ Martingale V F P ∧
      (∀ x, Continuous (U · x)) ∧ (∀ x, Continuous (V · x)) ∧
      ∀ᵐ x ∂P, ∀ t, U t x = a*(M t x-b) ∧ V t x = (U t x)^2-a^2*Q t x := by
  let U := fun t x => a*(Y t x-b)
  let V := fun t x => a^2*(Z t x-2*b*Y t x+b^2)
  have hU : Martingale U F P := (hY.sub (martingale_const F P b)).smul a
  have hV : Martingale V F P :=
    ((hZ.sub (hY.smul (2*b))).add (martingale_const F P (b^2))).smul (a^2)
  refine ⟨U,V,hU,hV,fun x => continuous_const.mul ((hYc x).sub continuous_const),
    fun x => continuous_const.mul (((hZc x).sub (continuous_const.mul (hYc x))).add continuous_const),?_⟩
  filter_upwards [hYZ] with x hx t
  obtain ⟨hy,hz⟩ := hx t
  dsimp [U,V]
  rw [hy,hz]
  exact ⟨rfl,by ring⟩

end IGBlueprint.Lib.N29_4
