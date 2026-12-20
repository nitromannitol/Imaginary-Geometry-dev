import InteractingSLE.Spec.Restart.StoppedK2ClauseFrz
import InteractingSLE.Spec.Sec2.RestartMarkov
import InteractingSLE.Spec.Ito.FiltrationBasic

/-! A continuous frozen coordinate of an actual integrated evolution is
adapted on the usual filtration, including its terminal value. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory InteractingSLE InteractingSLE.Ito
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ}

theorem ambient_frozen_adapted (hF : usualAugmentation F P=F)
    (hW : AdaptedBefore F ζ W) (hWm : ∀ t, Measurable (W t))
    (hgood : ∀ᵐ ω ∂P, 0<ζ ω ∧ Continuous (W · ω) ∧
      ∀ t : ℝ≥0, ζ ω≤(t:ℝ≥0∞) → W t ω=W (ζ ω).toNNReal ω) :
    Adapted F W := by
  intro t
  have hnull (S : Set Ω) (hS : MeasurableSet S) (hS0 : P S=0) : MeasurableSet[F t] S := by
    rw [← hF]
    exact measurableSet_usualAugmentation_of_null hS hS0 t
  refine Sec2.Restart.measurable_of_ae_eq_of_null (P:=P) (F.le t) hnull
    (Restart.StoppedK2.measurable_frz hW t) (hWm t) ?_
  · filter_upwards [hgood] with ω hω
    by_cases ht : ζ ω=⊤
    · exact Restart.StoppedK2.frz_of_eq_top ht t
    · rw [Restart.StoppedK2.frz_eq_min hω.1 ht hω.2.1.continuousOn]
      by_cases hle : t≤(ζ ω).toNNReal
      · rw [min_eq_left hle]
      · rw [min_eq_right (le_of_not_ge hle)]
        exact (hω.2.2 t (by rw [← ENNReal.coe_toNNReal ht]; exact ENNReal.coe_le_coe.2 (le_of_not_ge hle))).symm

end IGBlueprint.Lib.N4_1
