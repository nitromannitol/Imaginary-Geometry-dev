import IGBlueprint.Lib.N11_1FinCapLaw
import IGBlueprint.Lib.N11_1FinCapRim
import IGBlueprint.Lib.N11_1FinCapCon

/-! # Node 11.1: `CapDensity`

The laws of the observations in the gates are equivalent (`obs_equiv`), so they differ by a positive finite
density (`exists_pos_density`); this density is also the density of the pairs (`pair_density`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal
open IGBlueprint.Lib.N11_1FinDefs

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

/-- Equivalent laws differ by a density which is everywhere positive and finite. -/
theorem exists_pos_density {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : Equivalent μ ν) : ∃ D : Y → ℝ≥0∞, N11_1FinAff.Pos D ∧ μ = ν.withDensity D := by
  classical
  set g := μ.rnDeriv ν with hg
  have hm : Measurable g := Measure.measurable_rnDeriv μ ν
  have hS : MeasurableSet {y | g y ≠ 0 ∧ g y ≠ ∞} :=
    (hm (measurableSet_singleton 0).compl).inter (hm (measurableSet_singleton ∞).compl)
  refine ⟨fun y => if g y ≠ 0 ∧ g y ≠ ∞ then g y else 1, ⟨Measurable.ite hS hm measurable_const, fun y => ?_⟩, ?_⟩
  · by_cases hy : g y ≠ 0 ∧ g y ≠ ∞
    · simp only [hy, ne_eq, not_false_eq_true, and_self, ite_true]
    · simp only [hy, ite_false, ne_eq, one_ne_zero, not_false_eq_true, ENNReal.one_ne_top, and_self]
  · have h1 : g =ᵐ[ν] fun y => if g y ≠ 0 ∧ g y ≠ ∞ then g y else 1 := by
      filter_upwards [Measure.rnDeriv_lt_top μ ν, Measure.rnDeriv_pos' h.2] with y h2 h3
      rw [ite_eq_left ⟨h3.ne', h2.ne⟩]
    rw [← withDensity_congr_ae h1]
    exact (Measure.withDensity_rnDeriv_eq μ ν h.1).symm

end IGBlueprint.Lib.N11_1FinCap
