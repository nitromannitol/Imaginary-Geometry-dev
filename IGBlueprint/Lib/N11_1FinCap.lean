import IGBlueprint.Lib.N11_1FinCapEqv
import IGBlueprint.Lib.N11_1FinCapRed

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

/-- **The step `CapDensity` of node 11.1.** -/
theorem capDensity : CapDensity := by
  intro k δ B n N _ _ C hC s m h hS
  have hv := hC.2.2.2.1
  have P1 := prob_field (C.A true) k
  have P0 := prob_field (C.A false) k
  have Q1 : IsProbabilityMeasure (((C.A true).d.w.field k).map (obs k (C.A true))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_obs (hv true)).aemeasurable).2 P1
  have Q0 : IsProbabilityMeasure (((C.A false).d.w.field k).map (obs k (C.A false))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_obs (hv false)).aemeasurable).2 P0
  have he : Equivalent (((C.A true).d.w.field k).map (obs k (C.A true)))
      (((C.A false).d.w.field k).map (obs k (C.A false))) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have e : ((C.A true).d.w.field k).map (obs k (C.A true)) =
          ((C.A false).d.w.field k).map (obs k (C.A false)) := by
        ext A _
        rcases (Set.subsingleton_of_subsingleton (s := A)).eq_empty_or_singleton with rfl | ⟨a, rfl⟩
        · simp
        · have ha : ({a} : Set (Row 0)) = Set.univ := Set.eq_univ_of_forall fun b => Subsingleton.elim b a
          rw [ha, measure_univ, measure_univ]
      rw [e]
      exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
    · exact obs_equiv hC h hS hn
  obtain ⟨D, hD, hBD⟩ := exists_pos_density he
  exact ⟨D, hD, pair_density hC h hS hD.1 (fun y => (hD.2 y).2) hBD⟩

end IGBlueprint.Lib.N11_1FinCap
