import IGBlueprint.Lib.N21_2GapCompare

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N21_2

/-- Continuous contracting differences cannot change their initial order. -/
theorem nonneg_of_abs_antitone {D : ℝ→ℝ} {a b : ℝ} (hab : a≤b)
    (hc : ContinuousOn D (Icc a b)) (h : AntitoneOn (fun u=>|D u|) (Icc a b))
    (ha : 0≤D a) : ∀ u∈Icc a b,0≤D u := by
  intro u hu
  by_contra! hneg
  have hh : (0:ℝ)∈Icc (D u) (D a) := ⟨hneg.le,ha⟩
  obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc' hu.1 (hc.mono (Icc_subset_Icc le_rfl hu.2)) hh
  have hh' := h (Icc_subset_Icc le_rfl hu.2 hv) hu hv.2
  change |D u|≤|D v| at hh'
  rw [hv0,abs_zero] at hh'
  exact (not_lt_of_ge hh') (abs_pos.mpr hneg.ne)

theorem nonpos_of_abs_antitone {D : ℝ→ℝ} {a b : ℝ} (hab : a≤b)
    (hc : ContinuousOn D (Icc a b)) (h : AntitoneOn (fun u=>|D u|) (Icc a b))
    (ha : D a≤0) : ∀ u∈Icc a b,D u≤0 := by
  intro u hu
  have hh := nonneg_of_abs_antitone (D:=fun v=>-D v) hab hc.neg
    (by simpa only [abs_neg] using h) (neg_nonneg.mpr ha) u hu
  exact neg_nonneg.mp hh

end IGBlueprint.Lib.N21_2
