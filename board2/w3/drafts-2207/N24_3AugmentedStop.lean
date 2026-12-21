import IGBlueprint.Lib.N24_3ClockStop
import IGBlueprint.Lib.N21_2RationalStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib.RMk

/-- Strict rational event reads suffice for a stopping time on the
usual augmentation of the actual completed source filtration.
This is the strict-event variant of N21_2.rationalRecordStop_augmented. -/
theorem strict_rational_stop_augmented {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {τ : Ω→ℝ≥0}
    (hτ : Measurable τ) (hread : ∀ q : ℚ≥0,Known P (F (q:ℝ≥0)) {ω|τ ω<(q:ℝ≥0)}) :
    IsStoppingTime (usualAugmentation (hullFilt F P) P) (fun ω=>(τ ω:WithTop ℝ≥0)) := by
  intro t
  change MeasurableSet[usualAugmentation (hullFilt F P) P t] {ω|(τ ω:WithTop ℝ≥0)≤t}
  rw [Ito.usualAugmentation_apply]
  refine MeasurableSpace.measurableSet_iInf.2 fun u=>MeasurableSpace.measurableSet_iInf.2 fun hu=>?_
  have hEq : {ω : Ω | (τ ω:WithTop ℝ≥0)≤t}=
      ⋂ q : {q : ℚ≥0//t<(q:ℝ≥0) ∧ (q:ℝ≥0)<u},{ω : Ω|τ ω<(q.1:ℝ≥0)} := by
    ext ω
    simp only [mem_setOf_eq,WithTop.coe_le_coe,mem_iInter]
    constructor
    · intro h q
      exact h.trans_lt q.2.1
    · intro h
      by_contra! hn
      obtain ⟨_,⟨q,rfl⟩,hq,hq'⟩ := InteractingSLE.LocalExt.dense_range_coe_nnrat.exists_between
        (lt_min hn hu)
      exact (not_lt_of_ge (hq'.trans_le (min_le_left _ _)).le)
        (h ⟨q,hq,hq'.trans_le (min_le_right _ _)⟩)
  rw [hEq]
  refine MeasurableSet.iInter fun q=>?_
  obtain ⟨S,hS,hSe⟩ := hread q.1
  have hSet : MeasurableSet[hullFilt F P (q.1:ℝ≥0)] {ω|τ ω<(q.1:ℝ≥0)} := by
    refine MeasurableSpace.measurableSet_inf.2 ⟨measurableSet_lt hτ measurable_const,⟨S,hS,?_⟩⟩
    filter_upwards [hSe] with ω he
    exact propext he
  exact (Ito.le_nullAugmented (hullFilt F P) P u) _
    ((hullFilt F P).mono q.2.2.le _ hSet)

/-- Completed strict rational events may also start with an
almost-everywhere measurable clock, using its actual measurable
version. The event reads transfer on the same conull set. -/
theorem exists_strict_rational_stop_version {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {τ : Ω→ℝ≥0}
    (hτ : AEMeasurable τ P)
    (hread : ∀ q : ℚ≥0,Known P (F (q:ℝ≥0)) {ω|τ ω<(q:ℝ≥0)}) :
    ∃ σ : Ω→ℝ≥0,σ=ᵐ[P] τ ∧
      IsStoppingTime (usualAugmentation (hullFilt F P) P) (fun ω=>(σ ω:WithTop ℝ≥0)) := by
  let σ := hτ.mk τ
  refine ⟨σ,hτ.ae_eq_mk.symm,strict_rational_stop_augmented hτ.measurable_mk ?_⟩
  intro q
  exact N21_3.known_congr (hread q) (hτ.ae_eq_mk.mono fun ω h=>by
    change σ ω<(q:ℝ≥0)↔τ ω<(q:ℝ≥0)
    rw [←h])

end IGBlueprint.Lib.N24_3
