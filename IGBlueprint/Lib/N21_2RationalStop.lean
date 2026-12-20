import IGBlueprint.Lib.N21_1DiskRestartRecordStop
import IGBlueprint.Lib.N21_2ReciprocalRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (hullFilt le_hullFilt)
open IGBlueprint.Lib.N2_2Integrand (filt)

/-- Countably many stopping-event reads suffice on the usual augmented
experiment, which is right continuous. -/
def RationalRecordStop (P : Measure Radial) (τ : Radial→ℝ≥0) : Prop :=
  Measurable τ ∧ ∀ t : ℚ≥0,Known P (observed (fun r=>r.past (t:ℝ≥0))) {r | τ r ≤ (t:ℝ≥0)}

theorem rationalRecordStop_augmented {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω→Radial}
    (hXm : Measurable X) (hXa : Adapted F (fun t ω=>(X ω).past t))
    {τ : Radial→ℝ≥0} (hτ : RationalRecordStop (P.map X) τ) :
    IsStoppingTime (filt (hullFilt F P) P) (fun ω=>(τ (X ω):WithTop ℝ≥0)) := by
  intro t
  change MeasurableSet[usualAugmentation (hullFilt F P) P t] {ω | (τ (X ω):WithTop ℝ≥0) ≤ t}
  rw [Ito.usualAugmentation_apply]
  refine MeasurableSpace.measurableSet_iInf.2 fun u=>MeasurableSpace.measurableSet_iInf.2 fun hu=>?_
  have hEq : {ω : Ω | (τ (X ω):WithTop ℝ≥0) ≤ t}=
      ⋂ q : {q : ℚ≥0 // t < (q:ℝ≥0) ∧ (q:ℝ≥0)<u}, {ω : Ω | τ (X ω) ≤ (q.1:ℝ≥0)} := by
    ext ω
    simp only [mem_setOf_eq,WithTop.coe_le_coe,mem_iInter]
    constructor
    · intro h q
      exact h.trans q.2.1.le
    · intro h
      by_contra! hn
      obtain ⟨_,⟨q,rfl⟩,hq,hq'⟩ := InteractingSLE.LocalExt.dense_range_coe_nnrat.exists_between (lt_min hn hu)
      exact (not_le_of_gt (hq'.trans_le (min_le_left _ _))) (h ⟨q,hq,hq'.trans_le (min_le_right _ _)⟩)
  rw [hEq]
  refine MeasurableSet.iInter fun q=>?_
  obtain ⟨A,hA,hAe⟩ := hτ.2 q.1
  obtain ⟨S,hS,rfl⟩ := hA
  have hSet : MeasurableSet[hullFilt F P (q.1:ℝ≥0)] {ω : Ω | τ (X ω) ≤ (q.1:ℝ≥0)} := by
    refine MeasurableSpace.measurableSet_inf.2 ⟨measurableSet_le (hτ.1.comp hXm) measurable_const,
      ⟨(fun ω=>(X ω).past (q.1:ℝ≥0)) ⁻¹' S,hXa _ hS,?_⟩⟩
    filter_upwards [ae_of_ae_map hXm.aemeasurable hAe] with ω h
    exact propext h
  exact (Ito.le_nullAugmented (hullFilt F P) P u) _ ((hullFilt F P).mono q.2.2.le _ hSet)

end IGBlueprint.Lib.N21_2
