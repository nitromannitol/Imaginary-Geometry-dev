import IGBlueprint.Lib.N22_1ExitClock

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0

/-- The actual terminal exit capacity is a marked record stop. -/
theorem exit_time_recordStop {P : Measure PlaneRay} {V : Window}
    (hP : ∀ᵐ e∂P,e∈planeCont ∧ e.stoppedAt V) :
    RecordStop P PlaneRay.absolute (fun e=>e.exitTime V) := by
  refine ⟨aemeasurable_exitTime measurable_id (hP.mono fun _ h=>h.1) V,?_⟩
  intro s
  refine ⟨(fun e : PlaneRay=>e.absolute s) ⁻¹' hitPast V,
    MeasurableSpace.measurableSet_comap.2 ⟨_,measurableSet_hitPast V,rfl⟩,?_⟩
  filter_upwards [hP] with e he
  exact (hitPast_absolute_iff he.1 he.2.1 he.2.2.1).symm

end IGBlueprint.Lib.N22_1
