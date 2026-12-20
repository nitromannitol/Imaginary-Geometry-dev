import InteractingSLE.Spec.Ito.GenCvTimeChange

/-! Protected announcing stops can be moved in both directions along
the common capacity clock. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set InteractingSLE.Ito.GenCont
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {F : Filtration ℝ≥0 mΩ} {a s : ℝ≥0 → Ω → ℝ≥0}

/-- Sending an original stopping time through a strictly increasing
clock gives a stopping time in the inverse-clock filtration. -/
theorem ambient_clock_stop_image
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω : WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω))
    (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω = u)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    IsStoppingTime (samplingFiltration ha ham) (fun ω => (s (τ ω) ω : WithTop ℝ≥0)) := by
  intro u
  change MeasurableSet[(ha u).measurableSpace] {ω | (s (τ ω) ω : WithTop ℝ≥0) ≤ u}
  have he : {ω | (s (τ ω) ω : WithTop ℝ≥0) ≤ u} =
      {ω | (τ ω : WithTop ℝ≥0) ≤ (a u ω : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_setOf_eq,WithTop.coe_le_coe]
    calc
      s (τ ω) ω ≤ u ↔ s (τ ω) ω ≤ s (a u ω) ω := by rw [hInv]
      _ ↔ τ ω ≤ a u ω := (hs ω).le_iff_le
  rw [he]
  exact IsStoppingTime.measurableSet_stopping_time_le hτ (ha u)

/-- Conversely, a finite stop of the sampled filtration gives an
original stopping time, since a strictly increasing full clock has
a rational capacity between every two distinct times. -/
theorem ambient_clock_stop_original [F.IsRightContinuous]
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω : WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω))
    (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω = u)
    {η : Ω → ℝ≥0} (hη : IsStoppingTime (samplingFiltration ha ham)
      (fun ω => (η ω : WithTop ℝ≥0))) :
    IsStoppingTime F (fun ω => (a (η ω) ω : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  have he : {ω | (a (η ω) ω : WithTop ℝ≥0) < t} =
      ⋃ q : ℚ, {ω | η ω ≤ Real.toNNReal q} ∩ {ω | a (Real.toNNReal q) ω < t} := by
    ext ω
    simp only [mem_setOf_eq,WithTop.coe_lt_coe,mem_iUnion,mem_inter_iff]
    constructor
    · intro hw
      have hlt : η ω < s t ω := by rw [← hInv (η ω) ω]; exact hs ω hw
      obtain ⟨q,-,hq,hq'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 hlt
      refine ⟨q,hq.le,?_⟩
      apply (hs ω).lt_iff_lt.1
      rw [hInv]
      exact hq'
    · rintro ⟨q,hq,hqt⟩
      exact (ham ω hq).trans_lt hqt
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  let u := Real.toNNReal q
  have hηu : MeasurableSet[(ha u).measurableSpace] {ω | η ω ≤ u} := by
    have h := hη u
    change MeasurableSet[(ha u).measurableSpace] {ω | (η ω : WithTop ℝ≥0) ≤ u} at h
    simpa only [WithTop.coe_le_coe] using h
  have h1 : MeasurableSet[F t] ({ω | η ω ≤ u} ∩ {ω | a u ω ≤ t}) := by
    simpa only [WithTop.coe_le_coe] using hηu.2 t
  have h2 : MeasurableSet[F t] {ω | a u ω < t} := by
    simpa only [WithTop.coe_lt_coe] using (ha u).measurableSet_lt t
  have heq : {ω | η ω ≤ u} ∩ {ω | a u ω < t} =
      ({ω | η ω ≤ u} ∩ {ω | a u ω ≤ t}) ∩ {ω | a u ω < t} := by
    ext ω
    simp only [mem_inter_iff,mem_setOf_eq]
    exact ⟨fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [heq]
  exact h1.inter h2

end IGBlueprint.Lib.N4_1
