import IGBlueprint.Lib.N29_4ClockSampling

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open InteractingSLE InteractingSLE.Ito
open InteractingSLE.Ito.GenCont InteractingSLE.Sec6.Prop65

/-- The terminal clock value is a stopping time in the right-continuous
sampled filtration. At a level strictly above it the capped clock
reveals its terminal value. -/
theorem terminal_clock_stopping {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → ℝ} (hAa : StronglyAdapted F A)
    {T : ℝ≥0} (hA : ∀ x, IsClockAt A (fun _ => T) x)
    {τ : ℝ≥0 → Ω → ℝ≥0} (hτ : ∀ t, IsStoppingTime F (fun x => (τ t x : WithTop ℝ≥0)))
    (hm : ∀ x, Monotone (τ · x)) (hclock : ∀ t x, A (τ t x) x = min (t : ℝ) (A T x)) :
    IsStoppingTime (usualAugmentation (samplingFiltration hτ hm) P)
      (fun x => ((A T x).toNNReal : WithTop ℝ≥0)) := by
  have hnon (x : Ω) : 0 ≤ A T x := (hA x).zero ▸ (hA x).mono zero_le
  intro u
  rw [usualAugmentation_apply]
  rw [MeasurableSpace.measurableSet_iInf]
  intro v
  rw [MeasurableSpace.measurableSet_iInf]
  intro huv
  have he : {x | ((A T x).toNNReal : WithTop ℝ≥0) ≤ u} = {x | A (τ v x) x ≤ (u : ℝ)} := by
    ext x
    simp only [mem_setOf_eq,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe,hclock,min_le_iff]
    exact ⟨Or.inr,fun h => h.resolve_left (by exact_mod_cast not_le_of_gt huv)⟩
  rw [he]
  exact le_nullAugmented _ _ _ _ (measurableSet_le
    (stronglyAdapted_readAt hAa (fun x => (hA x).cont) hτ hm v).measurable measurable_const)

/-- The sampled filtration at finite stopping times of an augmented
filtration contains the original null sets. -/
theorem sampled_nullAugmented_eq {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {τ : ℝ≥0 → Ω → ℝ≥0}
    (hτ : ∀ t, IsStoppingTime (usualAugmentation F P) (fun x => (τ t x : WithTop ℝ≥0)))
    (hm : ∀ x, Monotone (τ · x)) :
    nullAugmented (samplingFiltration hτ hm) P = samplingFiltration hτ hm := by
  apply Filtration.ext
  funext t
  rw [nullAugmented_apply,sup_eq_left]
  change nullSets P ≤ (hτ t).measurableSpace
  have hle : usualAugmentation F P 0 ≤ (hτ t).measurableSpace := by
    have h := IsStoppingTime.measurableSpace_mono (isStoppingTime_const (usualAugmentation F P) 0) (hτ t)
      (fun x => WithTop.coe_le_coe.2 (zero_le (a := τ t x)))
    rwa [IsStoppingTime.measurableSpace_const] at h
  exact (nullSets_le_usualAugmentation F P 0).trans hle

/-- Bounded-clock sampling of a path that is constant on the clock's
flats is continuous, even if the selected level times jump. -/
theorem continuous_readAt_clock {Ω : Type} {A M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hA : ∀ x, IsClockAt A (fun _ => T) x)
    (hc : ∀ x, Continuous (M · x))
    (hf : ∀ x s t, s ≤ t → A s x = A t x → M s x = M t x)
    {τ : ℝ≥0 → Ω → ℝ≥0} (hclock : ∀ t x, A (τ t x) x = min (t : ℝ) (A T x)) :
    ∀ x, Continuous (readAt M τ · x) := by
  intro x
  have h := continuous_comp_lvl (hA x) (hc x) (hf x)
  apply h.congr
  intro t
  let l := lvl A (fun _ => T) (fun _ => (t : ℝ)) x
  have he : A (τ t x) x = A l x := (hclock t x).trans ((hA x).clock_lvl (L := fun _ => (t : ℝ)) t.2).symm
  rcases le_total l (τ t x) with hle|hle
  · exact hf x _ _ hle he.symm
  · exact (hf x _ _ hle he).symm

end IGBlueprint.Lib.N29_4
