import IGBlueprint.Lib.N3_2RetargetAdapted

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open InteractingSLE.ZhanGT4

/-- The time primitive of an entrance-integrable rate is adapted
on the entire alive event, even when no value at the seed is
adapted. The singleton at time zero has zero integration mass. -/
theorem positive_rate_primitive_adapted {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {S : Ω→ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω=>(S ω:WithTop ℝ≥0))
    {g : Ω→ℝ→ℝ} (hc : ∀ ω,ContinuousOn (fun t : ℝ≥0=>g ω t) (Ioc 0 (S ω)))
    (hm : ∀ t : ℝ≥0,0<t→Measurable[𝓕 t] ({ω|t≤S ω}.indicator fun ω=>g ω t)) :
    ∀ t : ℝ≥0,Measurable[𝓕 t] ({ω|t≤S ω}.indicator fun ω=>∫ u in (0:ℝ)..t,g ω u) := by
  let X (t : ℝ≥0) (ω : Ω) := if 0<t then g ω t else 0
  have hXc (ω : Ω) : ContinuousOn (X · ω) (Ioc 0 (S ω)) :=
    (hc ω).congr (fun t ht=>by simp [X,ht.1])
  have hXm (t : ℝ≥0) : Measurable[𝓕 t] ({ω|t≤S ω}.indicator (X t)) := by
    by_cases ht : 0<t
    · simpa [X,ht] using hm t ht
    · simp [X,ht]
  have hp := isStronglyPredictable_positiveStopped 𝓕 hXm hXc
  intro t
  have h := (A1Asm.measurable_integral_of_progressive hp.isStronglyProgressive t).indicator
    (A1Common.measurableSet_le_stop hS t)
  apply A1Common.measurable_mask_congr _ h
  intro ω hω
  apply intervalIntegral.integral_congr_ae
  exact ae_of_all _ fun u hu=>by
    rw [uIoc_of_le t.coe_nonneg] at hu
    have hu' : 0<u.toNNReal := Real.toNNReal_pos.2 hu.1
    have hs : u.toNNReal≤S ω := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans hω
    simp [positiveStopped,X,hu',hs,Real.coe_toNNReal _ hu.1.le]

end IGBlueprint.Lib.N3_2
