import IGBlueprint.Lib.N24_4EventTest

/-! Pass from mixing of events to mixing of bounded complex observables. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N24_4

theorem bounded_mix {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T : Ω → Ω}
    (hm : m ≤ mΩ) (hT : MeasurePreserving T P P)
    (ht : ∀ A B, MeasurableSet[m] A → MeasurableSet[m] B →
      Tendsto (corr P T A B) atTop (𝓝 (P.real A * P.real B)))
    {f g : Ω → ℂ} (hf : Measurable[m] f) (hg : Measurable[m] g)
    (hb : ∀ᵐ x ∂P, ‖f x‖ ≤ 1) (hb' : ∀ᵐ x ∂P, ‖g x‖ ≤ 1) : factors P T f g := by
  refine extend_tests hT (s := eventTests m) ?_ ?_ ?_
    (MemLp.of_bound (hf.mono hm le_rfl).aestronglyMeasurable 1 hb)
    (MemLp.of_bound (hg.mono hm le_rfl).aestronglyMeasurable 1 hb')
    (separates_events hm hf hb)
    (separates_events hm (Complex.continuous_conj.measurable.comp hg) ?_)
  · rintro _ ⟨A,hA,rfl⟩
    exact (memLp_const _).indicator (hm _ hA)
  · rintro _ ⟨A,hA,rfl⟩
    refine ⟨A,hA,?_⟩
    funext x
    by_cases h : x ∈ A <;> simp [h]
  · rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
    exact (event_factors_iff hT.measurable (hm _ hA) (hm _ hB)).2 (ht A B hA hB)
  · simpa only [Function.comp_apply,RCLike.norm_conj] using hb'

end IGBlueprint.Lib.N24_4
