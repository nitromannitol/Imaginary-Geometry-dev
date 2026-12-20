import IGBlueprint.Lib.N22_1MarkedSlices

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N20_0

theorem absolute_sampler_cont (p : Seed) {Q : Measure N21_2.EntranceSample} {F : N21_2.EntranceSample→PlaneField}
    (hF : Measurable F) : ∀ᵐ z∂(Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F),z.1∈planeCont := by
  apply (ae_map_iff (measurable_absoluteSampler p hF).aemeasurable (measurableSet_planeCont.preimage measurable_fst)).2
  exact ae_of_all _ fun z=>liftRay_cont (decodePlane_cont (z.1.1 0).1) z.2

/-- The absolute stopped observation has sigma-finite intensity. Anchor
at the first negative integer before the stop, then read the marked
integer at that anchor. Each such slice has mass at most one before the
common intensity scaling. -/
theorem sigmaFinite_markedObservation (p : Seed) {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    {F : N21_2.EntranceSample→PlaneField} (hF : Measurable F) {τ : PlaneRay→ℝ}
    (hτ : AEMeasurable τ (((Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)).map Prod.fst)) :
    SigmaFinite (((Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)).map (markedObservation τ)) := by
  let J := (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
  have ht : AEMeasurable (τ ∘ Prod.fst) J := hτ.comp_measurable measurable_fst
  have hH : AEMeasurable (markedObservation τ) J := ht.prodMk (aemeasurable_absolute measurable_fst (absolute_sampler_cont p (Q:=Q) hF) ht)
  let S (j : ℕ×ℤ) := anchorSlice (-(j.1:ℝ)) j.2
  have hSm (j : ℕ×ℤ) : MeasurableSet (S j) := measurableSet_anchorSlice _ _
  have hCover : ⋃ j,S j=univ := by
    ext z
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt (-z.1)
    exact ⟨(n,anchorIndex (-(n:ℝ)) z),by change -(n:ℝ)<z.1 ∧ _;exact ⟨by linarith,rfl⟩⟩
  apply Measure.sigmaFinite_of_countable (countable_range S)
  · rintro _ ⟨j,rfl⟩
    change (J.map (markedObservation τ)) (S j)<⊤
    rw [Measure.map_apply_of_aemeasurable hH (hSm j)]
    have he := marked_slice_eq p (-(j.1:ℝ)) j.2 (Q:=Q) hF τ
    have hMass := congrArg (fun μ : Measure (PlaneRay×PlaneField)=>μ univ) he
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.restrict_apply MeasurableSet.univ,univ_inter] at hMass
    rw [hMass]
    exact measure_lt_top _ _
  · rw [sUnion_range,hCover]

end IGBlueprint.Lib.N22_1
