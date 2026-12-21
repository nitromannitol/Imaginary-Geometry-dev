import IGBlueprint.Lib.N22_1AnchorSampler
import IGBlueprint.Lib.N22_1AbsoluteRead

noncomputable section
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N20_0

/-- A Borel version of the bank integer at a deterministic point of a
retained continuous history. -/
def anchorIndex (a : ℝ) (z : MarkedHistory) : ℤ := (planeContinuous z.2).index a

theorem measurable_anchorIndex (a : ℝ) : Measurable (anchorIndex a) := by
  unfold anchorIndex
  simp_rw [turnIndex_eq]
  exact measurable_turnIndex.comp (measurable_planeEval (measurable_planeContinuous.comp measurable_snd) (fun z=>planeContinuous_cont z.2) measurable_const).1

def anchorSlice (a : ℝ) (i : ℤ) : Set MarkedHistory := {z|a < z.1 ∧ anchorIndex a z=i}

theorem measurableSet_anchorSlice (a : ℝ) (i : ℤ) : MeasurableSet (anchorSlice a i) :=
  (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_eq_fun (measurable_anchorIndex a) measurable_const)

def markedObservation (τ : PlaneRay→ℝ) (x : PlaneRay×PlaneField) : MarkedHistory := (τ x.1,x.1.absolute (τ x.1))

theorem anchorIndex_absolute {e : PlaneRay} (hc : e∈planeCont) {a t : ℝ} (ha : a ≤ t) :
    anchorIndex a (t,e.absolute t)=e.index a := by
  have hc' : e.absolute t∈planeCont := ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),hc.1.2.comp (continuous_const.min continuous_id)⟩,hc.2.comp (continuous_const.min continuous_id)⟩
  change (planeContinuous (e.absolute t)).index a=e.index a
  rw [planeContinuous,if_pos hc']
  simp only [PlaneRay.index,PlaneRay.absolute,Function.comp_apply,min_eq_right ha]

/-- A slice of an absolute stopped observation at a fixed earlier cut
retains exactly the corresponding anchored component, restricted to
stops occurring strictly later than the anchor. -/
theorem marked_slice_eq (p : Seed) (a : ℝ) (i : ℤ) {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    {F : N21_2.EntranceSample→PlaneField} (hF : Measurable F) (τ : PlaneRay→ℝ) :
    let J := (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
    let Jᵢ := Q.map (anchoredSampler p a i F)
    J.restrict (markedObservation τ ⁻¹' anchorSlice a i)=Jᵢ.restrict {x|a < τ x.1} := by
  intro J Jᵢ
  let E := markedObservation τ ⁻¹' anchorSlice a i
  let T := {x : PlaneRay×PlaneField|a < τ x.1}
  have hs : J=Measure.sum (fun j : ℤ=>Q.map (anchoredSampler p a j F)) := absolute_eq_anchor_sum p a hF
  change J.restrict E=Jᵢ.restrict T
  rw [hs,Measure.restrict_sum_of_countable]
  have hEach (j : ℤ) : (Q.map (anchoredSampler p a j F)).restrict E=
      if j=i then Jᵢ.restrict T else 0 := by
    let R := anchoredSampler p a j F
    have hR := measurable_anchoredSampler p a j hF
    have hI : ∀ᵐ z∂Q.map R,z.1.index a=j ∧ z.1∈planeCont := by
      let L : Set (PlaneRay×PlaneField) := {z|anchorIndex a (0,z.1)=j ∧ z.1∈planeCont}
      have hL : MeasurableSet L := (measurableSet_eq_fun ((measurable_anchorIndex a).comp (measurable_const.prodMk measurable_fst)) measurable_const).inter
        (measurableSet_planeCont.preimage measurable_fst)
      have hC (x : N21_2.EntranceSample) : (R x).1∈planeCont := liftRay_cont (decodePlane_cont (x.1 0).1) _
      have hL' : ∀ᵐ z∂Q.map R,z∈L := (ae_map_iff hR.aemeasurable hL).2 (ae_of_all Q fun x=>by
        refine ⟨?_,hC x⟩
        change (planeContinuous (R x).1).index a=j
        rw [planeContinuous,if_pos (hC x)]
        exact anchoredSampler_index p a j F x)
      filter_upwards [hL'] with z hz
      refine ⟨?_,hz.2⟩
      have hi := hz.1
      change (planeContinuous z.1).index a=j at hi
      rwa [planeContinuous,if_pos hz.2] at hi
    by_cases hji : j=i
    · subst j
      simp only [if_pos rfl]
      apply Measure.restrict_congr_set
      filter_upwards [hI] with z hz
      apply propext
      change (a < τ z.1 ∧ anchorIndex a (τ z.1,z.1.absolute (τ z.1))=i) ↔ a < τ z.1
      by_cases ht : a < τ z.1
      · rw [anchorIndex_absolute hz.2 ht.le,hz.1];simp [ht]
      · simp [ht]
    · rw [if_neg hji]
      apply Measure.restrict_eq_zero.2
      change (Q.map R) E=0
      have hAE : ∀ᵐ z∂Q.map R,z∉E := by
        filter_upwards [hI] with z hz
        change ¬(a < τ z.1 ∧ anchorIndex a (τ z.1,z.1.absolute (τ z.1))=i)
        rintro ⟨ht,h⟩
        rw [anchorIndex_absolute hz.2 ht.le,hz.1] at h
        exact hji h
      simpa only [not_not,setOf_mem_eq] using ae_iff.mp hAE
  simp_rw [hEach]
  ext B hB
  rw [Measure.sum_apply _ hB]
  refine (tsum_congr fun j=>?_).trans (tsum_ite_eq i (fun _=>Jᵢ.restrict T B))
  by_cases hj : j=i <;> simp [hj]

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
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
end
