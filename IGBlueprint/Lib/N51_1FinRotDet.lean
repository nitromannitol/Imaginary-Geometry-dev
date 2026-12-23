import IGBlueprint.Lib.N51_1FinDefs
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.CurveBorel

/-!
# Node 51.1: the skeleton and area

`skelStep`: the faces of a dense family of points determine the skeleton. `areaStep`: the theorem of Fubini, from the joint measurability of
the skeleton. `chartArea`: a chart keeps null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib

/-! ### The skeleton -/

theorem half_open : IsOpen half := N1_1.isOpen_half

theorem H_open : IsOpen H := QuantumZipper.isOpen_H

theorem skel_closed (T : BoundaryTree) : IsClosed T.skeleton := isClosed_closure

theorem front_sub (T : BoundaryTree) : frontier half ⊆ T.skeleton := subset_union_left.trans subset_closure

theorem skel_in {T : BoundaryTree} (h : ∀ i, (T i).trace ⊆ closure half) : T.skeleton ⊆ closure half :=
  closure_minimal (union_subset frontier_subset_closure (iUnion_subset h)) isClosed_closure

/-- A point of the half-plane off the skeleton is in a listed face. -/
theorem mem_face {T : BoundaryTree} {z : ℕ → ℂ} (hz : denseList hWin z) {x : ℂ} (hx : x ∈ H) (h : pt x ∉ T.skeleton) :
    ∃ i, pt x ∈ T.face (z i) := by
  have ho : IsOpen (H ∩ pt ⁻¹' T.skeletonᶜ) := H_open.inter ((skel_closed T).isOpen_compl.preimage OnePoint.continuous_coe)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho x ⟨hx, h⟩
  obtain ⟨_, hi, i, rfl⟩ := mem_closure_iff.1 (hz.2 hx) _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  refine ⟨i, ?_, ⟨x, hx, rfl⟩⟩
  have hc : IsPreconnected (pt '' Metric.ball x r) := (convex_ball x r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  exact hc.subset_connectedComponentIn ⟨_, hi, rfl⟩ (image_subset_iff.2 fun y hy => (hb hy).2) ⟨x, Metric.mem_ball_self hr, rfl⟩

theorem skel_le {T T' : BoundaryTree} {z : ℕ → ℂ} (hz : denseList hWin z) (h' : ∀ i, (T' i).trace ⊆ closure half)
    (h : ∀ i, T.face (z i) = T'.face (z i)) : T'.skeleton ⊆ T.skeleton := by
  intro p hp
  by_contra hn
  have hph : p ∈ half := by
    by_contra h0
    exact hn (front_sub T ⟨skel_in h' hp, fun h1 => h0 (interior_subset h1)⟩)
  obtain ⟨x, hx, rfl⟩ := hph
  obtain ⟨i, hi⟩ := mem_face hz hx hn
  rw [h i] at hi
  exact connectedComponentIn_subset _ _ hi.1 hp

/-- **The cells determine the skeleton.** -/
theorem skelStep : SkelStep := fun _ _ _ hz h h' hi =>
  (skel_le hz h fun i => (hi i).2.2.symm).antisymm (skel_le hz h' fun i => (hi i).2.2)

/-! ### Area -/

/-- The curves which avoid an open set. -/
theorem meas_avoid {B : Set Sph} (hB : IsOpen B) : MeasurableSet {c : Curve | Disjoint c.trace B} := by
  obtain ⟨Q, hQ, hQd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  have e : {c : Curve | Disjoint c.trace B} = ⋂ t ∈ Q, {c : Curve | c.run t ∈ Bᶜ} := by
    ext c
    simp only [mem_iInter]
    constructor
    · exact fun h t _ => disjoint_left.1 h ⟨t, t.2, rfl⟩
    · intro h
      have hc : IsClosed {t : unitInterval | c.run t ∈ Bᶜ} :=
        hB.isClosed_compl.preimage (continuousOn_iff_continuous_domRestrict.1 (N1_2.continuousOn_run c))
      refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hc.closure_subset_iff.2 h (hQd ⟨t, ht⟩)
  rw [e]
  refine MeasurableSet.biInter hQ fun t _ => ?_
  have : BorelSpace Sph := ⟨rfl⟩
  exact (N1_1.measurable_run t) hB.isClosed_compl.measurableSet

theorem meas_skel : MeasurableSet {p : BoundaryTree × ℂ | p.2 ∈ H ∧ pt p.2 ∈ p.1.skeleton} := by
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  let b := TopologicalSpace.countableBasis Sph
  have hb := TopologicalSpace.isBasis_countableBasis Sph
  have e : {p : BoundaryTree × ℂ | p.2 ∈ H ∧ pt p.2 ∈ p.1.skeleton} = {p : BoundaryTree × ℂ | p.2 ∈ H} ∩
      ⋂ B ∈ b, ({p : BoundaryTree × ℂ | pt p.2 ∈ B}ᶜ ∪ ({p : BoundaryTree × ℂ | Disjoint (frontier half) B} ∩
        ⋂ i, {p : BoundaryTree × ℂ | Disjoint (p.1 i).trace B})ᶜ) := by
    ext p
    refine and_congr_right fun _ => ?_
    show pt p.2 ∈ closure _ ↔ _
    rw [hb.mem_closure_iff]
    simp only [mem_iInter]
    refine forall₂_congr fun B hB => ?_
    rw [mem_union, mem_compl_iff, mem_compl_iff, ← imp_iff_not_or]
    refine imp_congr_right fun _ => ?_
    rw [← not_disjoint_iff_nonempty_inter, not_iff_not, disjoint_comm, disjoint_union_left, disjoint_iUnion_left]
    simp only [mem_inter_iff, mem_iInter]; rfl
  rw [e]
  refine (measurable_snd H_open.measurableSet).inter (MeasurableSet.biInter (TopologicalSpace.countable_countableBasis Sph) fun B hB => ?_)
  have hBo := TopologicalSpace.isOpen_of_mem_countableBasis hB
  refine MeasurableSet.union ?_ ?_
  · exact (measurable_snd (hBo.preimage OnePoint.continuous_coe).measurableSet).compl
  · refine ((MeasurableSet.const _).inter (MeasurableSet.iInter fun i => ?_)).compl
    have hi : Measurable fun p : BoundaryTree × ℂ => p.1 i := (measurable_pi_apply i).comp measurable_fst
    exact hi (meas_avoid hBo)

/-- **The skeleton has no area.** -/
theorem areaStep : AreaStep := by
  intro P _ T hT h
  have h1 : ∀ᵐ q ∂(volume : Measure ℂ), ∀ᵐ g ∂P, ¬ (q ∈ H ∧ pt q ∈ (T g).skeleton) :=
    ae_of_all _ fun q => by
      by_cases hq : q ∈ H
      · exact (h q hq).mono fun g hg h' => hg h'.2
      · exact ae_of_all _ fun g h' => hq h'.1
  have h2 : ∀ᵐ t ∂P.map T, ∀ᵐ q ∂(volume : Measure ℂ), ¬ (q ∈ H ∧ pt q ∈ BoundaryTree.skeleton t) := by
    have hp : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff hT).2 inferInstance
    refine (Measure.ae_ae_comm (p := fun t q => ¬ (q ∈ H ∧ pt q ∈ BoundaryTree.skeleton t)) meas_skel.compl).2 ?_
    refine h1.mono fun q hq => ?_
    exact (ae_map_iff hT ((measurable_id.prodMk measurable_const) meas_skel.compl)).2 hq
  filter_upwards [ae_of_ae_map hT h2] with g hg
  have := ae_iff.1 hg
  simp only [not_not] at this
  exact this

/-- **Charts keep null sets.** -/
theorem chartArea : ChartArea := by
  intro S U a b f hS hf h0
  obtain ⟨⟨⟨⟨-, -, hB, -, hd⟩, -⟩, -, -⟩, hi⟩ := hf
  set A : Set ℂ := (H ∩ pt ⁻¹' S) ∩ {z | f (pt z) ≠ pole} with hA
  have h1 : pt ⁻¹' (U ∩ f '' S) ⊆ localCoord f '' A := by
    rintro y ⟨hyU, p, hp, hpy⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := hB.surjOn hyU
    have : p = pt z := hi (hS hp) (subset_closure ⟨z, hz, rfl⟩) (hpy.trans hzy.symm)
    subst this
    refine ⟨z, ⟨⟨hz, hp⟩, ?_⟩, ?_⟩
    · show f (pt z) ≠ pole
      rw [hzy]; exact OnePoint.coe_ne_infty _
    · show value (f (pt z)) = y
      rw [hzy]; rfl
  refine measure_mono_null h1 (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ (measure_mono_null inter_subset_left h0))
  exact fun z hz => ((hd z ⟨z, hz.1.1, rfl⟩ hz.2).restrictScalars ℝ).differentiableWithinAt

end IGBlueprint.Lib.N51_1Fin
