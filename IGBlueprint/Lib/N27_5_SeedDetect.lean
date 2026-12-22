import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_5_SeedCover

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem seed_detect {X : Type} [MeasurableSpace X] (P : Measure X) [IsFiniteMeasure P]
    {W : Set ℂ} (hw : IsOpen W) (E : ℕ → Set (X × ℂ)) (he : ∀ i, MeasurableSet (E i)) :
    ∃ C : Set ℂ, C.Countable ∧ C ⊆ W ∧ W ⊆ closure C ∧
      ∀ᵐ x ∂P, ∀ i, (0 < volume {z ∈ W | (x,z) ∈ E i}) ↔ ∃ z ∈ C, (x,z) ∈ E i := by
  have hsec : ∀ i x, MeasurableSet {z : ℂ | z ∈ W ∧ (x,z) ∈ E i} := fun i x =>
    hw.measurableSet.inter (measurable_prodMk_left (he i))
  have hA : ∀ i, MeasurableSet {x : X | 0 < volume {z ∈ W | (x,z) ∈ E i}} := by
    intro i
    have h : MeasurableSet (E i ∩ Prod.snd ⁻¹' W) :=
      (he i).inter (measurable_snd hw.measurableSet)
    have h2 : Measurable fun x : X => volume (Prod.mk x ⁻¹' (E i ∩ Prod.snd ⁻¹' W)) :=
      measurable_measure_prodMk_left h
    have h3 : (fun x : X => volume {z ∈ W | (x,z) ∈ E i}) =
        fun x : X => volume (Prod.mk x ⁻¹' (E i ∩ Prod.snd ⁻¹' W)) := by
      funext x
      congr 1
      ext z
      exact and_comm
    exact measurableSet_lt measurable_const (h3 ▸ h2)
  set Z : Set ℂ := {z | z ∈ W ∧ ∀ᵐ x ∂P, ∀ i, (x,z) ∈ E i →
    0 < volume {z ∈ W | (x,z) ∈ E i}} with hZ
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ W → ∀ᵐ x ∂P, ∀ i, (x,z) ∈ E i →
      0 < volume {z ∈ W | (x,z) ∈ E i} := by
    have h1 : ∀ i, ∀ᵐ x ∂P, ∀ᵐ z ∂(volume : Measure ℂ), z ∈ W → (x,z) ∈ E i →
        0 < volume {z ∈ W | (x,z) ∈ E i} := by
      intro i
      refine Eventually.of_forall fun x => ?_
      by_cases h : 0 < volume {z ∈ W | (x,z) ∈ E i}
      · exact Eventually.of_forall fun _ _ _ => h
      · have h0 : volume {z ∈ W | (x,z) ∈ E i} = 0 := by simpa using h
        refine (measure_eq_zero_iff_ae_notMem.1 h0).mono fun z hz hzW hzE => ?_
        exact absurd ⟨hzW, hzE⟩ hz
    have h2 : ∀ i, ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ x ∂P, z ∈ W → (x,z) ∈ E i →
        0 < volume {z ∈ W | (x,z) ∈ E i} := by
      intro i
      refine (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure ℂ))
        (p := fun x z => z ∈ W → (x,z) ∈ E i → 0 < volume {z ∈ W | (x,z) ∈ E i}) ?_).1 (h1 i)
      have : {q : X × ℂ | q.2 ∈ W → (q.1,q.2) ∈ E i →
          0 < volume {z ∈ W | (q.1,z) ∈ E i}} =
          (Prod.snd ⁻¹' W)ᶜ ∪ (E i)ᶜ ∪ Prod.fst ⁻¹' {x | 0 < volume {z ∈ W | (x,z) ∈ E i}} := by
        ext q
        simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, Prod.mk.eta]
        tauto
      rw [this]
      exact ((measurable_snd hw.measurableSet).compl.union (he i).compl).union
        (measurable_fst (hA i))
    refine (ae_all_iff.2 h2).mono fun z hz hzW => ?_
    filter_upwards [ae_all_iff.2 hz] with x hx i hxi
    exact hx i hzW hxi
  have hZae : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ W → z ∈ Z :=
    hae.mono fun z h hz => ⟨hz, h hz⟩
  have hZW : Z ⊆ W := fun z hz => hz.1
  have hWZ : W ⊆ closure Z := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro r hr
    have hpos : 0 < volume (W ∩ ball x r) :=
      (hw.inter isOpen_ball).measure_pos volume ⟨x, hx, mem_ball_self hr⟩
    by_contra h
    push Not at h
    refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 (hZae.mono fun z hz hzm => ?_))
    have h1 := h z (hz hzm.1)
    have h2 : dist z x < r := hzm.2
    rw [dist_comm] at h2
    exact absurd h2 (not_lt.2 h1)
  obtain ⟨D, hDZ, hDc, hZD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace Z).exists_countable_dense_subset
  have hC := fun i => seed_cover P Z (fun z => {x | (x,z) ∈ E i})
    (fun z => measurable_prodMk_right (he i))
  choose C hCc hCZ hCcov using hC
  refine ⟨(⋃ i, C i) ∪ D, (countable_iUnion hCc).union hDc,
    union_subset (iUnion_subset fun i => (hCZ i).trans hZW) (hDZ.trans hZW),
    hWZ.trans (closure_minimal (hZD.trans (closure_mono subset_union_right)) isClosed_closure), ?_⟩
  have hfw : ∀ i, ∀ᵐ x ∂P, ∀ᵐ z ∂(volume : Measure ℂ), z ∈ W → (x,z) ∈ E i →
      ∃ w ∈ C i, (x,w) ∈ E i := by
    intro i
    refine (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure ℂ))
      (p := fun x z => z ∈ W → (x,z) ∈ E i → ∃ w ∈ C i, (x,w) ∈ E i) ?_).2 ?_
    · have : {q : X × ℂ | q.2 ∈ W → (q.1,q.2) ∈ E i → ∃ w ∈ C i, (q.1,w) ∈ E i} =
          (Prod.snd ⁻¹' W)ᶜ ∪ (E i)ᶜ ∪ Prod.fst ⁻¹' (⋃ w ∈ C i, {x | (x,w) ∈ E i}) := by
        ext q
        simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, mem_iUnion,
          exists_prop, Prod.mk.eta]
        tauto
      rw [this]
      exact ((measurable_snd hw.measurableSet).compl.union (he i).compl).union
        (measurable_fst (MeasurableSet.biUnion (hCc i) fun w _ => measurable_prodMk_right (he i)))
    · refine hZae.mono fun z hz => ?_
      by_cases hzW : z ∈ W
      · filter_upwards [hCcov i z (hz hzW)] with x hx _ hxi
        exact hx hxi
      · exact Eventually.of_forall fun _ h => absurd h hzW
  have hrev : ∀ᵐ x ∂P, ∀ w ∈ ⋃ i, C i, ∀ i, (x,w) ∈ E i →
      0 < volume {z ∈ W | (x,z) ∈ E i} := by
    rw [ae_ball_iff (countable_iUnion hCc)]
    intro w hw'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hw'
    exact (hCZ j hj).2
  have hrevD : ∀ᵐ x ∂P, ∀ w ∈ D, ∀ i, (x,w) ∈ E i →
      0 < volume {z ∈ W | (x,z) ∈ E i} := by
    rw [ae_ball_iff hDc]
    exact fun w hw' => (hDZ hw').2
  filter_upwards [ae_all_iff.2 hfw, hrev, hrevD] with x h1 h2 h3 i
  constructor
  · intro hpos
    by_contra hno
    refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ((h1 i).mono fun z hz hzm => ?_))
    obtain ⟨w, hw', hxw⟩ := hz hzm.1 hzm.2
    exact hno ⟨w, Or.inl (mem_iUnion.2 ⟨i, hw'⟩), hxw⟩
  · rintro ⟨z, hz | hz, hzi⟩
    · exact h2 z hz i hzi
    · exact h3 z hz i hzi
