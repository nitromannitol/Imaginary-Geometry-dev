import IGBlueprint.Lib.N30_3FinKern

/-!
# Node 30.3: conditional laws on a countable space

`ae_pos`: the conditional law charges the value which occurs. `ae_mass`: a property which holds at the
value which occurs holds at every charged value. `given_graph`: the joint conditional law of the value and
of a second variable read from the record and the value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N30_3FinCo

open IGBlueprint

variable {Ω X Y Y' : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Y']
  [Countable Y] [MeasurableSingletonClass Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}

omit [Countable Y] in
theorem measurable_mass (hK : Measurable K) (y : Y) : Measurable fun x => K x {y} :=
  (Measure.measurable_coe (measurableSet_singleton y)).comp hK

/-- **The value which occurs is charged.** -/
theorem ae_pos (h : Given P F G K) (hK : Measurable K) : ∀ᵐ ω ∂P, K (F ω) {G ω} ≠ 0 := by
  have h1 : ∀ᵐ ω ∂P, ∀ y : Y, ¬ (F ω ∈ {x | K x {y} = 0} ∧ G ω ∈ ({y} : Set Y)) := by
    refine ae_all_iff.2 fun y => ?_
    have hA : MeasurableSet {x | K x {y} = 0} := measurable_mass hK y (measurableSet_singleton 0)
    rw [ae_iff]
    simp only [not_not]
    rw [h.2.2.2.2 _ _ hA (measurableSet_singleton y)]
    have hn : NullMeasurableSet (F ⁻¹' {x | K x {y} = 0}) P := h.1.nullMeasurableSet_preimage hA
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    exact (ae_restrict_iff'₀ hn).2 (ae_of_all _ fun ω hω => hω)
  filter_upwards [h1] with ω hω h0
  exact hω (G ω) ⟨h0, rfl⟩

/-- **Every charged value has the properties of the value which occurs.** -/
theorem ae_mass (h : Given P F G K) (hK : Measurable K) {p : X → Y → Prop}
    (hp : ∀ y, MeasurableSet {x | p x y}) (hG : ∀ᵐ ω ∂P, p (F ω) (G ω)) :
    ∀ᵐ ω ∂P, ∀ y, K (F ω) {y} ≠ 0 → p (F ω) y := by
  refine ae_all_iff.2 fun y => ?_
  have hA : MeasurableSet {x | p x y}ᶜ := (hp y).compl
  have h0 : ∫⁻ ω in F ⁻¹' {x | p x y}ᶜ, K (F ω) {y} ∂P = 0 := by
    rw [← h.2.2.2.2 _ _ hA (measurableSet_singleton y)]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hG)
    intro hq
    have h2 : G ω = y := hω.2
    rw [h2] at hq
    exact hω.1 hq
  have hm : AEMeasurable (fun ω => K (F ω) {y}) (P.restrict (F ⁻¹' {x | p x y}ᶜ)) :=
    ((measurable_mass hK y).comp_aemeasurable h.1).restrict
  have h1 := (ae_restrict_iff'₀ (h.1.nullMeasurableSet_preimage hA)).1 ((lintegral_eq_zero_iff' hm).1 h0)
  filter_upwards [h1] with ω hω hne
  by_contra hq
  exact hne (hω hq)

/-- The law of the value together with a function of it. -/
def graph (K : X → Measure Y) (N : X → Y → Y') (x : X) : Measure (Y × Y') := (K x).map fun y => (y, N x y)

omit [MeasurableSpace X] in
theorem graph_apply (N : X → Y → Y') (x : X) {B : Set (Y × Y')} (hB : MeasurableSet B) :
    graph K N x B = ∑' y, if (y, N x y) ∈ B then K x {y} else 0 := by
  unfold graph
  rw [Measure.map_apply (measurable_of_countable _) hB,
    ← Measure.tsum_indicator_apply_singleton (K x) _ (measurable_of_countable (fun y => (y, N x y)) hB)]
  refine tsum_congr fun y => ?_
  by_cases hy : (y, N x y) ∈ B
  · rw [ite_eq_left hy, indicator_of_mem (show y ∈ (fun y => (y, N x y)) ⁻¹' B from hy)]
  · rw [ite_eq_right hy, indicator_of_notMem (show y ∉ (fun y => (y, N x y)) ⁻¹' B from hy)]

omit [MeasurableSpace X] in
theorem graph_fst (N : X → Y → Y') (x : X) : (graph K N x).map Prod.fst = K x := by
  unfold graph
  rw [Measure.map_map measurable_fst (measurable_of_countable _)]
  exact Measure.map_id

theorem measurable_graph (hK : Measurable K) {N : X → Y → Y'} (hN : ∀ y, Measurable fun x => N x y) :
    Measurable (graph K N) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [graph_apply N _ hB]
  exact Measurable.tsum fun y =>
    Measurable.ite ((measurable_const.prodMk (hN y)) hB) (measurable_mass hK y) measurable_const

/-- **The joint conditional law** of the value and a variable read from the record and the value. -/
theorem given_graph (h : Given P F G K) (hK : Measurable K) (hP : ∀ x, IsProbabilityMeasure (K x))
    {N : X → Y → Y'} (hN : ∀ y, Measurable fun x => N x y) {M : Ω → Y'}
    (hM : ∀ᵐ ω ∂P, M ω = N (F ω) (G ω)) : Given P F (fun ω => (G ω, M ω)) (graph K N) := by
  have hN' : Measurable fun q : X × Y => N q.1 q.2 := measurable_from_prod_countable_left hN
  have hMm : AEMeasurable M P :=
    (hN'.comp_aemeasurable (h.1.prodMk h.2.1)).congr (hM.mono fun ω hω => hω.symm)
  refine ⟨h.1, h.2.1.prodMk hMm, (measurable_graph hK hN).aemeasurable, ae_of_all _ fun x => ?_,
    fun A B hA hB => ?_⟩
  · have := hP x
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 this
  let C : Y → Set X := fun y => A ∩ {x | (y, N x y) ∈ B}
  have hC : ∀ y, MeasurableSet (C y) := fun y => hA.inter ((measurable_const.prodMk (hN y)) hB)
  have h1 : P {ω | F ω ∈ A ∧ (G ω, M ω) ∈ B} = P (⋃ y, {ω | F ω ∈ C y ∧ G ω ∈ ({y} : Set Y)}) := by
    refine measure_congr ?_
    filter_upwards [hM] with ω hω
    refine propext ?_
    show (F ω ∈ A ∧ (G ω, M ω) ∈ B) ↔ ω ∈ ⋃ y, {ω | F ω ∈ C y ∧ G ω ∈ ({y} : Set Y)}
    rw [hω, mem_iUnion]
    constructor
    · exact fun h2 => ⟨G ω, ⟨h2.1, h2.2⟩, rfl⟩
    · rintro ⟨y, ⟨h2, h3⟩, h4⟩
      have h5 : G ω = y := h4
      rw [h5]; exact ⟨h2, h3⟩
  have h2 : ∀ y, NullMeasurableSet {ω | F ω ∈ C y ∧ G ω ∈ ({y} : Set Y)} P := fun y =>
    (h.1.nullMeasurableSet_preimage (hC y)).inter
      (h.2.1.nullMeasurableSet_preimage (measurableSet_singleton y))
  rw [h1, measure_iUnion₀ (fun y y' hy => Disjoint.aedisjoint
    (disjoint_left.2 fun ω h3 h4 => hy (h3.2.symm.trans h4.2))) h2]
  simp only [graph_apply N _ hB]
  rw [lintegral_tsum fun y => ?_]
  · refine tsum_congr fun y => ?_
    rw [h.2.2.2.2 _ _ (hC y) (measurableSet_singleton y),
      ← lintegral_indicator₀ (h.1.nullMeasurableSet_preimage (hC y)),
      ← lintegral_indicator₀ (h.1.nullMeasurableSet_preimage hA)]
    refine lintegral_congr fun ω => ?_
    by_cases h3 : F ω ∈ A <;> by_cases h4 : (y, N (F ω) y) ∈ B <;>
      simp [indicator, C, h3, h4]
  · exact ((Measurable.ite ((measurable_const.prodMk (hN y)) hB) (measurable_mass hK y)
      measurable_const).comp_aemeasurable h.1).restrict

end IGBlueprint.Lib.N30_3FinCo
