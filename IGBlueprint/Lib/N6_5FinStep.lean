import IGBlueprint.Lib.N6_5FinSame

/-!
# Node 6.5: changing one coordinate of a product

`product_step`: a measurable subset of a product of probability spaces is null as soon as almost
every section in one coordinate is null.
`product_steps`: the same for a finite set of coordinates changed one after the other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_5Fin

variable {ι X : Type*} [MeasurableSpace X] [DecidableEq ι] {μ : ι → Measure X}
  [∀ i, IsProbabilityMeasure (μ i)]

theorem measurable_updatePair (j : ι) :
    Measurable fun q : (ι → X) × X => Function.update q.1 j q.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = j
  · subst h
    simpa using measurable_snd
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply i).comp measurable_fst

/-- Resampling one coordinate preserves the product law. -/
theorem update_law (j : ι) :
    ((Measure.infinitePi μ).prod (μ j)).map (fun q => Function.update q.1 j q.2) =
      Measure.infinitePi μ := by
  refine Measure.eq_infinitePi (μ := μ) fun s t ht => ?_
  rw [Measure.map_apply (measurable_updatePair j)
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun q : (ι → X) × X => Function.update q.1 j q.2) ⁻¹' (s : Set ι).pi t =
      ((s.erase j : Finset ι) : Set ι).pi t ×ˢ {z | j ∈ s → z ∈ t j} := by
    ext q
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun hj => ?_⟩
      · simpa [Function.update_of_ne hi.1] using h i hi.2
      · simpa using h j hj
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : i = j
      · subst h
        simpa using h2 hi
      · simpa [Function.update_of_ne h] using h1 i ⟨h, hi⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i)]
  by_cases hj : j ∈ s
  · have : {z | j ∈ s → z ∈ t j} = t j := by ext z; simp [hj]
    rw [this, Finset.prod_erase_mul s _ hj]
  · have : {z | j ∈ s → z ∈ t j} = univ := by ext z; simp [hj]
    rw [this, measure_univ, mul_one, Finset.erase_eq_of_notMem hj]

/-- **One coordinate.** -/
theorem product_step (j : ι) {S : Set (ι → X)} (hS : MeasurableSet S) {S' : Set (ι → X)}
    (h : Measure.infinitePi μ S' = 0)
    (hj : ∀ Y, (∀ᵐ z ∂μ j, Function.update Y j z ∉ S') →
      ∀ᵐ z ∂μ j, Function.update Y j z ∉ S) :
    Measure.infinitePi μ S = 0 := by
  have hm := measurable_updatePair (X := X) j
  have h1 : ∀ᵐ q ∂(Measure.infinitePi μ).prod (μ j), Function.update q.1 j q.2 ∉ S' := by
    have h0 : ∀ᵐ Y ∂((Measure.infinitePi μ).prod (μ j)).map
        (fun q => Function.update q.1 j q.2), Y ∉ S' := by
      rw [update_law]
      exact measure_eq_zero_iff_ae_notMem.1 h
    exact ae_of_ae_map hm.aemeasurable h0
  have h2 := Measure.ae_ae_of_ae_prod h1
  have h3 : ∀ᵐ q ∂(Measure.infinitePi μ).prod (μ j), Function.update q.1 j q.2 ∉ S := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun q : (ι → X) × X => Function.update q.1 j q.2 ∉ S)
      (hm hS.compl)).2 ?_
    filter_upwards [h2] with Y hY using hj Y hY
  rw [measure_eq_zero_iff_ae_notMem, ← update_law j]
  exact (ae_map_iff hm.aemeasurable hS.compl).2 h3

/-- **Finitely many coordinates**: if the class `S` does not see the coordinates of `T`, each of
which falls in `D i` with positive probability, then `S` is null as soon as its part in all the
`D i` is. -/
theorem product_steps (T : Finset ι) {S : Set (ι → X)} (hS : MeasurableSet S) {D : ι → Set X}
    (hD : ∀ i ∈ T, MeasurableSet (D i)) (hpos : ∀ i ∈ T, 0 < μ i (D i))
    {G : ι → Set X} (hG : ∀ i ∈ T, ∀ᵐ z ∂μ i, z ∈ G i)
    (hsat : ∀ i ∈ T, ∀ Y ∈ S, ∀ z ∈ G i, Function.update Y i z ∈ S)
    (h : Measure.infinitePi μ {Y | Y ∈ S ∧ ∀ i ∈ T, Y i ∈ D i} = 0) :
    Measure.infinitePi μ S = 0 := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | insert j T hjT ih =>
    refine ih (fun i hi => hD i (Finset.mem_insert_of_mem hi))
      (fun i hi => hpos i (Finset.mem_insert_of_mem hi))
      (fun i hi => hG i (Finset.mem_insert_of_mem hi))
      (fun i hi => hsat i (Finset.mem_insert_of_mem hi)) ?_
    have hjm := Finset.mem_insert_self j T
    have hSm : MeasurableSet {Y : ι → X | Y ∈ S ∧ ∀ i ∈ T, Y i ∈ D i} := by
      have e : {Y : ι → X | Y ∈ S ∧ ∀ i ∈ T, Y i ∈ D i} =
          S ∩ ⋂ i ∈ T, (fun Y : ι → X => Y i) ⁻¹' D i := by ext Y; simp
      rw [e]
      exact hS.inter (Finset.measurableSet_biInter _ fun i hi =>
        measurable_pi_apply i (hD i (Finset.mem_insert_of_mem hi)))
    refine product_step j hSm h fun Y hY => ?_
    filter_upwards [hG j hjm] with z hz hzS
    -- all updates of `Y` at `j` in `G j` belong to the class
    have hall : ∀ z' ∈ G j, z' ∈ D j →
        Function.update Y j z' ∈ {Y | Y ∈ S ∧ ∀ i ∈ insert j T, Y i ∈ D i} := by
      intro z' hz' hzD
      refine ⟨?_, fun i hi => ?_⟩
      · have := hsat j hjm _ hzS.1 z' hz'
        rwa [Function.update_idem] at this
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using hzD
        · have hij : i ≠ j := fun he => hjT (he ▸ hi)
          have := hzS.2 i hi
          rw [Function.update_of_ne hij] at this ⊢
          exact this
    have h0 : μ j (D j) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hY, hG j hjm] with z' h1 h2 h3 using h1 (hall z' h2 h3)
    exact (hpos j hjm).ne' h0

end IGBlueprint.Lib.N6_5Fin
