import IGBlueprint.Lib.N6_5FinStep

/-!
# Node 6.5: weighting one coordinate of an independent family

* `pi_density`: a product law with one weighted coordinate is a weighted product law;
* `arms_eq`, `arms_density`: two laws under which a point is recovered from an independent family
  of coordinates agree if all coordinate laws agree, and differ by a density in one coordinate if
  only that coordinate law is weighted.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_5Fin

variable {ι X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [DecidableEq ι]

theorem pi_density {μ ν : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (j : ι) {g : X → ℝ≥0∞} (hg : Measurable g)
    (hν : ∀ i, i ≠ j → ν i = μ i) (hj : ν j = (μ j).withDensity g) :
    Measure.infinitePi ν = (Measure.infinitePi μ).withDensity fun Y => g (Y j) := by
  symm
  refine Measure.eq_infinitePi (μ := ν) fun s t ht => ?_
  have hbox : MeasurableSet ((s : Set ι).pi t) := MeasurableSet.pi s.countable_toSet fun i _ => ht i
  have hbox' : MeasurableSet (((s.erase j : Finset ι) : Set ι).pi t) :=
    MeasurableSet.pi (s.erase j).countable_toSet fun i _ => ht i
  have hS : MeasurableSet {z : X | j ∈ s → z ∈ t j} := by
    by_cases h : j ∈ s
    · simpa [h] using ht j
    · simp [h]
  have hgj : Measurable fun Y : ι → X => g (Y j) := hg.comp (measurable_pi_apply j)
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox, ← update_law (μ := μ) j,
    lintegral_map (hgj.indicator hbox) (measurable_updatePair j)]
  have e : ∀ q : (ι → X) × X, ((s : Set ι).pi t).indicator (fun Y => g (Y j))
      (Function.update q.1 j q.2) = (((s.erase j : Finset ι) : Set ι).pi t).indicator 1 q.1 *
        {z : X | j ∈ s → z ∈ t j}.indicator g q.2 := by
    intro q
    have h1 : Function.update q.1 j q.2 ∈ (s : Set ι).pi t ↔
        q.1 ∈ ((s.erase j : Finset ι) : Set ι).pi t ∧ q.2 ∈ {z : X | j ∈ s → z ∈ t j} := by
      simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_erase, mem_ofPred_eq]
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
    by_cases a1 : q.1 ∈ ((s.erase j : Finset ι) : Set ι).pi t
    · by_cases a2 : q.2 ∈ {z : X | j ∈ s → z ∈ t j}
      · rw [indicator_of_mem (h1.2 ⟨a1, a2⟩), indicator_of_mem a1, indicator_of_mem a2]
        simp
      · rw [indicator_of_notMem (fun h => a2 (h1.1 h).2), indicator_of_notMem a2, mul_zero]
    · rw [indicator_of_notMem (fun h => a1 (h1.1 h).1), indicator_of_notMem a1, zero_mul]
  simp only [e]
  rw [lintegral_prod_mul (measurable_one.indicator hbox').aemeasurable
    (hg.indicator hS).aemeasurable, lintegral_indicator hS, ← withDensity_apply _ hS, ← hj]
  have e2 : ∫⁻ Y, (((s.erase j : Finset ι) : Set ι).pi t).indicator 1 Y ∂Measure.infinitePi μ =
      ∏ i ∈ s.erase j, ν i (t i) := by
    rw [lintegral_indicator_one hbox', Measure.infinitePi_pi _ fun i _ => ht i]
    exact Finset.prod_congr rfl fun i hi => by rw [hν i (Finset.ne_of_mem_erase hi)]
  rw [e2]
  by_cases h : j ∈ s
  · have : {z : X | j ∈ s → z ∈ t j} = t j := by ext z; simp [h]
    rw [this, Finset.prod_erase_mul s _ h]
  · have : {z : X | j ∈ s → z ∈ t j} = univ := by ext z; simp [h]
    rw [this, measure_univ, mul_one, Finset.erase_eq_of_notMem h]

omit [DecidableEq ι] in
/-- A law under which the point is recovered from an independent family. -/
theorem law_of_arms [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → Ω → X}
    {G : (ι → X) → Ω} (hG : Measurable G) (hB : ∀ i, AEMeasurable (B i) P) (hi : iIndepFun B P)
    (h : ∀ᵐ y ∂P, G (fun i => B i y) = y) :
    P = (Measure.infinitePi fun i => P.map (B i)).map G := by
  rw [← hi.map_fun_eq_infinitePi_map₀' hB,
    AEMeasurable.map_map_of_aemeasurable hG.aemeasurable (aemeasurable_pi_iff.2 hB)]
  conv_lhs => rw [← Measure.map_id (μ := P)]
  refine Measure.map_congr ?_
  filter_upwards [h] with y hy using hy.symm

omit [DecidableEq ι] in
theorem arms_eq [Countable ι] {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ι → Ω → X} {G : (ι → X) → Ω} (hG : Measurable G) (hP : ∀ i, AEMeasurable (B i) P)
    (hQ : ∀ i, AEMeasurable (B i) Q) (iP : iIndepFun B P) (iQ : iIndepFun B Q)
    (gP : ∀ᵐ y ∂P, G (fun i => B i y) = y) (gQ : ∀ᵐ y ∂Q, G (fun i => B i y) = y)
    (h : ∀ i, P.map (B i) = Q.map (B i)) : P = Q := by
  rw [law_of_arms hG hP iP gP, law_of_arms hG hQ iQ gQ]
  congr 2
  funext i
  exact h i

theorem arms_density [Countable ι] {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    {B : ι → Ω → X} {G : (ι → X) → Ω} (hG : Measurable G) (hP : ∀ i, AEMeasurable (B i) P)
    (hQ : ∀ i, AEMeasurable (B i) Q) (iP : iIndepFun B P) (iQ : iIndepFun B Q)
    (gP : ∀ᵐ y ∂P, G (fun i => B i y) = y) (gQ : ∀ᵐ y ∂Q, G (fun i => B i y) = y)
    (j : ι) {g : X → ℝ≥0∞} (hg : Measurable g) (h : ∀ i, i ≠ j → P.map (B i) = Q.map (B i))
    (hj : P.map (B j) = (Q.map (B j)).withDensity g) :
    P = Q.withDensity fun y => g (B j y) := by
  have : ∀ i, IsProbabilityMeasure (P.map (B i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hP i)).2 inferInstance
  have : ∀ i, IsProbabilityMeasure (Q.map (B i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hQ i)).2 inferInstance
  have hB : AEMeasurable (fun y i => B i y) Q := aemeasurable_pi_iff.2 hQ
  have hgj : Measurable fun Y : ι → X => g (Y j) := hg.comp (measurable_pi_apply j)
  ext S hS
  conv_lhs => rw [law_of_arms hG hP iP gP,
    pi_density (μ := fun i => Q.map (B i)) (ν := fun i => P.map (B i)) j hg h hj]
  rw [Measure.map_apply hG hS, withDensity_apply _ (hG hS), withDensity_apply _ hS,
    ← iQ.map_fun_eq_infinitePi_map₀' hQ, ← lintegral_indicator (hG hS),
    lintegral_map' (hgj.indicator (hG hS)).aemeasurable hB, ← lintegral_indicator hS]
  refine lintegral_congr_ae ?_
  filter_upwards [gQ] with y hy
  by_cases hyS : y ∈ S
  · rw [indicator_of_mem (show (fun i => B i y) ∈ G ⁻¹' S by show G _ ∈ S; rwa [hy]),
      indicator_of_mem hyS]
  · rw [indicator_of_notMem (show (fun i => B i y) ∉ G ⁻¹' S by show G _ ∉ S; rwa [hy]),
      indicator_of_notMem hyS]

end IGBlueprint.Lib.N6_5Fin
