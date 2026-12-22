import IGBlueprint.Lib.N5_2FinH
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Node 27.3: moving almost sure properties along maps and disintegrations

A property which holds almost surely after a measurable map holds almost surely for the image
measure, without measurability of the property (`ae_map_of_ae`). `ae_of_fiber_null`: if in almost
every fibre the null sets of a countable family of reference measures are null for the observed
quantity, then the properties that are almost sure under the references hold for that quantity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N27_3Fin

/-- No measurability of `p` is assumed. -/
theorem ae_map_of_ae {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → Y}
    (hf : Measurable f) {p : Y → Prop} (h : ∀ᵐ ω ∂μ, p (f ω)) : ∀ᵐ y ∂μ.map f, p y := by
  set N : Set Ω := toMeasurable μ {ω | ¬ p (f ω)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  have hNp : ∀ ω, ω ∉ N → p (f ω) := fun ω hω => by
    by_contra hp
    exact hω (subset_toMeasurable _ _ hp)
  have hlaw : μ.map f ⊗ₘ condDistrib id f μ = μ.map fun ω => (f ω, id ω) :=
    compProd_map_condDistrib hf.aemeasurable aemeasurable_id
  have hS : MeasurableSet {z : Y × Ω | f z.2 = z.1 ∧ z.2 ∉ N} :=
    (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst).inter
      (measurable_snd hNm.compl)
  have h1 : ∀ᵐ z ∂μ.map fun ω => (f ω, id ω), z ∈ {z : Y × Ω | f z.2 = z.1 ∧ z.2 ∉ N} := by
    refine (ae_map_iff (hf.prodMk measurable_id).aemeasurable hS).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω using ⟨rfl, hω⟩
  rw [← hlaw] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with y hy
  obtain ⟨ω, h2, h3⟩ := hy.exists
  have h4 := hNp ω h3
  rwa [h2] at h4

theorem ae_of_fiber_null {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace Z] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hG : Given P F G K) {C : X × Y → Z}
    (hC : Measurable C) {E : Set (X × Y)} (hE : MeasurableSet E) {n : X → ℕ} (hn : Measurable n)
    {ν : ℕ → Measure Z} {p : ℕ → Z → Prop} (hp : ∀ i, ∀ᵐ z ∂ν i, p i z) {A : X → Prop}
    (h : ∀ᵐ x ∂P.map F, A x → ∀ B, MeasurableSet B → ν (n x) B = 0 →
      ∀ᵐ y ∂K x, (x, y) ∈ E → C (x, y) ∉ B) :
    ∀ᵐ ω ∂P, A (F ω) → (F ω, G ω) ∈ E → p (n (F ω)) (C (F ω, G ω)) := by
  set N : ℕ → Set Z := fun i => toMeasurable (ν i) {z | ¬ p i z} with hN
  have hNm : ∀ i, MeasurableSet (N i) := fun i => measurableSet_toMeasurable _ _
  have hN0 : ∀ i, ν i (N i) = 0 := fun i => by
    rw [hN]; simp only [measure_toMeasurable]; exact ae_iff.1 (hp i)
  have hS : MeasurableSet {z : X × Y | z ∈ E → C z ∉ N (n z.1)} := by
    have e : {z : X × Y | z ∈ E → C z ∉ N (n z.1)} =
        Eᶜ ∪ ⋃ i, (Prod.fst ⁻¹' (n ⁻¹' {i})) ∩ C ⁻¹' (N i)ᶜ := by
      ext z
      simp only [mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_preimage,
        mem_singleton_iff, mem_ofPred_eq]
      constructor
      · intro h1
        by_cases h2 : z ∈ E
        · exact Or.inr ⟨n z.1, rfl, h1 h2⟩
        · exact Or.inl h2
      · rintro (h1 | ⟨i, rfl, h1⟩) h2
        · exact absurd h2 h1
        · exact h1
    rw [e]
    exact hE.compl.union (MeasurableSet.iUnion fun i =>
      (measurable_fst (hn (measurableSet_singleton i))).inter (hC (hNm i).compl))
  have h1 := N5_2Fin.ae_of_given_on hG hS (A := A) (by
    filter_upwards [h] with x hx hA using hx hA _ (hNm _) (hN0 _))
  filter_upwards [h1] with ω h2 hA hEω
  by_contra h3
  exact h2 hA hEω (subset_toMeasurable _ _ h3)

end IGBlueprint.Lib.N27_3Fin
