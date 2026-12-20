import Mathlib.MeasureTheory.Measure.Restrict

/-! Absolute continuity from couplings that agree on confinement events.
If a law is dominated on each event of a countable almost sure cover, it
is dominated. A coupling whose first marginal is the law and whose second
marginal is dominated, and which agrees on an event, dominates the law
restricted to that event. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory

namespace IGBlueprint.Lib.N6_4

/-- Domination on each event of a countable almost sure cover. -/
theorem ac_of_restrict_cover {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)) (hcov : ∀ᵐ x ∂μ, ∃ n, x ∈ A n)
    (h : ∀ n, μ.restrict (A n) ≪ ν) : μ ≪ ν := by
  intro s hs
  have h1 : μ (s ∩ ⋃ n, A n) = 0 := by
    rw [inter_iUnion]
    refine measure_iUnion_null fun n => ?_
    have h2 : μ.restrict (A n) s = 0 := h n hs
    have h3 : μ.restrict (A n) s = μ (s ∩ A n) := Measure.restrict_apply' (hA n)
    rw [← h3]
    exact h2
  have h4 : μ (⋃ n, A n)ᶜ = 0 := by
    have hc : ∀ᵐ x ∂μ, x ∈ ⋃ n, A n := by
      filter_upwards [hcov] with x hx
      obtain ⟨n, hn⟩ := hx
      exact mem_iUnion.2 ⟨n, hn⟩
    exact ae_iff.mp hc
  refine measure_mono_null (fun x hx => ?_) (measure_union_null h1 h4)
  by_cases hm : x ∈ ⋃ n, A n
  · exact Or.inl ⟨hx, hm⟩
  · exact Or.inr hm

/-- A coupling with exact first marginal and dominated second marginal,
whose mapped coordinates agree almost surely on an event of the first
coordinate, dominates the mapped law restricted to that event. -/
theorem map_restrict_ac_of_coupling {α β X : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace X] {μ : Measure α} {ν : Measure β} {P : Measure (α × β)}
    (hP₁ : P.map Prod.fst = μ) (hP₂ : P.map Prod.snd ≪ ν)
    {f : α → X} {g : β → X} (hf : Measurable f) (hg : Measurable g)
    {A : Set α} (hA : MeasurableSet A) (hagree : ∀ᵐ p ∂P, p.1 ∈ A → f p.1 = g p.2) :
    (μ.restrict A).map f ≪ ν.map g := by
  intro s hs
  let t := toMeasurable (ν.map g) s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hts : (ν.map g) t = 0 := by rw [measure_toMeasurable]; exact hs
  have hst : s ⊆ t := subset_toMeasurable _ _
  refine measure_mono_null hst ?_
  rw [Measure.map_apply hf ht, Measure.restrict_apply (hf ht)]
  have hgt : MeasurableSet (g ⁻¹' t) := hg ht
  have hν : ν (g ⁻¹' t) = 0 := by rwa [Measure.map_apply hg ht] at hts
  have hsnd : P (Prod.snd ⁻¹' (g ⁻¹' t)) = 0 := by
    have := hP₂ hν
    rwa [Measure.map_apply measurable_snd hgt] at this
  have hset : MeasurableSet (f ⁻¹' t ∩ A) := (hf ht).inter hA
  rw [← hP₁, Measure.map_apply measurable_fst hset]
  have hbad : P {p : α × β | ¬ (p.1 ∈ A → f p.1 = g p.2)} = 0 := ae_iff.mp hagree
  refine measure_mono_null (fun p hp => ?_) (measure_union_null hsnd hbad)
  obtain ⟨hpt, hpA⟩ := hp
  by_cases hq : p.1 ∈ A → f p.1 = g p.2
  · left
    change g p.2 ∈ t
    rw [← hq hpA]
    exact hpt
  · exact Or.inr hq

/-- The two previous lemmas together: a countable cover by agreement events. -/
theorem map_ac_of_couplings {α β X : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace X] {μ : Measure α} {ν : Measure β} (P : ℕ → Measure (α × β))
    (hP₁ : ∀ n, (P n).map Prod.fst = μ) (hP₂ : ∀ n, (P n).map Prod.snd ≪ ν)
    {f : α → X} {g : β → X} (hf : Measurable f) (hg : Measurable g)
    (A : ℕ → Set α) (hA : ∀ n, MeasurableSet (A n)) (hcov : ∀ᵐ x ∂μ, ∃ n, x ∈ A n)
    (hagree : ∀ n, ∀ᵐ p ∂P n, p.1 ∈ A n → f p.1 = g p.2) :
    μ.map f ≪ ν.map g := by
  intro s hs
  let t := toMeasurable (ν.map g) s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hts : (ν.map g) t = 0 := by rw [measure_toMeasurable]; exact hs
  refine measure_mono_null (subset_toMeasurable (ν.map g) s) ?_
  rw [Measure.map_apply hf ht]
  have hpiece (n : ℕ) : μ (f ⁻¹' t ∩ A n) = 0 := by
    have h := map_restrict_ac_of_coupling (hP₁ n) (hP₂ n) hf hg (hA n) (hagree n) hts
    rwa [Measure.map_apply hf ht, Measure.restrict_apply (hf ht)] at h
  have h1 : μ (⋃ n, f ⁻¹' t ∩ A n) = 0 := measure_iUnion_null hpiece
  have h4 : μ (⋃ n, A n)ᶜ = 0 := by
    have hc : ∀ᵐ x ∂μ, x ∈ ⋃ n, A n := by
      filter_upwards [hcov] with x hx
      obtain ⟨n, hn⟩ := hx
      exact mem_iUnion.2 ⟨n, hn⟩
    exact ae_iff.mp hc
  refine measure_mono_null (fun x hx => ?_) (measure_union_null h1 h4)
  by_cases hm : x ∈ ⋃ n, A n
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hm
    exact Or.inl (mem_iUnion.2 ⟨n, hx, hn⟩)
  · exact Or.inr hm

end IGBlueprint.Lib.N6_4
