import Mathlib

/-! Lemma 76.5, far field: two samples with the same code. If the law of the code of one sample
is dominated by a measure absolutely continuous with respect to the law of the code of a reference
sample, then outside a small set of codes there is a good reference sample with that code. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.N765

theorem far_couple {Y Z : Type*} [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] (ν : Measure Z) [SFinite ν] {Θ : Z → Y}
    (hΘ : Measurable Θ) {V : Z → ℝ≥0∞} (hV : Measurable V) {G : Set Z} (hG : ∀ᵐ z ∂ν, z ∈ G)
    (hfin : ∀ᵐ z ∂ν, V z ≠ ⊤) (L : Measure Y) [IsFiniteMeasure L] (hL : L ≪ ν.map Θ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (M : ℕ) (H : Set Y), MeasurableSet H ∧ L H < ε ∧ ∀ y ∉ H, ∃ z ∈ G, Θ z = y ∧ V z ≤ M := by
  set ν' := ν.toFinite with hν'
  have h1 : ν' ≪ ν := toFinite_absolutelyContinuous ν
  have h2 : ν ≪ ν' := absolutelyContinuous_toFinite ν
  set f : Z → Y × Z := fun z => (Θ z, z) with hf
  have hfm : Measurable f := hΘ.prodMk measurable_id
  set ρ := ν'.map f with hρ
  have hfst : ρ.fst = ν'.map Θ := by
    rw [Measure.fst, hρ, Measure.map_map measurable_fst hfm]
    rfl
  set G' : Set Z := (toMeasurable ν' Gᶜ)ᶜ with hG'
  have hG'm : MeasurableSet G' := (measurableSet_toMeasurable _ _).compl
  have hG'sub : G' ⊆ G := compl_subset_comm.1 (subset_toMeasurable _ _)
  have hG'ae : ∀ᵐ z ∂ν', z ∈ G' := by
    have h0 : ν' Gᶜ = 0 := h1.ae_le hG
    exact measure_eq_zero_iff_ae_notMem.1 ((measure_toMeasurable _).trans h0)
  set S : Set (Y × Z) := {p | Θ p.2 = p.1 ∧ p.2 ∈ G' ∧ V p.2 ≠ ⊤} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_eq_fun (hΘ.comp measurable_snd) measurable_fst).inter
      ((measurable_snd hG'm).inter
        ((hV.comp measurable_snd) (measurableSet_singleton ⊤).compl))
  have hSae : ∀ᵐ p ∂ρ, p ∈ S := by
    refine (ae_map_iff hfm.aemeasurable (p := fun p => p ∈ S) hSm).2 ?_
    filter_upwards [hG'ae, h1.ae_le hfin] with z hz hz'
    exact ⟨rfl, hz, hz'⟩
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  have hae : ∀ᵐ y ∂ρ.fst, ∀ᵐ z ∂ρ.condKernel y, (y, z) ∈ S := by
    rw [← hdis] at hSae
    exact Measure.ae_ae_of_ae_compProd hSae
  set B : ℕ → Set Y := fun M => {y | ρ.condKernel y (V ⁻¹' Iic (M : ℝ≥0∞)) ≠ 0} with hB
  have hBm : ∀ M, MeasurableSet (B M) := fun M =>
    (ρ.condKernel.measurable_coe (hV measurableSet_Iic))
      (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hBmono : Monotone B := by
    intro m n hmn y hy
    refine fun h0 => hy (measure_mono_null (preimage_mono (Iic_subset_Iic.2 ?_)) h0)
    exact_mod_cast hmn
  set bad : Set Y := {y | ¬ ∀ᵐ z ∂ρ.condKernel y, (y, z) ∈ S} with hbad
  set N := toMeasurable ρ.fst bad with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ρ.fst N = 0 := (measure_toMeasurable _).trans (ae_iff.1 hae)
  have hcover : ∀ y ∉ N, y ∈ ⋃ M, B M := by
    intro y hy
    have hy' : ∀ᵐ z ∂ρ.condKernel y, (y, z) ∈ S := by
      by_contra h
      exact hy (subset_toMeasurable _ _ h)
    by_contra h
    simp only [mem_iUnion, not_exists] at h
    have h0 : ρ.condKernel y (⋃ M : ℕ, V ⁻¹' Iic (M : ℝ≥0∞)) = 0 :=
      measure_iUnion_null fun M => not_not.1 (h M)
    have h3 : ∀ᵐ z ∂ρ.condKernel y, z ∈ ⋃ M : ℕ, V ⁻¹' Iic (M : ℝ≥0∞) := by
      filter_upwards [hy'] with z hz
      obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hz.2.2
      exact mem_iUnion.2 ⟨M, hM.le⟩
    have h4 : ∀ᵐ z ∂ρ.condKernel y, False := by
      filter_upwards [h3, measure_eq_zero_iff_ae_notMem.1 h0] with z hz hz'
      exact hz' hz
    rw [eventually_false_iff_eq_bot, ae_eq_bot] at h4
    exact (IsProbabilityMeasure.ne_zero (ρ.condKernel y)) h4
  have hLρ : L ≪ ρ.fst := by
    rw [hfst]
    exact hL.trans (h2.map hΘ)
  set H : ℕ → Set Y := fun M => (B M)ᶜ ∪ N with hH
  have hHm : ∀ M, MeasurableSet (H M) := fun M => (hBm M).compl.union hNm
  have hHanti : Antitone H := fun m n hmn =>
    union_subset_union_left _ (compl_subset_compl.2 (hBmono hmn))
  have hHint : L (⋂ M, H M) = 0 := by
    refine hLρ (measure_mono_null (fun y hy => ?_) hN0)
    by_contra h
    obtain ⟨M, hM⟩ := mem_iUnion.1 (hcover y h)
    exact (mem_iInter.1 hy M).elim (fun h' => h' hM) h
  have htend : Tendsto (fun M => L (H M)) atTop (𝓝 0) := by
    rw [← hHint]
    exact tendsto_measure_iInter_atTop (fun M => (hHm M).nullMeasurableSet) hHanti
      ⟨0, measure_ne_top _ _⟩
  obtain ⟨M, hM⟩ := (htend.eventually_lt_const hε).exists
  refine ⟨M, H M, hHm M, hM, fun y hy => ?_⟩
  rw [hH] at hy
  simp only [mem_union, mem_compl_iff, not_or, not_not] at hy
  obtain ⟨hyB, hyN⟩ := hy
  have hy' : ∀ᵐ z ∂ρ.condKernel y, (y, z) ∈ S := by
    by_contra h
    exact hyN (subset_toMeasurable _ _ h)
  obtain ⟨z, hz, hzS⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hyB (ae_restrict_of_ae hy')
  exact ⟨z, hG'sub hzS.2.1, hzS.1, hz⟩

end IGBlueprint.N765
