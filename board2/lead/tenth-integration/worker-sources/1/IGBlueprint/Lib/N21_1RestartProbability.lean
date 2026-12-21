import IGBlueprint.Lib.N2_2Act

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Convergence in probability is preserved by subtraction of two
measurable sequences. -/
theorem restart_tendstoInMeasure_sub {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ}
    (hf : ∀ n,AEStronglyMeasurable (f n) P) (hg : ∀ n,AEStronglyMeasurable (g n) P)
    (hF : TendstoInMeasure P f atTop F) (hG : TendstoInMeasure P g atTop G) :
    TendstoInMeasure P (fun n => f n-g n) atTop (F-G) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hf n).sub (hg n))).2
  intro ns hns
  obtain ⟨a,ha,hFa⟩ := (hF.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨b,hb,hGab⟩ := (hG.comp (hns.comp ha).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨a∘b,ha.comp hb,?_⟩
  filter_upwards [hFa,hGab] with ω hf hg
  exact (hf.comp hb.tendsto_atTop).sub hg

/-- A countably valued measurable test selection preserves convergence
in probability when every fixed test has that convergence. -/
theorem restart_tendstoInMeasure_select {Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Ω → ι} (hA : Measurable A) {f : ι → ℕ → Ω → ℝ} {g : ι → Ω → ℝ}
    (h : ∀ i,TendstoInMeasure P (f i) atTop (g i)) :
    TendstoInMeasure P (fun n ω => f (A ω) n ω) atTop (fun ω => g (A ω) ω) := by
  intro ε hε
  let S (I : Finset ι) := {ω | A ω∉I}
  have hSm (I : Finset ι) : MeasurableSet (S I) := (hA (I.finite_toSet.measurableSet)).compl
  have hSmono : Antitone S := fun I J hIJ ω hω ha => hω (hIJ ha)
  have hSempty : (⋂ I : Finset ι,S I)=∅ := by
    ext ω
    simp only [mem_iInter,mem_empty_iff_false,iff_false]
    exact fun hh => hh {A ω} (Finset.mem_singleton_self _)
  have hSL : Tendsto (fun I : Finset ι => P (S I)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (fun I => (hSm I).nullMeasurableSet) hSmono ⟨∅,measure_ne_top _ _⟩
    simpa only [Function.comp_def,hSempty,measure_empty] using h
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨I,hI⟩ := (ENNReal.tendsto_nhds_zero.1 hSL (δ/2) (ENNReal.half_pos hδ.ne')).exists
  let E (n : ℕ) (i : ι) := {ω | ε ≤ edist (f i n ω) (g i ω)}
  have hL : Tendsto (fun n => ∑ i∈I,P (E n i)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum I fun i _ => h i ε hε
    simpa only [Finset.sum_const_zero] using h
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hL (δ/2) (ENNReal.half_pos hδ.ne')] with n hn
  have hsub : {ω | ε ≤ edist (f (A ω) n ω) (g (A ω) ω)}⊆S I∪⋃ i∈I,E n i := by
    intro ω hw
    by_cases hi : A ω∈I
    · exact Or.inr (mem_iUnion.2 ⟨A ω,mem_iUnion.2 ⟨hi,hw⟩⟩)
    · exact Or.inl hi
  calc _  ≤  P (S I∪⋃ i∈I,E n i) := measure_mono hsub
    _  ≤  P (S I)+P (⋃ i∈I,E n i) := measure_union_le _ _
    _  ≤  δ/2+δ/2 := add_le_add hI ((measure_biUnion_finset_le _ _).trans hn)
    _ = δ := ENNReal.add_halves δ

end IGBlueprint.Lib.N21_1Pair
