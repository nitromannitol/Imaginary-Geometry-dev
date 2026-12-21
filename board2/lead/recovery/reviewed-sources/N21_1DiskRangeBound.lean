import IGBlueprint.Lib.N21_1DiskMedianUnion
import IGBlueprint.DiskMean
import LQGMetric.Field.RandomDistVersion

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- The test seminorm on an exhaustion compact, used only when the test
is supported there. -/
def diskCoordNorm (n k : ℕ) (c : CoordJ) : ℝ :=
  if h : tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n then
    ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k (mkT dWin _ h) else 0

theorem diskCoordNorm_nonneg (n k : ℕ) (c : CoordJ) : 0 ≤ diskCoordNorm n k c := by
  unfold diskCoordNorm
  split_ifs <;> positivity

theorem diskCoordNorm_mono (n : ℕ) (c : CoordJ) : Monotone fun k => diskCoordNorm n k c := by
  intro k l hkl
  unfold diskCoordNorm
  split_ifs with h
  · exact supSeminorm_mono _ hkl _
  · exact le_rfl

/-- Terminal distributions obey one integer multiple of an integer
order seminorm on each compact exhaustion member. -/
theorem exists_diskCoordNorm_bound (H : DiskField) (n : ℕ) :
    ∃ k : ℕ,∀ c : CoordJ,tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n →
      |H (comb dWin c)| ≤ (k:ℝ)*diskCoordNorm n k c := by
  have h := range_pairJ_subset dWin (show pairJ dWin H∈range (pairJ dWin) from mem_range_self H)
  obtain ⟨C,hC⟩ := mem_iUnion.1 (mem_iInter.1 h.2 n)
  obtain ⟨N,hN⟩ := mem_iUnion.1 hC
  refine ⟨max C N,fun c hc => ?_⟩
  have h0 := hN c hc
  change |H (comb dWin c)| ≤ _ at h0
  have h1 : |H (comb dWin c)| ≤ (C:ℝ)*diskCoordNorm n N c := by simpa [diskCoordNorm,hc] using h0
  exact h1.trans (mul_le_mul (by exact_mod_cast le_max_left C N) (diskCoordNorm_mono n c (le_max_right C N))
    (diskCoordNorm_nonneg n N c) (by positivity))

/-- The same compact seminorm bound can be chosen uniformly over every
countably indexed observed conditional mean, using the terminal field
and the median comparison on observable events. -/
theorem ae_uniform_diskCoordNorm_bound {Ω I : Type} [mΩ : MeasurableSpace Ω]
    [LinearOrder I] [Countable I] {P : Measure Ω} [IsFiniteMeasure P]
    (G : I → MeasurableSpace Ω) (hG : Monotone G) (hb : ∀ i,G i ≤ mΩ)
    (H : Ω → DiskField) (hH : Measurable H) (c : I → CoordJ)
    (M : I → Ω → ℝ) (hM : ∀ i,Measurable[G i] (M i))
    (L : I → Set Ω) (hL : ∀ i,MeasurableSet[G i] (L i))
    (hmed : ∀ i A,MeasurableSet[G i] A → A ⊆ L i →
      P A ≤ 2*P (A ∩ {ω | |M i ω| ≤ |H ω (comb dWin (c i))|})) :
    ∀ n : ℕ,∀ᵐ ω ∂P,∃ k : ℕ,∀ i,ω∈L i → tsupport (comb dWin (c i) : ℂ → ℝ) ⊆ exhaustK dWin n →
      |M i ω| ≤ (k:ℝ)*diskCoordNorm n k (c i) := by
  intro n
  let E (k : ℕ) : Set Ω := {ω | ∃ j : CoordJ,tsupport (comb dWin j : ℂ → ℝ) ⊆ exhaustK dWin n ∧
      (k:ℝ)*diskCoordNorm n k j < |H ω (comb dWin j)|}
  have hEm (k : ℕ) : MeasurableSet (E k) := by
    have he : E k=⋃ j : CoordJ,{ω | tsupport (comb dWin j : ℂ → ℝ) ⊆ exhaustK dWin n ∧ (k:ℝ)*diskCoordNorm n k j < |H ω (comb dWin j)|} := by
      ext ω
      simp [E]
    rw [he]
    exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter
      (measurableSet_lt measurable_const ((measurable_distOn_apply _).comp hH).abs)
  have hanti : Antitone E := by
    intro k l hkl ω hw
    obtain ⟨j,hj,h⟩ := hw
    refine ⟨j,hj,lt_of_le_of_lt ?_ h⟩
    exact mul_le_mul (by exact_mod_cast hkl) (diskCoordNorm_mono n j hkl) (diskCoordNorm_nonneg n k j) (by positivity)
  have hEmpty : (⋂ k,E k)=∅ := by
    ext ω
    simp only [mem_iInter,mem_empty_iff_false,iff_false]
    intro h
    obtain ⟨k,hk⟩ := exists_diskCoordNorm_bound (H ω) n
    obtain ⟨j,hj,hh⟩ := h k
    exact (not_lt_of_ge (hk j hj)) hh
  have hInf : (⨅ k,P (E k))=0 := by
    rw [← hanti.measure_iInter (fun k => (hEm k).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩,hEmpty,measure_empty]
  let V (k : ℕ) (i : I) : Set Ω := L i ∩ {ω | tsupport (comb dWin (c i) : ℂ → ℝ) ⊆ exhaustK dWin n ∧
      (k:ℝ)*diskCoordNorm n k (c i) < |M i ω|}
  have hVm (k : ℕ) (i : I) : MeasurableSet[G i] (V k i) := by
    letI : MeasurableSpace Ω := G i
    exact (hL i).inter ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (hM i).abs))
  have hmed' (k : ℕ) (i : I) (A : Set Ω) (hAm : MeasurableSet[G i] A) (hAV : A ⊆ V k i) :
      P A ≤ 2*P (A∩E k) := by
    refine (hmed i A hAm (hAV.trans inter_subset_left)).trans ?_
    apply mul_le_mul_right
    apply measure_mono
    rintro ω ⟨hω,habs⟩
    exact ⟨hω,c i,(hAV hω).2.1,((hAV hω).2.2).trans_le habs⟩
  have hBound (k : ℕ) : P (⋃ i,V k i) ≤ 2*P (E k) := measure_iUnion_of_median G hG hb (V k) (hVm k) _ (hEm k) (hmed' k)
  have hzero : P (⋂ k,⋃ i,V k i)=0 := by
    apply le_antisymm _ bot_le
    calc P (⋂ k,⋃ i,V k i) ≤ ⨅ k,2*P (E k) := le_iInf fun k => (measure_mono (iInter_subset _ k)).trans (hBound k)
      _ = 0 := by rw [← ENNReal.mul_iInf (by simp),hInf,mul_zero]
  have hAe : ∀ᵐ ω ∂P,ω ∉ ⋂ k,⋃ i,V k i := by
    rw [ae_iff]
    change P {ω | ¬ω ∉ ⋂ k,⋃ i,V k i}=0
    simpa only [not_not,Set.setOf_mem_eq] using hzero
  filter_upwards [hAe] with ω hω
  have hh : ∃ k : ℕ,ω∉⋃ i,V k i := by simpa only [mem_compl_iff,mem_iInter,not_forall] using hω
  obtain ⟨k,hk⟩ := hh
  refine ⟨k,fun i hl hc => le_of_not_gt fun h => hk (mem_iUnion.2 ⟨i,hl,hc,h⟩)⟩

end IGBlueprint.Lib.N21_1Pair
