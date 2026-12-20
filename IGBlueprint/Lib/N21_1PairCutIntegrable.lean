import IGBlueprint.Lib.N21_1PairReciprocalBounds

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A nonnegative measurable density with uniformly bounded integrals
over intervals exhausting the positive clock is integrable from the
initial endpoint. -/
theorem intervalIntegrable_of_positive_cuts {f : ℝ → ℝ} (hm : Measurable f)
    {T C : ℝ} (hT : 0 ≤ T) (hnon : ∀ u ∈ Ioc 0 T, 0 ≤ f u)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (haT : ∀ n, a n ≤ T)
    (hanti : Antitone a) (halim : Tendsto a atTop (𝓝 0))
    (hI : ∀ n, IntervalIntegrable f volume (a n) T)
    (hbound : ∀ n, (∫ u in a n..T, f u) ≤ C) :
    IntervalIntegrable f volume 0 T := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let g (n : ℕ) := (Ioi (a n)).indicator (fun u => ENNReal.ofReal (f u))
  have hgm (n : ℕ) : Measurable (g n) := (ENNReal.measurable_ofReal.comp hm).indicator measurableSet_Ioi
  have hgmono : Monotone g := by
    intro n m hnm u
    exact indicator_le_indicator_of_subset (Ioi_subset_Ioi (hanti hnm)) (fun _ => zero_le) u
  have hsup : ∀ᵐ u ∂ν, (⨆ n, g n u)=ENNReal.ofReal (f u) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    obtain ⟨n,hn⟩ := (halim.eventually_lt_const hu.1).exists
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases h : u ∈ Ioi (a n) <;> simp [g,h]
    · have he : g n u=ENNReal.ofReal (f u) := indicator_of_mem hn _
      rw [← he]
      exact le_iSup (fun n => g n u) n
  have hgB (n : ℕ) : (∫⁻ u, g n u ∂ν) ≤ ENNReal.ofReal C := by
    have hset : Ioi (a n) ∩ Ioc 0 T=Ioc (a n) T := by
      ext u
      simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(ha n).trans_lt h.1,h.2⟩⟩
    change (∫⁻ u, (Ioi (a n)).indicator (fun v => ENNReal.ofReal (f v)) u ∂ν) ≤ _
    rw [lintegral_indicator measurableSet_Ioi,show ν.restrict (Ioi (a n))=volume.restrict (Ioc (a n) T) by
      change (volume.restrict (Ioc 0 T)).restrict (Ioi (a n))=_
      rw [Measure.restrict_restrict measurableSet_Ioi,hset]]
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (haT n)).1 (hI n)
    have hf0 : 0 ≤ᵐ[volume.restrict (Ioc (a n) T)] f := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
      exact hnon u ⟨(ha n).trans_lt hu.1,hu.2⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi hf0,← intervalIntegral.integral_of_le (haT n)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hfin : (∫⁻ u, ENNReal.ofReal (f u) ∂ν) ≠ ⊤ := by
    rw [← lintegral_congr_ae hsup,lintegral_iSup hgm hgmono]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le hgB)
  have hf0 : 0 ≤ᵐ[ν] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    exact hnon u hu
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
    ((lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hf0).1 hfin)

/-- Almost sure assertions on every member of a countable sequence of
positive cuts give the assertion on the whole finite clock, since the
initial point is a volume-null singleton. -/
theorem ae_at_initial_cut {p : ℝ → Prop} {T : ℝ} {a : ℕ → ℝ}
    (halim : Tendsto a atTop (𝓝 0))
    (hp : ∀ n, ∀ᵐ u ∂volume.restrict (Icc (a n) T), p u) :
    ∀ᵐ u ∂volume.restrict (Icc 0 T), p u := by
  have h (n : ℕ) : ∀ᵐ u : ℝ ∂volume, u ∈ Icc (a n) T → p u :=
    (ae_restrict_iff' measurableSet_Icc).1 (hp n)
  have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [ae_restrict_of_ae (ae_all_iff.2 h),ae_restrict_of_ae h0,ae_restrict_mem measurableSet_Icc] with u hu hne hmem
  have hu0 : 0 < u := lt_of_le_of_ne hmem.1 hne.symm
  obtain ⟨n,hn⟩ := (halim.eventually_lt_const hu0).exists
  exact hu n ⟨hn.le,hmem.2⟩

end IGBlueprint.Lib.N21_1Pair
