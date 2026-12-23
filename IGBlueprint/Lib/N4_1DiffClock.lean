import IGBlueprint.Lib.N4_1DiffStop
import IGBlueprint.Lib.N4_1Parts

/-! # Node 4.1, fact 5: pairs of stops on the two sides

The clock `s` of an image family is measurable in the sample at every fixed time stopped at `σ`, and
increasing and continuous up to `σ`. So `s (U)` is measurable for a measurable `U ≤ σ`
(`exists_measurable_clock`), and a measurable `T' ≤ s (U)` is `s (T)` for a measurable `T ≤ U`
(`exists_clock_inverse`). With `Matched.stops`, a stop of one side and a stop of the other side have
a common minimum, read on each side as a stop of that side (`exists_pair`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Integrand IGBlueprint.Lib.N4_1Parts

/-- The first time at which a clock reaches `v`. -/
theorem clock_sInf {c : ℝ≥0 → ℝ≥0} (hc : Continuous c) (hm : Monotone c) (h0 : c 0 = 0) {u v : ℝ≥0}
    (hv : v ≤ c u) : sInf {t | v ≤ c t} ≤ u ∧ c (sInf {t | v ≤ c t}) = v ∧
      ∀ r, sInf {t | v ≤ c t} ≤ r ↔ v ≤ c r := by
  set S := {t | v ≤ c t} with hS
  have hSc : IsClosed S := isClosed_le continuous_const hc
  have hSne : S.Nonempty := ⟨u, hv⟩
  have hmem : sInf S ∈ S := hSc.csInf_mem hSne (OrderBot.bddBelow S)
  have hiff : ∀ r, sInf S ≤ r ↔ v ≤ c r := fun r =>
    ⟨fun h => (show v ≤ c (sInf S) from hmem).trans (hm h), fun h => csInf_le (OrderBot.bddBelow S) h⟩
  refine ⟨(hiff u).2 hv, le_antisymm ?_ hmem, hiff⟩
  have hIVT : v ∈ c '' Icc 0 u :=
    intermediate_value_Icc zero_le hc.continuousOn ⟨by rw [h0]; exact zero_le, hv⟩
  obtain ⟨t, -, ht⟩ := hIVT
  have h1 : sInf S ≤ t := (hiff t).2 ht.ge
  exact (hm h1).trans ht.le

section Measurable

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {σ : Ω → ℝ≥0} {s : Ω → ℝ≥0 → ℝ≥0}

/-- The clock, modified on a null set. -/
theorem exists_good_clock (hs : ∀ t, Measurable fun ω => s ω (min t (σ ω)))
    (hgood : ∀ᵐ ω ∂P, s ω 0 = 0 ∧ StrictMonoOn (s ω) (Iic (σ ω)) ∧ ContinuousOn (s ω) (Iic (σ ω))) :
    ∃ c : ℝ≥0 → Ω → ℝ≥0, Measurable (uncurry c) ∧ (∀ ω, Continuous (c · ω)) ∧
      (∀ ω, Monotone (c · ω)) ∧ (∀ ω, c 0 ω = 0) ∧ ∀ᵐ ω ∂P, ∀ t ≤ σ ω, c t ω = s ω t := by
  set G : Set Ω := (toMeasurable P {ω | ¬ (s ω 0 = 0 ∧ StrictMonoOn (s ω) (Iic (σ ω)) ∧
    ContinuousOn (s ω) (Iic (σ ω)))})ᶜ with hG
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG0 : P Gᶜ = 0 := by
    rw [hG, compl_compl, measure_toMeasurable]; exact ae_iff.1 hgood
  have hGs : ∀ ω ∈ G, s ω 0 = 0 ∧ StrictMonoOn (s ω) (Iic (σ ω)) ∧ ContinuousOn (s ω) (Iic (σ ω)) :=
    fun ω hω => by
      by_contra hn
      exact hω (subset_toMeasurable _ _ hn)
  have hcont : ∀ ω, Continuous fun t => if ω ∈ G then s ω (min t (σ ω)) else 0 := fun ω => by
    by_cases hω : ω ∈ G
    · simp only [hω, ite_true]
      exact (hGs ω hω).2.2.comp_continuous (continuous_id.min continuous_const) fun t =>
        show min t (σ ω) ≤ σ ω from min_le_right _ _
    · simp only [hω, ite_false]; exact continuous_const
  refine ⟨fun t ω => if ω ∈ G then s ω (min t (σ ω)) else 0,
    measurable_uncurry_of_continuous_of_measurable hcont fun t =>
      Measurable.ite hGm (hs t) measurable_const, hcont, fun ω t t' h => ?_, fun ω => ?_, ?_⟩
  · by_cases hω : ω ∈ G
    · simp only [hω, ite_true]
      exact (hGs ω hω).2.1.monotoneOn (show min t (σ ω) ≤ σ ω from min_le_right _ _)
        (show min t' (σ ω) ≤ σ ω from min_le_right _ _) (min_le_min_right _ h)
    · simp only [hω, ite_false, le_refl]
  · by_cases hω : ω ∈ G
    · simp only [hω, ite_true]
      rw [min_eq_left zero_le]; exact (hGs ω hω).1
    · simp only [hω, ite_false]
  · filter_upwards [ae_iff.2 hG0] with ω hω t ht
    have : ω ∈ G := hω
    simp only [this, ite_true, min_eq_left ht]

theorem exists_measurable_clock (hs : ∀ t, Measurable fun ω => s ω (min t (σ ω)))
    (hgood : ∀ᵐ ω ∂P, s ω 0 = 0 ∧ StrictMonoOn (s ω) (Iic (σ ω)) ∧ ContinuousOn (s ω) (Iic (σ ω)))
    {U : Ω → ℝ≥0} (hU : Measurable U) (hUσ : ∀ᵐ ω ∂P, U ω ≤ σ ω) :
    ∃ U' : Ω → ℝ≥0, Measurable U' ∧ ∀ᵐ ω ∂P, U' ω = s ω (U ω) := by
  obtain ⟨c, hcm, -, -, -, hc⟩ := exists_good_clock hs hgood
  refine ⟨fun ω => c (U ω) ω, hcm.comp (hU.prodMk measurable_id), ?_⟩
  filter_upwards [hc, hUσ] with ω h1 h2 using h1 _ h2

theorem exists_clock_inverse (hs : ∀ t, Measurable fun ω => s ω (min t (σ ω)))
    (hgood : ∀ᵐ ω ∂P, s ω 0 = 0 ∧ StrictMonoOn (s ω) (Iic (σ ω)) ∧ ContinuousOn (s ω) (Iic (σ ω)))
    {U V : Ω → ℝ≥0} (hU : Measurable U) (hUσ : ∀ᵐ ω ∂P, U ω ≤ σ ω) (hV : Measurable V)
    (hVU : ∀ᵐ ω ∂P, V ω ≤ s ω (U ω)) :
    ∃ T : Ω → ℝ≥0, Measurable T ∧ ∀ᵐ ω ∂P, T ω ≤ U ω ∧ V ω = s ω (T ω) := by
  obtain ⟨c, hcm, hcc, hcmono, hc0, hc⟩ := exists_good_clock hs hgood
  have hcU : Measurable fun ω => c (U ω) ω := hcm.comp (hU.prodMk measurable_id)
  have hG : MeasurableSet {ω | V ω ≤ c (U ω) ω} := measurableSet_le hV hcU
  refine ⟨fun ω => if ω ∈ {ω | V ω ≤ c (U ω) ω} then sInf {t | V ω ≤ c t ω} else 0,
    measurable_of_Iic fun r => ?_, ?_⟩
  · have e : (fun ω => if ω ∈ {ω | V ω ≤ c (U ω) ω} then sInf {t | V ω ≤ c t ω} else 0) ⁻¹' Iic r =
        {ω | V ω ≤ c (U ω) ω}ᶜ ∪ {ω | V ω ≤ c r ω} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff]
      by_cases h : ω ∈ {ω | V ω ≤ c (U ω) ω}
      · simp only [h, ite_true, not_true, false_or]
        exact (clock_sInf (hcc ω) (hcmono ω) (hc0 ω) h).2.2 r
      · simp only [h, ite_false, not_false_eq_true, true_or, zero_le]
    rw [e]
    exact hG.compl.union (measurableSet_le hV (hcm.comp (measurable_const.prodMk measurable_id)))
  · filter_upwards [hc, hUσ, hVU] with ω h1 h2 h3
    have h4 : ω ∈ {ω | V ω ≤ c (U ω) ω} := by
      show V ω ≤ c (U ω) ω
      rw [h1 _ h2]; exact h3
    obtain ⟨k1, k2, -⟩ := clock_sInf (hcc ω) (hcmono ω) (hc0 ω) h4
    show (if ω ∈ {ω | V ω ≤ c (U ω) ω} then sInf {t | V ω ≤ c t ω} else 0) ≤ U ω ∧
      V ω = s ω (if ω ∈ {ω | V ω ≤ c (U ω) ω} then sInf {t | V ω ≤ c t ω} else 0)
    rw [ite_eq_left h4]
    exact ⟨k1, by rw [← h1 _ (k1.trans h2)]; exact k2.symm⟩

end Measurable

section Pair

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ}
  {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {σ : Ω → ℝ≥0} {Y : Ω → Stage}
  {s : Ω → ℝ≥0 → ℝ≥0} {f : Ω → ℝ≥0 → ℂ → ℂ} {Q : Measure Ω} {G : Filtration ℝ≥0 mΩ}
  {Z : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

theorem ae_clock (h : ImageFamily N A B l r K P F X σ Y s f) :
    ∀ᵐ ω ∂P, s ω 0 = 0 ∧ StrictMonoOn (s ω) (Iic (σ ω)) ∧ ContinuousOn (s ω) (Iic (σ ω)) := by
  filter_upwards [h.chart] with ω hω using ⟨hω.zero, hω.mono, hω.cont⟩

/-- **The common minimum of stops of the two sides.** -/
theorem exists_pair (h : ImageFamily N A B l r K P F X σ Y s f)
    (hm : Matched q N A B l r K P F X σ s f Q G Z β) {TA TB : Ω → ℝ≥0} (hTA : Stops P F TA)
    (hTB : Stops Q G TB) :
    ∃ T T' : Ω → ℝ≥0, Stops P F T ∧ Stops Q G T' ∧
      ∀ᵐ ω ∂P, T ω ≤ σ ω ∧ T' ω = s ω (T ω) ∧ T ω ≤ TA ω ∧ T' ω ≤ TB ω ∧
        ∀ t ≤ σ ω, t ≤ TA ω → s ω t ≤ TB ω → t ≤ T ω := by
  have hs : ∀ t, Measurable fun ω => s ω (min t (σ ω)) := fun t =>
    (h.clock_meas t).mono ((InteractingSLE.usualAugmentation F P).le _) le_rfl
  have hg := ae_clock h
  have hmin : ∀ {μ : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ} {T T' : Ω → ℝ≥0}, Stops μ 𝓖 T → Stops μ 𝓖 T' →
      Stops μ 𝓖 fun ω => min (T ω) (T' ω) := fun {μ 𝓖 T T'} h1 h2 => by
    have e : (fun ω => ((min (T ω) (T' ω) : ℝ≥0) : ℝ≥0∞)) =
        fun ω => min ((T ω : ℝ≥0) : ℝ≥0∞) ((T' ω : ℝ≥0) : ℝ≥0∞) := funext fun ω => ENNReal.coe_min _ _
    unfold Stops
    rw [e]
    exact h1.min h2
  have hU := hmin hTA h.stop
  set U : Ω → ℝ≥0 := fun ω => min (TA ω) (σ ω) with hUdef
  have hUσ : ∀ᵐ ω ∂P, U ω ≤ σ ω := Eventually.of_forall fun ω => min_le_right _ _
  obtain ⟨U', hU'm, hU'⟩ := exists_measurable_clock hs hg (measurable_stop hU) hUσ
  have hU's : Stops Q G U' := (hm.stops U U' (measurable_stop hU) hU'm (by
    filter_upwards [hUσ, hU'] with ω h1 h2 using ⟨h1, h2⟩)).1 hU
  have hT' := hmin hU's hTB
  obtain ⟨T, hTm, hT⟩ := exists_clock_inverse hs hg (measurable_stop hU) hUσ (measurable_stop hT')
    (by filter_upwards [hU'] with ω h1; rw [← h1]; exact min_le_left _ _)
  refine ⟨T, fun ω => min (U' ω) (TB ω), (hm.stops T _ hTm (measurable_stop hT') ?_).2 hT', hT', ?_⟩
  · filter_upwards [hT, hUσ] with ω h1 h2 using ⟨h1.1.trans h2, h1.2⟩
  · filter_upwards [hT, hUσ, hU', hg] with ω h1 h2 h3 h4
    refine ⟨h1.1.trans h2, h1.2, h1.1.trans (min_le_left _ _), min_le_right _ _, fun t ht hta htb => ?_⟩
    have h5 : s ω t ≤ s ω (T ω) := by
      rw [← h1.2, h3]
      refine le_min (h4.2.1.monotoneOn ht h2 (le_min hta ht)) htb
    exact (h4.2.1.le_iff_le ht (h1.1.trans h2)).1 h5

end Pair

end IGBlueprint.Lib.N4_1Diff
