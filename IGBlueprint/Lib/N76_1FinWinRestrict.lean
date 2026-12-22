import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FreeWindowCore

/-!
# Node 76.1: the window property on open subsets and under measure preserving homeomorphisms
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1VagueLocal N76_1FreeWindowCore QuantumZipper.E6

variable {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

theorem setLIntegral_shrink {vol : Measure X} {D D' : Set X} (hD' : MeasurableSet D')
    (hs : D' ⊆ D) {g : X → ℝ≥0∞} (hg : ∀ x ∉ D', g x = 0) :
    ∫⁻ x in D, g x ∂vol = ∫⁻ x in D', g x ∂vol := by
  have h1 : g = D'.indicator g := by
    funext x
    by_cases hx : x ∈ D'
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hg x hx]
  rw [h1, setLIntegral_indicator hD', inter_eq_left.2 hs]
  exact setLIntegral_congr_fun hD' fun x hx => (indicator_of_mem hx g).symm

/-- The window property restricts to open subsets. -/
theorem hasWindow_restrict {vol : Measure X} [IsFiniteMeasureOnCompacts vol] {D D' : Set X}
    (hD : IsOpen D) (hD' : IsOpen D') (hs : D' ⊆ D) {a b : ℝ} {c c' : ℕ → ℝ} {Z : X → ℝ → ℝ}
    {μ : Measure X} (h : HasWindowProperty vol D a b c c' Z μ) :
    HasWindowProperty vol D' a b c c' Z (μ.restrict D') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hZ : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D' ×ˢ Ioi 0) :=
    h1.mono (prod_mono hs Subset.rfl)
  have hint : ∀ f : X → ℝ, tsupport f ⊆ D' → ∫ x, f x ∂μ.restrict D' = ∫ x, f x ∂μ :=
    fun f hf => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hf h)
  refine ⟨hZ, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.restrict_apply hD'.measurableSet.compl, compl_inter_self, measure_empty]
  · exact fun K hK hKc => (Measure.restrict_apply_le _ _).trans_lt (h2.2.1 K (hK.trans hs) hKc)
  · exact fun K hK hKc => Eventually.of_forall fun n =>
      qMeasure_compact_lt_top hD' hZ hKc hK (by positivity)
  · intro f hf hfc hfD
    rw [hint f hfD]
    refine (h2.2.2.2 f hf hfc (hfD.trans hs)).congr fun n => ?_
    rw [integral_qMeasure hD h1 (by positivity), integral_qMeasure hD' hZ (by positivity)]
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hD.measurableSet hs fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hfD h), mul_zero]
  · exact fun x => le_antisymm ((Measure.restrict_apply_le _ _).trans (h3.1 x).le) zero_le
  · intro B hB hBo hBn
    rw [Measure.restrict_apply hBo.measurableSet, inter_eq_left.2 hB]
    exact h3.2 B (hB.trans hs) hBo hBn
  · intro N hN f hf hfc hfD hf0
    obtain ⟨k1, k2⟩ := h4 N hN f hf hfc (hfD.trans hs) hf0
    have h0 : ∀ g : X → ℝ≥0∞, ∀ x ∉ D', g x * ENNReal.ofReal (f x) = 0 := fun g x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hfD h), ENNReal.ofReal_zero, mul_zero]
    rw [hint f hfD]
    exact ⟨k1.congr fun j => by rw [setLIntegral_shrink hD'.measurableSet hs (h0 _)],
      k2.congr fun j => by rw [setLIntegral_shrink hD'.measurableSet hs (h0 _)]⟩

/-- The window property under a measure preserving homeomorphism. -/
theorem hasWindow_homeo {vol : Measure X} [IsFiniteMeasureOnCompacts vol] {D : Set X}
    (hD : IsOpen D) (e : X ≃ₜ X) (he : MeasurePreserving e vol vol) {a b : ℝ} {c c' : ℕ → ℝ}
    {Z : X → ℝ → ℝ} {μ : Measure X} (h : HasWindowProperty vol D a b c c' Z μ) :
    HasWindowProperty vol (e ⁻¹' D) a b c c' (fun x r => Z (e x) r) (μ.map e.symm) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hD' : IsOpen (e ⁻¹' D) := hD.preimage e.continuous
  have hZ : ContinuousOn (fun p : X × ℝ => Z (e p.1) p.2) ((e ⁻¹' D) ×ˢ Ioi 0) :=
    h1.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨hp.1, hp.2⟩
  have hem : MeasurableEmbedding e := e.measurableEmbedding
  have hap : ∀ s : Set X, MeasurableSet s → μ.map e.symm s = μ (e.symm ⁻¹' s) := fun s hs =>
    Measure.map_apply e.symm.continuous.measurable hs
  have hint : ∀ f : X → ℝ, ∫ x, f x ∂μ.map e.symm = ∫ x, f (e.symm x) ∂μ := fun f =>
    e.symm.measurableEmbedding.integral_map f
  have hK : ∀ K ⊆ e ⁻¹' D, IsCompact K → e.symm ⁻¹' K ⊆ D ∧ IsCompact (e.symm ⁻¹' K) :=
    fun K hKD hKc => ⟨fun x hx => by simpa using hKD hx, e.symm.isCompact_preimage.2 hKc⟩
  have hf : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ e ⁻¹' D →
      Continuous (fun x => f (e.symm x)) ∧ HasCompactSupport (fun x => f (e.symm x)) ∧
        tsupport (fun x => f (e.symm x)) ⊆ D := by
    intro f hf hfc hfD
    refine ⟨hf.comp e.symm.continuous, hfc.comp_homeomorph e.symm, ?_⟩
    refine (tsupport_comp_subset_preimage f e.symm.continuous).trans fun x hx => ?_
    simpa using hfD hx
  refine ⟨hZ, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hap _ hD'.measurableSet.compl]
    refine measure_mono_null (fun x hx => ?_) h2.1
    simpa using hx
  · intro K hKD hKc
    rw [hap _ hKc.isClosed.measurableSet]
    exact h2.2.1 _ (hK K hKD hKc).1 (hK K hKD hKc).2
  · exact fun K hKD hKc => Eventually.of_forall fun n =>
      qMeasure_compact_lt_top hD' hZ hKc hKD (by positivity)
  · intro f hf1 hf2 hf3
    obtain ⟨g1, g2, g3⟩ := hf f hf1 hf2 hf3
    rw [hint]
    refine (h2.2.2.2 _ g1 g2 g3).congr fun n => ?_
    rw [integral_qMeasure hD h1 (by positivity), integral_qMeasure hD' hZ (by positivity)]
    rw [← he.setIntegral_preimage_emb hem]
    simp only [Homeomorph.symm_apply_apply]
    rfl
  · intro x
    rw [hap _ (measurableSet_singleton x)]
    have : e.symm ⁻¹' {x} = {e x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h => by rw [← h, e.apply_symm_apply], fun h => by rw [h, e.symm_apply_apply]⟩
    rw [this]
    exact h3.1 _
  · intro B hB hBo hBn
    rw [hap _ hBo.measurableSet]
    refine h3.2 _ (fun x hx => by simpa using hB hx) (hBo.preimage e.symm.continuous) ?_
    obtain ⟨x, hx⟩ := hBn
    exact ⟨e x, by simpa using hx⟩
  · intro N hN f hf1 hf2 hf3 hf0
    obtain ⟨g1, g2, g3⟩ := hf f hf1 hf2 hf3
    obtain ⟨k1, k2⟩ := h4 N hN _ g1 g2 g3 fun x => hf0 _
    rw [hint]
    refine ⟨k1.congr fun j => ?_, k2.congr fun j => ?_⟩
    · rw [← he.setLIntegral_comp_preimage_emb hem]
      simp only [Homeomorph.symm_apply_apply]
      rfl
    · rw [← he.setLIntegral_comp_preimage_emb hem]
      simp only [Homeomorph.symm_apply_apply]
      rfl

end IGBlueprint.Lib.N76_1Fin
