import MoT.Anc11Def

/-!
# Join of Section 11, averaging over the random height

A limit in total variation for a fixed height `b → ∞` gives the limit for the height `b_N`, also jointly with `b_N`
(repair G3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk11

open Anc

/-! ## Averaging over the height -/

theorem heightLaw_prob {N : ℝ} (hN : 0 < N) : IsProbabilityMeasure (heightLaw N) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

theorem heightLaw_ac (N : ℝ) : heightLaw N ≪ volume := cond_absolutelyContinuous

theorem heightLaw_ge (N : ℝ) : ∀ᵐ b ∂heightLaw N, N ≤ b :=
  (ae_cond_mem measurableSet_Icc).mono fun _ h => h.1

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}

theorem avg_le [IsProbabilityMeasure P] {F : Ω × ℝ → X} {lam : Measure ℝ} [IsProbabilityMeasure lam]
    (hF : AEMeasurable F (P.prod lam)) {ν : Measure X} [IsProbabilityMeasure ν] {ε : ℝ≥0∞}
    (h : ∀ᵐ b ∂lam, tvDist (P.map fun ω => F (ω, b)) ν ≤ ε) :
    tvDist ((P.prod lam).map fun q => (q.2, F q)) (lam.prod ν) ≤ ε := by
  set F' := hF.mk F
  have hF' : Measurable F' := hF.measurable_mk
  have hm : Measurable fun q : Ω × ℝ => (q.2, F' q) := measurable_snd.prodMk hF'
  have e : (P.prod lam).map (fun q => (q.2, F q)) = (P.prod lam).map fun q => (q.2, F' q) :=
    Measure.map_congr (hF.ae_eq_mk.mono fun q hq => by
      show (q.2, F q) = (q.2, F' q); rw [hq])
  have h1 : ∀ᵐ b ∂lam, ∀ᵐ ω ∂P, F (ω, b) = F' (ω, b) := by
    have h2 : ∀ᵐ q ∂lam.prod P, F q.swap = F' q.swap :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hF.ae_eq_mk
    exact Measure.ae_ae_of_ae_prod h2
  rw [e]
  have key : ∀ᵐ b ∂lam, tvDist (P.map fun ω => F' (ω, b)) ν ≤ ε := by
    filter_upwards [h, h1] with b hb h1b
    rwa [← Measure.map_congr h1b]
  have bd : ∀ s : Set (ℝ × X), MeasurableSet s →
      ((P.prod lam).map fun q => (q.2, F' q)) s = ∫⁻ b, (P.map fun ω => F' (ω, b)) (Prod.mk b ⁻¹' s) ∂lam ∧
      (lam.prod ν) s = ∫⁻ b, ν (Prod.mk b ⁻¹' s) ∂lam := fun s hs => by
    refine ⟨?_, Measure.prod_apply hs⟩
    rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs)]
    refine lintegral_congr fun b => ?_
    have hb : Measurable fun ω => F' (ω, b) := hF'.comp (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply hb (measurable_prodMk_left hs)]
    rfl
  have one : ∀ c : ℝ≥0∞, ∫⁻ _, c ∂lam = c := fun c => by simp
  refine iSup_le fun s => iSup_le fun hs => sup_le ?_ ?_
  · obtain ⟨h1, h2⟩ := bd s hs
    rw [h1, h2, tsub_le_iff_left, ← one ε, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono_ae (key.mono fun b hb => ?_)
    rw [← tsub_le_iff_left]
    exact (le_tvDist (measurable_prodMk_left hs)).trans hb
  · obtain ⟨h1, h2⟩ := bd s hs
    rw [h1, h2, tsub_le_iff_left, ← one ε, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono_ae (key.mono fun b hb => ?_)
    rw [← tsub_le_iff_left]
    exact (le_tvDist' (measurable_prodMk_left hs)).trans hb

theorem aem_height {F : Ω × ℝ → X} [SFinite P] (hF : AEMeasurable F (P.prod volume)) (N : ℝ) :
    AEMeasurable F (P.prod (heightLaw N)) := by
  have : SFinite (heightLaw N) := by unfold heightLaw ProbabilityTheory.cond; infer_instance
  exact hF.mono_ac (Measure.AbsolutelyContinuous.rfl.prod (heightLaw_ac N))

/-- **Averaging, with the height kept.** -/
theorem avg_tendsto [IsProbabilityMeasure P] {F : Ω × ℝ → X} (hF : AEMeasurable F (P.prod volume)) {ν : Measure X}
    [IsProbabilityMeasure ν] (h : Tendsto (fun b => tvDist (P.map fun ω => F (ω, b)) ν) atTop (𝓝 0)) :
    Tendsto (fun N : ℝ => tvDist ((P.prod (heightLaw N)).map fun q => (q.2, F q)) ((heightLaw N).prod ν)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 h ε hε)
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop 0] with N h1 h2
  have := heightLaw_prob h2
  exact avg_le (aem_height hF N) ((heightLaw_ge N).mono fun b hb => hN₀ b (h1.trans hb))

/-- **Averaging, without the height.** -/
theorem avg_tendsto' [IsProbabilityMeasure P] {F : Ω × ℝ → X} (hF : AEMeasurable F (P.prod volume)) {ν : Measure X}
    [IsProbabilityMeasure ν] (h : Tendsto (fun b => tvDist (P.map fun ω => F (ω, b)) ν) atTop (𝓝 0)) :
    Tendsto (fun N : ℝ => tvDist ((P.prod (heightLaw N)).map F) ν) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (avg_tendsto hF h)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have := heightLaw_prob hN
  have e1 : (P.prod (heightLaw N)).map F = ((P.prod (heightLaw N)).map fun q => (q.2, F q)).map Prod.snd :=
    (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (measurable_snd.aemeasurable.prodMk (aem_height hF N))).symm
  have e2 : ν = ((heightLaw N).prod ν).map Prod.snd := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  calc tvDist ((P.prod (heightLaw N)).map F) ν
      = tvDist (((P.prod (heightLaw N)).map fun q => (q.2, F q)).map Prod.snd) (((heightLaw N).prod ν).map Prod.snd) := by
        rw [← e1, ← e2]
    _ ≤ _ := tvDist_map_le measurable_snd

end MoT.Sk11
