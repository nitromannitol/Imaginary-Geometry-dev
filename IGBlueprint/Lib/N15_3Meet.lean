import IGBlueprint.Lib.N15_3Strong
import InteractingSLE.Spec.Sec7.ContinuityProb2Restart
import InteractingSLE.Spec.Ito.FiltrationBasic

/-!
# Node 15.3: the restart at the first meeting of a mark with the driver (IG.tex 7224-7230)

"Restart there with adjacent weights `0, s`." The first visit of a real point `x` is the first
meeting of the driver with a passive mark put at `x`. That time is a stopping time once the run
is read in the usual augmentation of its filtration (Leo's `isStoppingTime_firstMeet_off`: the
gap is continuous off a null set, and null sets belong to the augmentation).

* `ae_rpath_at`: Markov transfer at a stopping time of any filtration of a run. An almost sure
  property of the chords of every ready word satisfying `Q` holds almost surely for the path
  restarted at `T`, on an event of `𝓕_T` where `0 < T < ζ` and the restarted word satisfies `Q`.
* `meetT w j0 X`: the first meeting time of the right mark `j0` with the driver.
* **`ae_rpath_meet`**: along a run, the transfer at the first meeting time, wherever it is a
  positive time before the lifetime.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3Meet

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.StageMarkovStop
  IGBlueprint.Lib.N15_1M IGBlueprint.Lib.N15_3Strong IGBlueprint.Lib.N2_1

variable {K : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}

/-- **Markov transfer at a stopping time of a run.** -/
theorem ae_rpath_at (hK : 0 < K) {𝓖 : Filtration ℝ≥0 e.sigma} {Bm : ℝ≥0 → e.space → ℝ}
    (hEv : Evolves K w e.law 𝓖 (Stage.toDrive ∘ X) Bm)
    {T : e.space → ℝ≥0} (hT : IsStoppingTime 𝓖 fun ω => ((T ω : ℝ≥0) : WithTop ℝ≥0))
    {A : Set e.space} (hA : MeasurableSet[hT.measurableSpace] A)
    (hAζ : ∀ ω ∈ A, (T ω : ℝ≥0∞) < (X ω).life) (hA0 : ∀ ω ∈ A, 0 < T ω)
    (Q : Word → Prop) (hQ : ∀ᵐ ω ∂e.law, ω ∈ A → Q ((X ω).reword w (T ω)))
    {P : Set Curve} (hP : MeasurableSet P)
    (hall : ∀ w' : Word, w'.ready → Q w' → ∀ᵐ c ∂chordal K w', c ∈ P) :
    ∀ᵐ ω ∂e.law, ω ∈ A → rpath w (T ω) (X ω) ∈ P := by
  have := hEv.1
  have hAm : MeasurableSet A := hT.measurableSpace_le _ hA
  have hf : Measurable (N61_1.pathOf ∘ Ψ w) := N61_1.measurable_pathOf.comp (measurable_Ψ w)
  have hmain := hist_markov_stop hK hEv.2 hT hA hAζ hA0 (hf hP.compl)
  have hzero : ∀ᵐ ω ∂e.law, ω ∈ A →
      histLaw K w.ρL w.ρR (stSt w (T ω) (X ω)) ((N61_1.pathOf ∘ Ψ w) ⁻¹' Pᶜ) = 0 := by
    filter_upwards [hEv.2.2.2.2.2, hQ] with ω hp hq hω
    have hg := goodStart_of_path hp (hA0 ω hω) (hAζ ω hω)
    have hc : chordal K (wd w (stSt w (T ω) (X ω))) =
        (histLaw K w.ρL w.ρR (stSt w (T ω) (X ω))).map (N61_1.pathOf ∘ Ψ w) :=
      chordal_wd hK hg
    have hz : chordal K ((X ω).reword w (T ω)) Pᶜ = 0 :=
      ae_iff.1 (hall _ (ready_reword_of_path hp (hAζ ω hω)) (hq hω))
    rw [show (X ω).reword w (T ω) = wd w (stSt w (T ω) (X ω)) from rfl, hc,
      Measure.map_apply hf hP.compl] at hz
    exact hz
  have h0 := hmain.trans ((setLIntegral_congr_fun_ae (g := fun _ => (0 : ℝ≥0∞)) hAm
    hzero).trans lintegral_zero)
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h0
  simp only [mem_ofPred_eq, not_imp] at hω
  exact ⟨hω.1, hω.2⟩

/-- The first meeting time of the right mark `j0` with the driver, along a run. -/
abbrev meetT (w : Word) (j0 : Fin w.right.length) (X : e.space → Stage) : e.space → ℝ≥0∞ :=
  InteractingSLE.Sec7.firstMeet (fun s ω => (X ω).W s)
    (fun s ω => (X ω).toDrive.right w j0 s) (fun ω => (X ω).life)

/-- **The restart at the first meeting time**: along a run, an almost sure property of the chords
of every ready word satisfying `Q` holds almost surely for the path restarted at the first
meeting of the mark `j0` with the driver, wherever that time is positive and before the
lifetime and the restarted word satisfies `Q` there almost surely. -/
theorem ae_rpath_meet (hK : 0 < K) (hR : Runs K w e.law X) (j0 : Fin w.right.length)
    (Q : Word → Prop) {P : Set Curve} (hP : MeasurableSet P)
    (hall : ∀ w' : Word, w'.ready → Q w' → ∀ᵐ c ∂chordal K w', c ∈ P)
    (hQ : ∀ᵐ ω ∂e.law, ∀ t0 : ℝ≥0, meetT w j0 X ω = t0 → 0 < t0 →
      (t0 : ℝ≥0∞) < (X ω).life → Q ((X ω).reword w t0)) :
    ∀ᵐ ω ∂e.law, ∀ t0 : ℝ≥0, meetT w j0 X ω = t0 → 0 < t0 →
      (t0 : ℝ≥0∞) < (X ω).life → rpath w t0 (X ω) ∈ P := by
  obtain ⟨-, ⟨F, Bm, hEv⟩, hfg⟩ := hR
  have := hEv.1
  set 𝓖 := InteractingSLE.usualAugmentation F e.law with h𝓖
  have hE𝓖 : Evolves K w e.law 𝓖 (Stage.toDrive ∘ X) Bm :=
    ⟨hEv.1, InteractingSLE.Ito.isIntegratedSLEEvolution_usualAugmentation hEv.2⟩
  -- the gap is continuous off a null set of the augmentation
  set N₀ : Set e.space := {ω | ¬ ContinuousOn (fun t => (X ω).toDrive.right w j0 t - (X ω).W t)
    {t | (t : ℝ≥0∞) < (X ω).life}} with hN₀def
  have hN₀ : e.law N₀ = 0 := by
    rw [← ae_iff]
    filter_upwards [hfg] with ω h
    exact ((h.1.2.1 .right j0).sub h.1.1).continuousOn
  set N := toMeasurable e.law N₀ with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : e.law N = 0 := by rw [hNdef, measure_toMeasurable]; exact hN₀
  have hNt : ∀ t, MeasurableSet[𝓖 t] N := fun t =>
    InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hNm hN0 t
  have hc : ∀ ω ∉ N, ContinuousOn (fun t => (X ω).toDrive.right w j0 t - (X ω).W t)
      {t | (t : ℝ≥0∞) < (X ω).life} := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have hτ := InteractingSLE.Sec7.isStoppingTime_firstMeet_off hE𝓖.2.2.1 (hE𝓖.2.2.2.2.1 j0) hNt hc
  set τ : e.space → ℝ≥0∞ := InteractingSLE.Sec7.zeroOn N (meetT w j0 X) with hτdef
  -- the truncations
  set T : ℕ → e.space → ℝ≥0 := fun M ω => (min (τ ω) (M : ℝ≥0∞)).toNNReal with hTdef
  have hTc : ∀ M ω, ((T M ω : ℝ≥0) : ℝ≥0∞) = min (τ ω) (M : ℝ≥0∞) := fun M ω =>
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have hTs : ∀ M : ℕ, IsStoppingTime 𝓖 fun ω => ((T M ω : ℝ≥0) : WithTop ℝ≥0) := by
    intro M
    have h := hτ.min_const (M : ℝ≥0)
    convert h using 2 with ω
    exact hTc M ω
  set A : ℕ → Set e.space := fun M => {ω | T M ω < M} ∩ {ω | 0 < T M ω} ∩
    {ω | ((T M ω : ℝ≥0) : ℝ≥0∞) < (X ω).life} with hAdef
  have hA : ∀ M, MeasurableSet[(hTs M).measurableSpace] (A M) := by
    intro M
    refine (((hTs M).measurableSet_lt' (M : ℝ≥0)).congr ?_ |>.inter
      (((hTs M).measurableSet_gt' 0).congr ?_)).inter
      (InteractingSLE.AuditFix.Markov.measurableSet_lt_lifetime hE𝓖.2 (hTs M))
    · ext ω
      simp only [mem_ofPred_eq, WithTop.coe_lt_coe]
    · ext ω
      simp only [mem_ofPred_eq, WithTop.coe_lt_coe]
  have hnot : ∀ᵐ ω ∂e.law, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  -- on `A M` off `N`, the truncation is the first meeting time
  have hTeq : ∀ M ω, ω ∉ N → ω ∈ A M → meetT w j0 X ω = T M ω := by
    intro M ω hωN hω
    have h1 := hTc M ω
    have hlt : ((T M ω : ℝ≥0) : ℝ≥0∞) < (M : ℝ≥0∞) := by exact_mod_cast hω.1.1
    rw [h1] at hlt ⊢
    have hle : τ ω ≤ (M : ℝ≥0∞) := by
      by_contra hn
      push Not at hn
      rw [min_eq_right hn.le] at hlt
      exact lt_irrefl _ hlt
    rw [min_eq_left hle, hτdef, InteractingSLE.Sec7.zeroOn_of_notMem hωN]
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂e.law, ω ∈ A M → rpath w (T M ω) (X ω) ∈ P := by
    intro M
    refine ae_rpath_at hK hE𝓖 (hTs M) (hA M) (fun ω h => h.2) (fun ω h => h.1.2) Q ?_ hP hall
    filter_upwards [hQ, hnot] with ω hq hωN hω
    exact hq _ (hTeq M ω hωN hω) hω.1.2 hω.2
  filter_upwards [ae_all_iff.2 hM, hnot] with ω h hωN t0 ht0 hpos hlife
  obtain ⟨M, hMt⟩ := exists_nat_gt (t0 : ℝ≥0)
  have hτω : τ ω = t0 := by rw [hτdef, InteractingSLE.Sec7.zeroOn_of_notMem hωN, ht0]
  have hTω : T M ω = t0 := by
    show (min (τ ω) (M : ℝ≥0∞)).toNNReal = t0
    rw [hτω, min_eq_left (by exact_mod_cast hMt.le), ENNReal.toNNReal_coe]
  have hmem : ω ∈ A M := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show T M ω < M
      rw [hTω]
      exact_mod_cast hMt
    · show 0 < T M ω
      rw [hTω]
      exact hpos
    · show ((T M ω : ℝ≥0) : ℝ≥0∞) < (X ω).life
      rw [hTω]
      exact hlife
  have := h M hmem
  rwa [hTω] at this

end IGBlueprint.Lib.N15_3Meet
