import IGBlueprint.Lib.N15_1RetF
import IGBlueprint.Lib.StageMarkovM2
import IGBlueprint.Lib.N61_1R
import IGBlueprint.Lib.N7_3FinEnd

/-!
# Node 8.3: the restarted trace, also for a finite lifetime

`N15_1.restartTraceAt_top` identifies the trace of the restarted stage with the shifted tip when the
lifetime is infinite. Here the same is proved almost surely for every lifetime (`ae_restart`): the
event that the trace read off a killed history is the trace of its driver at rational times is
almost sure for the restarted word, and passes to the restarted history by the Markov property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N2_1 InteractingSLE.LawUnique

/-- The nonnegative rationals as times. -/
def rt (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

/-- The history is read correctly: the stage made from its drive is good and has the driving trace
at rational times. -/
def Rd (w : Word) : Set (HS w) :=
  {h | N61_1.mkStage (Ψ w h) ∈ PathMeasurable.good ∧ ∀ q : ℚ, (rt q : ℝ≥0∞) < h.1 →
    (N61_1.mkStage (Ψ w h)).η (rt q) = InteractingSLE.LP.traceAt (rt q) (Ψ w h).W}

open Classical in
theorem measurableSet_Rd (w : Word) : MeasurableSet (Rd w) := by
  have hΨ := measurable_Ψ w
  have hmk : Measurable fun h : HS w => N61_1.mkStage (Ψ w h) :=
    N61_1.measurable_mkStage.comp hΨ
  have hη : ∀ t : ℝ≥0, Measurable fun a : Stage => a.η t := fun t =>
    (measurable_pi_apply t).comp N2_5.measurable_stage_obs.1
  have hW : Measurable fun d : Drive => d.W := by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    exact measurable_fst.comp hD
  have e : Rd w = (fun h : HS w => N61_1.mkStage (Ψ w h)) ⁻¹' PathMeasurable.good ∩
      ⋂ q : ℚ, {h : HS w | (rt q : ℝ≥0∞) < h.1 →
        (N61_1.mkStage (Ψ w h)).η (rt q) = InteractingSLE.LP.traceAt (rt q) (Ψ w h).W} := by
    ext h
    simp only [Rd, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [e]
  refine (hmk PathMeasurable.measurableSet_good).inter (MeasurableSet.iInter fun q => ?_)
  exact (measurableSet_lt measurable_const measurable_fst).imp
    (measurableSet_eq_fun ((hη _).comp hmk)
      ((InteractingSLE.LP.measurable_traceAt _).comp (hW.comp hΨ)))

/-- A regular stage whose killed drive is read off its history is read correctly. -/
theorem mem_Rd {w : Word} {a : Stage} {h : HS w} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (h1 : (a.toDrive.killed w).W = (Ψ w h).W)
    (h2 : (a.toDrive.killed w).life = (Ψ w h).life) : h ∈ Rd w := by
  have hη : (N61_1.mkStage (Ψ w h)).η = a.η := by
    rw [← N61_1.ctrace_killed w hg hW hW0]
    show StageLaw.ctrace (Ψ w h) = StageLaw.ctrace (a.toDrive.killed w)
    unfold StageLaw.ctrace
    rw [h1, h2]
  have hl : (N61_1.mkStage (Ψ w h)).life = a.life := h2.symm
  refine ⟨?_, fun q hq => ?_⟩
  · have := PathMeasurable.good_of_generated hg
    simpa only [PathMeasurable.good, PathMeasurable.Tail, PathMeasurable.endPt,
      PathMeasurable.endC, mem_ofPred_eq, hη, hl] using this
  · have hq' : (rt q : ℝ≥0∞) < a.life := by
      rw [← hl]
      exact hq
    rw [hη, ← h1, ← InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hg.1 hW.continuousOn hW0 hq']
    refine InteractingSLE.LP.traceAt_congr fun r hr => ?_
    exact (ite_eq_left ((ENNReal.coe_le_coe.2 hr).trans_lt hq')).symm

theorem hist_Rd {K : ℝ} (hK : 0 < K) {w : Word} {s : St w.left.length w.right.length}
    (hs : s ∈ GoodStart) : stageLaw K (wd w s) (stKh w ⁻¹' (Rd w)ᶜ) = 0 := by
  have hw' := ordered_wd hs
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hEv⟩, hae⟩, -, hlaw⟩ : IsStageLaw K (wd w s) (stageLaw K (wd w s)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw')
  have := hEv.1
  have hE' : InteractingSLE.IsIntegratedSLEEvolution K s.1 s.2 w.ρL w.ρR e.law F
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) B (fun ω => (X ω).life) :=
    evol_reindex (length_left_wd (s := s)).symm (length_right_wd (s := s)).symm
      (fun i => by rw [xL_wd]; rfl) (fun j => by rw [xR_wd]; rfl)
      (fun i => by rw [ρL_wd]; rfl) (fun j => by rw [ρR_wd]; rfl)
      (fun i => by rfl) (fun j => by rfl) hEv.2
  have hk := ae_killed_eq_of (X := Stage.toDrive ∘ X) hK hE'
  rw [← hlaw, Measure.map_apply hXm ((measurable_stKh w) (measurableSet_Rd w).compl)]
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hk.and (hae.and hEv.2.2.2.2.2)))
  intro hcon
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcon
  exact hω (mem_Rd h3.2 h3.1.1 h4.1 h1 h2)

theorem ae_Rd {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life → stSh w t a ∈ Rd w := by
  have h := stage_markov_hist hK hw ht (B := univ) MeasurableSet.univ (measurableSet_Rd w).compl
  have hz : ∫⁻ a in {a | a ∈ univ ∧ (t : ℝ≥0∞) < a.life},
      stageLaw K (a.reword w t) (stKh w ⁻¹' (Rd w)ᶜ) ∂stageLaw K w = 0 := by
    have hS : MeasurableSet {a : Stage | a ∈ univ ∧ (t : ℝ≥0∞) < a.life} := by
      simpa using measurableSet_lt measurable_const PathMeasurable.measurable_life
    refine (lintegral_congr_ae ((ae_restrict_iff' hS).2 ?_)).trans lintegral_zero
    filter_upwards [N61_1.ae_good hK hw ht] with a ha hmem
    exact hist_Rd hK (ha hmem.2)
  rw [hz] at h
  rw [ae_iff]
  refine measure_mono_null (fun a ha => ?_) h
  simp only [mem_ofPred_eq, not_imp] at ha
  exact ⟨mem_univ _, ha.1, ha.2⟩

theorem restart_of_Rd {w : Word} {t : ℝ≥0} {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hW0 : a.W 0 = 0) (h : stSh w t a ∈ Rd w) :
    N15_1.RestartTraceAt w t a := by
  refine ⟨h.1, fun v hv => ?_⟩
  have hc : Continuous (N15_1.rStage w t a).η := h.1.1
  have hev : ∀ q : ℚ, (rt q : ℝ≥0∞) < a.life - t →
      (N15_1.rStage w t a).η (rt q) = InteractingSLE.Zhan.shiftTip a.W t (rt q) := fun q hq =>
    (h.2 q hq).trans (N15_1.traceAt_psi hg hW hV hW0 hq).1
  have h2 := (N15_1.traceAt_psi (w := w) hg hW hV hW0 hv).2
  rcases eq_or_ne v 0 with h0 | h0
  · subst h0
    have e : rt 0 = 0 := by simp [rt]
    rw [← e]
    exact hev 0 (by rw [e]; exact hv)
  · have hv0 : 0 < v := pos_iff_ne_zero.2 h0
    have hq : ∀ n : ℕ, ∃ q : ℚ, (v : ℝ) - 1 / (n + 1) < q ∧ (q : ℝ) < v := fun n =>
      exists_rat_btwn (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                          linarith)
    choose q hq1 hq2 using hq
    have hlt : ∀ n, rt (q n) < v := fun n => by
      rw [rt, ← NNReal.coe_lt_coe, Real.coe_toNNReal']
      exact max_lt (hq2 n) (NNReal.coe_pos.2 hv0)
    have hlim : Tendsto (fun n => rt (q n)) atTop (𝓝 v) := by
      have h3 : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (v : ℝ)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => (v : ℝ) - 1 / (n + 1))
          (h := fun _ => (v : ℝ)) ?_ tendsto_const_nhds (fun n => (hq1 n).le) fun n => (hq2 n).le
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have := (continuous_real_toNNReal.tendsto (v : ℝ)).comp h3
      rwa [Real.toNNReal_coe] at this
    have h4 := (hc.tendsto v).comp hlim
    have h5 : Tendsto (fun n => InteractingSLE.Zhan.shiftTip a.W t (rt (q n))) atTop
        (𝓝 (InteractingSLE.Zhan.shiftTip a.W t v)) :=
      h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hlt n).le⟩)
    refine tendsto_nhds_unique h4 (h5.congr fun n => ?_)
    exact (hev (q n) ((ENNReal.coe_lt_coe.2 (hlt n)).trans hv)).symm

/-- A measurable choice of the stage of a path. -/
def Reads (K : ℝ) (w : Word) (G : Curve → Stage) : Prop :=
  Measurable G ∧ (chordal K w).map G = stageLaw K w ∧
    ∀ᵐ c ∂chordal K w, (G c).path = c ∧ N7_3Fin.Facts w (G c)

/-- **The restarted trace is the shifted tip**, almost surely, for every lifetime. -/
theorem ae_restart {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {G : Curve → Stage}
    (hG : Reads K w G) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ c ∂chordal K w, (t : ℝ≥0∞) < (G c).life → N15_1.RestartTraceAt w t (G c) := by
  have h1 := ae_Rd hK hw ht
  rw [← hG.2.1] at h1
  filter_upwards [ae_of_ae_map hG.1.aemeasurable h1, hG.2.2] with c h2 h3 h4
  exact restart_of_Rd h3.2.gen h3.2.frozen.1 h3.2.frozen.2.1 h3.2.zero (h2 h4)

end IGBlueprint.Lib.N8_3Fin
