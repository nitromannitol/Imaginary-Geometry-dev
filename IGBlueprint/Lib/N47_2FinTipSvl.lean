import IGBlueprint.Lib.N47_2FinTipSin
import IGBlueprint.Lib.N15_1Gt4
import IGBlueprint.Lib.N6_3Init

/-!
# Node 47.2, points of the chord that are visited in one short window only

`ae_sv`: a chord of a legal word with `4 < K` has the property `SV`. After a rational time at which no force point is at
the tip, the restarted chord does not return to its start (node 15.1); then `sv_stage` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N15_1
open IGBlueprint.Lib.N15_3R (NoReturn noReturn_of_times measurableSet_noReturn)

/-- No return to the start of the restarted path, at a time with positive gaps. -/
theorem ae_noReturn_at {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ready) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ a ∂stageLaw K w, a ∈ gapEvent w t → NoReturn (rpath w t a) := by
  have hK0 : 0 < K := by linarith
  have h := stage_markov_restart hK0 hw.1 ht (pastMeasurable_gapEvent w t) measurableSet_noReturn.compl
  have hS : MeasurableSet {a : Stage | a ∈ gapEvent w t ∧ (t : ℝ≥0∞) < a.life} :=
    (measurableSet_of_past (X := id)
      (N2_1.adapted_const (X := fun s (a : Stage) => a.W s) PathMeasurable.measurable_life
        fun s => stW s)
      (fun i => N2_1.adapted_const PathMeasurable.measurable_life fun s => stV .left i.val s)
      (fun j => N2_1.adapted_const PathMeasurable.measurable_life fun s => stV .right j.val s)
      (pastMeasurable_gapEvent w t)).inter
      (measurableSet_lt measurable_const PathMeasurable.measurable_life)
  have hae : (fun a : Stage => chordal K (a.reword w t) {c | NoReturn c}ᶜ) =ᵐ[(stageLaw K w).restrict
      {a : Stage | a ∈ gapEvent w t ∧ (t : ℝ≥0∞) < a.life}] 0 := by
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [N15_1M.ae_ready_reword hK0 hw.1 t] with a ha hmem
    have hg := hmem.1.2
    have h0 := cum_reword_zero (w := w) (t := t) (a := a) hg.1 hg.2
    have hE := chord_clauses_gt4 K hK _ (ha hmem.2)
    refine ae_iff.1 (hE.mono fun c hc => noReturn_of_times (hc.2 fun s => ?_).2.2)
    rw [h0 s]
    unfold avoid
    constructor <;> linarith
  have hzero : ∫⁻ a in {a : Stage | a ∈ gapEvent w t ∧ (t : ℝ≥0∞) < a.life},
      chordal K (a.reword w t) {c | NoReturn c}ᶜ ∂stageLaw K w = 0 :=
    (lintegral_congr_ae hae).trans lintegral_zero
  rw [hzero] at h
  rw [ae_iff]
  refine measure_mono_null (fun a ha => ?_) h
  simp only [mem_ofPred_eq, not_imp] at ha
  exact ⟨ha.1, ha.1.1, ha.2⟩

/-- **Every time window of the chord has a point in the half-plane that is visited in this window only.** -/
theorem ae_sv {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) : ∀ᵐ c ∂chordal K w, SV half c.run := by
  have hr : w.ready := N5_2.ready_of_legal hw
  have hK0 : 0 < K := by linarith
  obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK0 hw.1)
  have e1 : stageLaw K w = e.law.map X := hmap.symm
  have hpath : AEMeasurable Stage.path (e.law.map X) := by
    rw [← e1]; exact PathMeasurable.aemeasurable_path hK0 hw.1
  show ∀ᵐ c ∂(stageLaw K w).map Stage.path, SV half c.run
  rw [e1, AEMeasurable.map_map_of_aemeasurable hpath hX, ae_map_iff (hpath.comp_aemeasurable hX) measurableSet_sv]
  have h1 : ∀ᵐ ω ∂e.law, ∀ r : ℚ, 0 < r → X ω ∈ gapEvent w (r : ℝ).toNNReal →
      NoReturn (rpath w (r : ℝ).toNNReal (X ω)) := by
    refine ae_all_iff.2 fun r => ?_
    by_cases h : 0 < r
    · filter_upwards [ae_of_ae_map hX (e1 ▸ ae_noReturn_at hK hr
        (Real.toNNReal_pos.2 (by exact_mod_cast h : (0 : ℝ) < r)))] with ω h2 _ h3
      exact h2 h3
    · exact ae_of_all _ fun ω h' => absurd h' h
  obtain ⟨-, ⟨F, B, hE⟩, hae⟩ := hR
  have := hE.1
  have hζ : ∀ᵐ ω ∂e.law, (Drive.life ∘ (Stage.toDrive ∘ X)) ω = ⊤ :=
    InteractingSLE.Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hw.1 (N6_3.leftAdm hw)
      (N6_3.rightAdm hw) hE.2
  filter_upwards [hE.2.2.2.2.2, hae, h1, hζ] with ω hp hfg h1ω hl
  obtain ⟨hpW0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcL, hcR, -⟩ := hp
  refine sv_ofFun (N4_3Start.fromTime_continuousOn hfg.2) (sv_stage (w := w) hfg.2 hfg.1.1 hfg.1.2.1 hpW0 hl
    fun s₁ s₂ h0 h12 => ?_)
  obtain ⟨r, hr1, hr2, hgap⟩ := exists_rat_gap (w := w) hfg.1.1 hfg.1.2.1 hcL hcR h0 h12
    (by rw [show (X ω).life = ⊤ from hl]; exact ENNReal.coe_lt_top)
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt h0 hr1
  exact ⟨(r : ℝ).toNNReal, by rwa [Real.coe_toNNReal _ hr0.le], by rwa [Real.coe_toNNReal _ hr0.le],
    h1ω r (by exact_mod_cast hr0) hgap⟩

end IGBlueprint.Lib.N47_2FinTip
