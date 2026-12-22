import IGBlueprint.Lib.N77_3FinCusp
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N1_3Bare
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N7_4FinW

/-!
# Node 77.3: one finite measure cannot charge all ribbons

`no_measure`: for two ends `a ≠ b` of a chart, no finite measure `M` on curves is, on every valid ribbon in the
domain, equivalent to the reference law of the ribbon. Every ribbon of `N77_3FinCusp` has positive mass for its
reference law, there are uncountably many of them, and the events of confinement are disjoint.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib

variable {f : SphereMap} {U : Region} {a b : Sph} {c c' q : ℝ}

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem meas_conf (a b : Sph) {K : Set Sph} (hK : IsClosed K) :
    MeasurableSet {A : Curve | A.start = a ∧ A.finish = b ∧ A.trace ⊆ K} :=
  (N1_1.measurable_start (measurableSet_singleton a)).inter
    ((N1_1.measurable_finish (measurableSet_singleton b)).inter (N17_2Chart.isClosed_traceIn hK).measurableSet)

end

/-- The chord of a domain is confined to the closed domain. -/
theorem chord_conf (hq : q ∈ Ioo 0 4) {g : SphereMap} {V : Region} (hg : ChordChart g V a b) :
    inChart g (chordal q .bare) {A | A.start = a ∧ A.finish = b ∧ A.trace ⊆ closure V} = 1 := by
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have hlegal : Word.bare.legal := ⟨N1_3.bare_ready.1, fun s r _ => by
    rw [show Word.bare.cum s r = 0 by rw [N61_1.cum_eq]; cases s <;> rfl]; norm_num⟩
  have hG := N4_5I.C3a q .bare hk N1_3.bare_ready hlegal
  have hp : IsProbabilityMeasure (chordal q .bare) := N7_4Fin.prob_chordal hk N1_3.bare_ready
  have hm : AEMeasurable (fun A : Curve => A.map g) (chordal q .bare) :=
    N17_2Chart.aemeasurable_map half_compact hg.1.2 (hG.mono fun A h => h.2.2.2.1)
  rw [inChart, Measure.map_apply_of_aemeasurable hm (meas_conf a b isClosed_closure)]
  rw [← measure_univ (μ := chordal q .bare)]
  refine measure_congr (eventuallyEqSet_univ.2 (hG.mono fun A h => ?_))
  obtain ⟨m1, m2, m3⟩ := N9_3Fin.map_facts' half_compact h.2.2.2.1 hg.1.2
  refine ⟨m1.trans ?_, m2.trans ?_, ?_⟩
  · rw [show A.start = pt 0 from h.2.1, hg.2.1]
  · rw [show A.finish = pole from h.2.2.1, hg.2.2]
  · rw [m3, closure_eq hg.1]; exact image_mono h.2.2.2.1

theorem uncountable_pos : ¬ (univ : Set (Ioi (0 : ℝ))).Countable := by
  rw [countable_univ_iff, ← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Ioi_real]
  exact not_le.2 Cardinal.aleph0_lt_continuum

/-- **No finite measure is comparable on every ribbon with the reference law.** -/
theorem no_measure (hq : q ∈ Ioo 0 4) (h : Two f U a b) (M : Measure Curve) [IsFiniteMeasure M]
    (hM : ∀ B : Ribbon, B.valid → B.entry = a → B.exit = b → B.outer ⊆ U →
      Equivalent (M.restrict {A | B.confined A}) (B.reference q .bare)) : False := by
  have key : ∀ c : Ioi (0 : ℝ),
      0 < M {A | A.start = a ∧ A.finish = b ∧ A.trace ⊆ closure (cell f c)} := by
    rintro ⟨c, hc⟩
    obtain ⟨B, h1, h2, h3, h4, h5⟩ := h.exists_ribbon hc
    have h6 := (hM B h1 h2 h3 (h4 ▸ h.cell_sub hc)).2
    have hset : {A | B.confined A} = {A | A.start = a ∧ A.finish = b ∧ A.trace ⊆ closure (cell f c)} :=
      ext h5
    have hchart : ChordChart B.chart (cell f c) a b := by rw [← h2, ← h3, ← h4]; exact h1.1
    have hms := meas_conf a b (isClosed_closure (s := cell f c))
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h7 : M.restrict {A | B.confined A} univ = 0 := by
      rw [Measure.restrict_apply_univ, hset]; exact h0
    have h8 := h6 h7
    change (inChart B.chart (chordal q .bare)).restrict {A | B.confined A} univ = 0 at h8
    rw [Measure.restrict_apply_univ, hset, chord_conf hq hchart] at h8
    exact one_ne_zero h8
  have hd : Pairwise (Function.onFun Disjoint fun c : Ioi (0 : ℝ) =>
      {A : Curve | A.start = a ∧ A.finish = b ∧ A.trace ⊆ closure (cell f c)}) := by
    rintro ⟨c, hc⟩ ⟨c', hc'⟩ hne
    rw [Function.onFun, disjoint_left]
    rintro A ⟨h1, h2, h3⟩ ⟨-, -, h4⟩
    rcases lt_or_gt_of_ne (show c ≠ c' from fun e => hne (Subtype.ext e)) with h5 | h5
    · exact h.disj hc h5 h1 h2 h3 h4
    · exact h.disj hc' h5 h1 h2 h4 h3
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion (μ := M)
    (fun c : Ioi (0 : ℝ) => meas_conf a b (isClosed_closure (s := cell f c))) hd
  refine uncountable_pos (hcount.mono fun c _ => key c)

end IGBlueprint.Lib.N77_3Fin
