import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6Receiving
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N5_3PassivePolarity
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N23_1Chordal
import IGBlueprint.Lib.N27_4RefCaps

/-!
# Node 27.4: after a constant-time restart the future misses a past-measurable real point (card 69)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK

private theorem measurableSet_realPt_mem_trace_copy :
    MeasurableSet {p : ℝ × (Curve × HField) | realPt p.1 ∈ p.2.1.trace} := by
  have hr : Measurable (fun x : ℝ => (realPt x : Sph)) := by
    have hc : Continuous (fun x : ℝ => (realPt x : Sph)) :=
      OnePoint.continuous_coe.comp Complex.continuous_ofReal
    haveI : BorelSpace Sph := ⟨rfl⟩
    exact hc.measurable
  have h := N15_3.measurableSet_mem_trace hr
  exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) h

/-- Restart at a positive constant time `sq`. A real point chosen from the past is almost surely
not on the lifted future. -/
theorem ae_restart_miss_realPt {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side)
    {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (Word.one s 0 m).left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin (Word.one s 0 m).right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    {h : Ω → HField}
    (hC : IsOptionalHullCoupling k (Word.one s 0 m).xL (Word.one s 0 m).xR (Word.one s 0 m).ρL
      (Word.one s 0 m).ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {sq : ℝ≥0} (hsq : 0 < sq)
    {x_post : Ω → ℝ}
    (hx : Measurable[(isStoppingTime_const (drivingFiltration P hX) sq).measurableSpace] x_post) :
    ∀ᵐ ω ∂P, x_post ω ≠ 0 →
      realPt (x_post ω) ∉ ((stageOfC (Word.one s 0 m) W VL VR ζ ω).liftedFuture sq).trace := by
  have hword := word_one_ready s hm
  have hleg : (Word.one s 0 m).legal := N23_1.legal_one_of_side (mem_insert _ _) hm
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨_, _, R, hR⟩ := N4_6RestartActual.restart_identified_with_history hk.1 hword.1 hC hX
    (fun _ => sq) (isStoppingTime_const (drivingFiltration P hX) sq)
  have hD : MeasurableSet {p : ℝ × (Curve × HField) | p.1 ≠ 0 → realPt p.1 ∉ p.2.1.trace} := by
    have e : {p : ℝ × (Curve × HField) | p.1 ≠ 0 → realPt p.1 ∉ p.2.1.trace} =
        {p | p.1 = 0} ∪ {p | realPt p.1 ∈ p.2.1.trace}ᶜ := by
      ext p
      simp only [mem_setOf_eq, mem_union, mem_compl_iff]
      exact ⟨fun h => (em (p.1 = 0)).imp id h, fun h hne => h.resolve_left hne⟩
    rw [e]
    exact (measurableSet_eq_fun measurable_fst measurable_const).union
      measurableSet_realPt_mem_trace_copy.compl
  have htest := N4_6Receiving.ae_receiving_tests (ι := PUnit) (S := ℝ)
    (m := fun _ => (isStoppingTime_const (drivingFiltration P hX) sq).measurableSpace)
    (fun _ => R) (fun _ => x_post) (fun _ => hx)
    (fun _ => {p | p.1 ≠ 0 → realPt p.1 ∉ p.2.1.trace}) (fun _ => hD)
  filter_upwards [htest, hR, N4_6RestartGen.ae_good_stageOfC hk.1 hC] with ω hω hRω hgood
  have hp := hgood.2.1
  have hcont : Continuous (StageLaw.driveOf (Word.one s 0 m) W VL VR ζ ω).W ∧
      ∀ s' i, Continuous ((StageLaw.driveOf (Word.one s 0 m) W VL VR ζ ω).V s' i) :=
    StageLaw.continuous_driveOf ω
  have hζ : ζ ω = ⊤ := N61_1.life_eq_top_of_path hleg
    (a := StageLaw.driveOf (Word.one s 0 m) W VL VR ζ ω) hp hcont.1 hcont.2
  have hlt : (sq : ℝ≥0∞) < ζ ω := by rw [hζ]; exact ENNReal.coe_lt_top
  obtain ⟨-, -, -, -, -, -, hRF, hRu, hRY⟩ := hRω hsq hlt
  have hready : ((stageOfC (Word.one s 0 m) W VL VR ζ ω).reword (Word.one s 0 m) sq).ready :=
    N15_1M.ready_reword_of_path (w := Word.one s 0 m)
      (a := stageOfC (Word.one s 0 m) W VL VR ζ ω) hp hlt
  have hleg_u : (R.u ω).legal := by
    rw [hRu]
    exact ⟨hready.1, fun s' r hr => reword_word_one_cum_gt_neg_two hm s _ sq s' r hr⟩
  have hfull : ∀ᵐ z ∂paired k (R.u ω),
      (x_post ω, z) ∈ {p : ℝ × (Curve × HField) | p.1 ≠ 0 → realPt p.1 ∉ p.2.1.trace} := by
    by_cases hx0 : x_post ω = 0
    · exact ae_of_all _ fun _ h => (h hx0).elim
    · have hray : ∃ side : Side, x_post ω ∈ side.ray := by
        rcases lt_or_gt_of_ne hx0 with hlt | hgt
        · refine ⟨.left, ?_⟩
          simp only [Side.ray, Side.sign, mem_setOf_eq]
          linarith
        · refine ⟨.right, ?_⟩
          simp only [Side.ray, Side.sign, mem_setOf_eq]
          linarith
      obtain ⟨side, hside⟩ := hray
      have hpolar := N5_3.ae_ordinary_word_polar hord hleg_u hside
      rw [← N15_6.paired_fst hk.1 hleg_u.1] at hpolar
      exact (ae_of_ae_map measurable_fst.aemeasurable hpolar).mono fun z hz _ => hz
  have := hω PUnit.unit hRF hleg_u.1 hfull
  simpa only [hRY] using this

end IGBlueprint.Lib.N27_4
