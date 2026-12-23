import IGBlueprint.Lib.N62_8FinSt
import IGBlueprint.Lib.N51_3FinMea

/-!
# Node 66.1, the cells: samples which leave the line at once

`exists_leave`: a carrier of samples whose path is in the open half-plane at arbitrarily small times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)

/-- The curve is in the open half-plane in each interval of times. -/
def Lvs : Set Curve := {c | ∀ p q : ℚ, 0 ≤ (p : ℝ) → (p : ℝ) < q → (q : ℝ) < 1 → ∃ r : ℚ, (p : ℝ) < r ∧ (r : ℝ) < q ∧ c.run r ∈ half}

theorem meas_lvs : MeasurableSet Lvs := by
  have h1 : ∀ r : ℚ, MeasurableSet {c : Curve | c.run r ∈ half} := fun r =>
    N17_2Far.isOpen_half.measurableSet.preimage (N51_3Fin.meas_run measurable_id measurable_const)
  have e : Lvs = ⋂ (p : ℚ) (q : ℚ) (_ : 0 ≤ (p : ℝ)) (_ : (p : ℝ) < q) (_ : (q : ℝ) < 1), ⋃ (r : ℚ) (_ : (p : ℝ) < r) (_ : (r : ℝ) < q), {c : Curve | c.run r ∈ half} := by
    ext c; simp only [Lvs, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
  rw [e]
  exact .iInter fun p => .iInter fun q => .iInter fun _ => .iInter fun _ => .iInter fun _ => .iUnion fun r => .iUnion fun _ => .iUnion fun _ => h1 r

theorem exists_leave {k : ℝ} (hk : flowing k) : ∃ C : Set Sample, Carrier k C ∧ ∀ p ∈ C, ∀ t : ℝ, 0 < t → ∃ v ∈ Ioo 0 t, v < 1 ∧ p.2.1.run v ∈ half := by
  obtain ⟨S, hS, -⟩ := N62_8Fin.exists_read_carrier hk.1
  obtain ⟨E, -, hE, hG⟩ := N62_8Fin.stageStepD hk S hS
  refine ⟨S ∩ {p | p.2.1 ∈ Lvs}, ⟨hS.1.inter (meas_lvs.preimage (measurable_fst.comp measurable_snd)), fun p hp => hS.2.1 p hp.1, fun w hw => ?_⟩, ?_⟩
  · refine (hS.2.2 w hw).and ?_
    unfold paired
    refine (ae_map_iff (p := fun x : Curve × HField => x.1 ∈ Lvs) (N4_1.aemeasurable_pathPair hk.1 hw.1) (meas_lvs.preimage measurable_fst)).2 ?_
    filter_upwards [hE w hw] with a ha p q hp hpq hq
    have hg := hG _ ha
    obtain ⟨r, hr, hrh⟩ := hg.leaves p q hp hpq hq
    have h1 := (N17_2Window.continuous_run a.1.path).continuousAt.preimage_mem_nhds (N17_2Far.isOpen_half.mem_nhds hrh)
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 (Ioo_mem_nhds hr.1 hr.2))
    obtain ⟨r', h3, h4⟩ := exists_rat_btwn (show r - δ < r by linarith)
    have h5 := h2 (show (r' : ℝ) ∈ Metric.ball r δ by rw [Real.ball_eq_Ioo]; exact ⟨h3, by linarith⟩)
    exact ⟨r', h5.2.1, h5.2.2, h5.1⟩
  · rintro p ⟨-, hp⟩ t ht
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (0 : ℝ) < min t 1 from lt_min ht one_pos)
    obtain ⟨r, h3, h4, h5⟩ := hp 0 q (by simp) (by simpa using h1) (h2.trans_le (min_le_right _ _))
    exact ⟨r, ⟨by simpa using h3, h4.trans (h2.trans_le (min_le_left _ _))⟩, h4.trans (h2.trans_le (min_le_right _ _)), h5⟩

end IGBlueprint.Lib.N66_1Fin
