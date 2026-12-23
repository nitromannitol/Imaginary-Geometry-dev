import IGBlueprint.Lib.N65_1FinStp
import IGBlueprint.Lib.N65_4FinPTrk
import IGBlueprint.Lib.N60_4FinRnd
import IGBlueprint.Lib.N47_3FinExi
import IGBlueprint.Lib.N47_3FinCon

/-!
# Node 65.1: the first line of the front (`fitStep`)

At a tip in the open half-plane the line of every turn of the plan runs, by the invariant of node 42.1. The front is the result of the held turn; its first
piece is this line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf Slit)
open IGBlueprint.Lib.N59_1Fin (ev)

/-- **`FitStep`.** -/
theorem fitStep : FitStep := by
  intro h35 h47 K w u hK hw hu
  have hK4 : 4 < K := hK.1
  have hk := N47_2Fin.dual_flowing hK4
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae h47 hK hw hu
  obtain ⟨C, -, hC, -⟩ := N47_3Fin.exists_samples hk
  obtain ⟨E, hE, hf, hT⟩ := N59_1Fin.exists_tested hk hC
  have hV : ∀ s : Side, BoundaryPlan.valid [ev s] := fun s => N47_2Fin.side_valid s
  have hVa : ∀ s : Side, ∀ i ∈ [ev s], |i.θ| ≤ π / 2 := fun s i hi => by rw [List.mem_singleton.1 hi]; exact N47_2Fin.abs_θ s
  have hpt : ∀ᵐ g ∂w.field K, ∀ c ∈ radialComparisons K w u, ∀ s : Side,
      St (dual K) ((c.profile K w).moved c.x) (c.plan ++ N47_2Fin.tipPlan) (c.slit K w g) ∧
      ((c.slit K w g).state.done = false → Path (dual K) ((c.slit K w g).stepMean (dual K)) [ev s] (c.slit K w g).state.h) ∧
      (c.available K w g → (∀ z : N47_3Fin.HP, pt (N47_3Fin.mv (c.slit K w g).log z) = (c.slit K w g).state.chart (pt z)) ∧
        ∀ n, N59_1Fin.LaunchE (dual K) E [ev s] (runOf (dual K) [ev s] (c.slit K w g) n)) := by
    refine (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => ?_
    filter_upwards [N47_2Fin.slit_ae hK4 hw (hfam.2.1 c hc) (N47_2Fin.slit_state hK4 hw (hfam.2.1 c hc)),
      N47_2Fin.slit_ae hK4 hw (hfam.2.1 c hc) (N47_2Fin.slit_path hK4 hw (hfam.2.1 c hc) s),
      N47_3Fin.cand_path hK4 hw (hfam.2.1 c hc) (hV s) (hVa s), N59_1Fin.walk_launchE hK4 hw (hfam.2.1 c hc) s hE hf] with g h3 h4 h5 h6
    exact ⟨h3, h4, fun ha => ⟨(h5.2 ha).2.1, h6 ha⟩⟩
  filter_upwards [N60_4Fin.good_ae h35 h47 hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _)), hpt] with g h1 h2
  intro d c hc hbf
  obtain ⟨t, ht, hrep⟩ := hbf
  have hL : N60_3Fin.Late d c t := h1.2 c (Or.inr hc) t ht hrep
  have ha : c.available K w g := hrep.1
  obtain ⟨h3, h4, h5⟩ := h2 c hc (Fusion.side d)
  obtain ⟨hlog, hlE⟩ := h5 ha
  have hl := N47_2Fin.live_of_available (K := K) (w := w) h3 ha
  have hP := h4 hl
  set s := Fusion.side d with hs
  have hfit : N42_1Fin.Fit (dual K) ((c.profile K w).moved c.x) [ev s] (c.slit K w g).state.chart (c.slit K w g).state.past (c.slit K w g).state.w
      (c.slit K w g).state.last := N47_2Fin.fit_mono (h3.live hl).1 fun i hi => by
    rw [List.mem_singleton.1 hi]; exact List.mem_append_right _ (N47_2Fin.side_mem s)
  have hr : (ini d c).state.runs (dual K) (ev s).θ := ⟨rfl, N47_3Fin.ready_tip hk hfit hL.slit.tip (List.mem_singleton.2 rfl)⟩
  have hg : N42_1Fin.Good (dual K) ((ini d c).state.turn (dual K) (ev s).θ) ((ini d c).state.strand (dual K) (ev s).θ) := hP.launch 0 (ev s) rfl hr
  have hTs : N59_1Fin.Tested (dual K) C (strW d c) (str d c) (strF d c) := hT _ _ _ (hlE 0 (ev s) rfl hr)
  refine ⟨⟨t, hL⟩, hlog, hr, hg.ok, fun j hj hjl => ⟨(hTs.rat j hj hjl).1, (hTs.rat j hj hjl).2.2.1⟩, fun T hT => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := N61_4Fin.walk_done hk hP
  set N := Outward.count (dual K) ((c.slit K w g).stepMean (dual K)) [ev s] (c.slit K w g).state.h with hN
  change (runOf (dual K) [ev s] (c.slit K w g) N).state.past.finish = _ at a2
  have hN1 : 1 ≤ N := by
    by_contra h5
    have h6 : N = 0 := by omega
    rw [h6] at a2
    have h7 : (Curve.const (realPt 0)).finish = pole := a2
    exact OnePoint.coe_ne_infty _ ((finish_const (realPt 0)).symm.trans h7)
  have hne : ¬ (ini d c).ended [ev s] := by
    rintro (h5 | h5)
    · exact Bool.false_ne_true h5
    · exact absurd h5 (by show ¬ 1 ≤ 0; omega)
  have hs1 : Outward.atStage (dual K) ((c.slit K w g).stepMean (dual K)) [ev s] (c.slit K w g).state.h 1 = (ini d c).flow (dual K) (ev s) :=
    (atStage_succ 0).trans (step_flow hne rfl hr)
  have hT' : (T : ℝ≥0∞) ≤ ftime (ini d c) (dual K) (ev s) := le_min le_top hT.le
  have h5 := N47_3Fin.seg_flow hg hT'
  have h6 : ((str d c).segment T).Prefix (c.walks K w g s) :=
    StrongMarkov.prefix_trans h5 (hs1 ▸ N47_3Fin.run_pre hk hP hN1)
  refine N47_3Fin.pre_map h6 ?_
  have hcont : ContinuousOn (place d c) (closure half) := by
    show ContinuousOn (c.outward ∘ (c.slit K w g).state.chart) (closure half)
    rw [N59_1Fin.outward_eq hL.valid.1 hL.valid.2.1]
    exact (N5_2.continuous_translate _).comp_continuousOn hfit.geo.cont
  exact hcont.mono a3

end IGBlueprint.Lib.N65_1Fin
