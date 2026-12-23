import IGBlueprint.Lib.N67_2FinShr
import IGBlueprint.Lib.N67_2FinSep

/-!
# Node 67.2: the points of the shore on the path to `u`

`shore_past`: a point of the shore on the path is visited before the cell of `u` is cut off, and then the chord has visited all points of the shore
between it and the root. `base`: these points have lifts in the lap next to the root.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (toH toD toH_toD toD_toH continuous_toH norm_toD_frontier)
open IGBlueprint.Lib.N51_1Fin.Tre (toH_inj trace_past)
open IGBlueprint.Lib.N36_2Fin (Past Sv isClosed_past past_mono)
open IGBlueprint.Lib.N57_2Fin (liftC lc wp)

variable {u : ℂ} {r : Radial} {c : Curve} {t τ : ℝ} {T : ℝ≥0} {σ : Side} {y y' : ℝ}

theorem real_front (y : ℝ) : realPt y ∈ frontier half := N47_2Fin.realPt_front y

namespace Cho

variable (h : Cho u r T c t)
include h

/-- A real point of the path is on the chord before the cut. -/
theorem real_past (hy : realPt y ∈ coverIn u '' (liftC r).trace) : realPt y ∈ Past c t := by
  have hnh : realPt y ∉ half := fun h' => N7_3Fin.realPt_not_half y h'
  have hP : (c.part 0 t).trace = Past c t := trace_past c h.tI'
  obtain ⟨x, hx, e⟩ := hy
  rcases lift_points h.whole h.gen hx with rfl | ⟨p, rfl⟩
  · exact absurd (by rw [← e, N56_9Fin.coverIn_zero]; exact ⟨u, h.mem, rfl⟩) hnh
  have e' : toH u (r.tip p) = realPt y := by
    rw [← e]
    show _ = diskToHalf u (coverDisk u _)
    rw [cover_prj u (N57_2Fin.wp_ne _), prj_lift h.gen h.start]; rfl
  rw [← hP]
  rcases le_or_gt p T with h1 | h1
  · rw [h.trace_eq]; exact ⟨_, ⟨p, ⟨zero_le, h1⟩, rfl⟩, e'⟩
  · refine N49_4Fin.Chd.front h.cut ?_
    rw [(N51_1Fin.Tre.atPoint_open).frontier_eq]
    refine ⟨?_, fun h2 => hnh (N51_1Fin.Tre.atPoint_sub h2).1⟩
    rw [← e', ← h.dom_cell]
    exact image_closure_subset_closure_image (continuous_toH h.mem) ⟨_, tip_cl h.whole h.gen h1.le, rfl⟩

/-- **The chord visits a shore outwards**: with a point it has visited all points between it and the root. -/
theorem shore_past (hy' : 0 < σ.sign * y') (hle : σ.sign * y' ≤ σ.sign * y) (hy : realPt y ∈ Past c t) : realPt y' ∈ Past c t := by
  by_contra hn
  have hss : σ.sign * y' ≠ σ.sign * y := fun e => hn (by
    have : y' = y := by cases σ <;> simp only [Side.sign] at e <;> linarith
    rw [this]; exact hy)
  have hlt := lt_of_le_of_ne hle hss
  have hpo := h.chd.pole_off h.tI.2
  have hcl : realPt y' ∈ closure half := frontier_subset_closure (real_front y')
  have hfr := h.chd.free h.tI hcl hn (h.chd.bd (real_front y'))
  have hC := N36_2Fin.exists_cell (isClosed_past c t) hcl hn
  have hC' := h.chd.cell h.tI.2
  have hM0 : realPt 0 ∈ Past c t := ⟨0, ⟨le_rfl, h.tI.1⟩, h.chd.start.trans N7_3Fin.realPt_zero.symm⟩
  have hcr := N17_2Window.continuous_run c
  have key : ∀ {a b : ℝ}, realPt a ∈ Past c t → realPt b ∈ Past c t → a < y' → y' < b → False := fun ha hb h2 h3 =>
    no_cross (S := insert (realPt y') (Sv (Past c t) pole)) (isClosed_past c t) (isPreconnected_Icc.image _ hcr.continuousOn)
      ((image_mono (Icc_subset_Icc_right h.tI.2.le)).trans h.chd.sub) hpo
      (hC'.conn.subset_closure (subset_insert _ _) (insert_subset (by rw [← hfr]; exact hC.mem_closure) subset_closure))
      (insert_subset hcl ((hC'.sub.trans sdiff_subset).trans subset_closure))
      (by rintro (h4 | h4)
          · exact real_pole _ h4.symm
          · exact N17_2Comp.pole_not_mem_half (hC'.sub h4).1)
      (closure_mono (subset_insert _ _) hC'.mem_closure)
      (disjoint_left.2 fun x hx hx' => by
        rcases hx with rfl | hx
        · exact hn hx'
        · exact (hC'.sub hx).2 hx')
      ha hb (mem_insert _ _) h2 h3
  cases σ <;> simp only [Side.sign] at hy' hlt
  · exact key hy hM0 (by linarith) (by linarith)
  · exact key hM0 hy (by linarith) (by linarith)

/-- **The visited points of the shore have lifts in the lap next to the root.** -/
theorem base (hin : (c.part 0 t).finish ∈ half) (hy : realPt y ∈ coverIn u '' (liftC r).trace) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) (h1 : 0 < σ.sign * sh u θ)
    (h2 : σ.sign * sh u θ ≤ σ.sign * y) : wp ((θ - 2 * u.arg : ℝ) : ℂ) ∈ (liftC r).trace := by
  obtain ⟨p, hp, e⟩ := h.shore_past h1 h2 (h.real_past hy)
  have hpt : p < t := hp.2.lt_of_ne fun e' => by
    have h3 : (c.part 0 t).finish = c.run t := N60_4Fin.part_finish c 0 t
    rw [h3, ← e', e] at hin
    exact N7_3Fin.realPt_not_half _ hin
  obtain ⟨s, hs, e1⟩ := h.past_time ⟨hp.1, hpt⟩
  obtain ⟨ε, -, hR⟩ := h.reach_of ⟨hp.1, hpt⟩ e1
  have h3 : realPt (sh u θ) ∈ Past c p := ⟨p, ⟨hp.1, le_rfl⟩, e⟩
  rw [e1, ← toH_cis hθ] at h3
  obtain ⟨z, ⟨q, hq, rfl⟩, e2⟩ := h3
  have e3 : r.tip q = cis θ := toH_inj h.mem e2
  rw [← real_lap h.whole h.gen h.mem h.start hR hq.2 hθ e3]
  exact lift_mem h.whole h.gen q

end Cho

end IGBlueprint.Lib.N67_2Fin
