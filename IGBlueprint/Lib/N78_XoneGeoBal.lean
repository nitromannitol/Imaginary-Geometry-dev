import IGBlueprint.Lib.N78_XoneFinPts
import IGBlueprint.Lib.N79_1RulFst
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N79_1TwoGraphs

/-!
# Later visits of the tip of the first curve: a rational ball around a later point

`exists_bal`: a curve from `0` passes the real point `z ≠ 0`, and `F` is a closed set without `z`. Then some rational
ball misses `F`, and the curve up to its first hit of the ball does not contain `z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_XoneFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin

/-- A small rational ball around a real point inside an open set. -/
theorem rat_ball {S : Set ℂ} (hS : IsOpen S) {z : ℝ} (hz : (z : ℂ) ∈ S) :
    ∃ d : ℚ × ℚ × ℚ, closedBall ((d.1 : ℂ) + (d.2.1 : ℂ) * Complex.I) (d.2.2 : ℝ) ⊆ S ∧
      (z : ℂ) ∈ ball ((d.1 : ℂ) + (d.2.1 : ℂ) * Complex.I) (d.2.2 : ℝ) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hS _ hz
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show z - ε / 4 < z + ε / 4 by linarith)
  have hd : dist (z : ℂ) ((q : ℂ) + ((0 : ℚ) : ℂ) * Complex.I) < ε / 4 := by
    have e : (z : ℂ) - ((q : ℂ) + ((0 : ℚ) : ℂ) * Complex.I) = ((z - q : ℝ) : ℂ) := by push_cast; ring
    rw [dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  refine ⟨(q, 0, r), fun w hw => hb ?_, mem_ball.2 (hd.trans hr1)⟩
  have h1 : dist w ((q : ℂ) + ((0 : ℚ) : ℂ) * Complex.I) ≤ (r : ℝ) := mem_closedBall.1 hw
  have h2 := dist_triangle_right w (z : ℂ) ((q : ℂ) + ((0 : ℚ) : ℂ) * Complex.I)
  exact mem_ball.2 (h2.trans_lt ((add_lt_add_of_le_of_lt (h1.trans hr2.le) hd).trans (by linarith)))

theorem exists_bal {c : Curve} (h0 : c.start = pt 0) {z : ℝ} (hz : z ≠ 0) (hc : realPt z ∈ c.trace) {F : Set Sph}
    (hF : IsClosed F) (hzF : realPt z ∉ F) :
    ∃ d : ℚ × ℚ × ℚ, realPt z ∉ (c.through (bal d)).trace ∧ (c.through (bal d)).finish ∈ c.trace ∧
      (c.through (bal d)).finish ∉ F := by
  have hS : IsOpen ({w : ℂ | pt w ∈ F}ᶜ ∩ {0}ᶜ) :=
    (hF.preimage OnePoint.continuous_coe).isOpen_compl.inter isOpen_compl_singleton
  obtain ⟨d, h1, h2⟩ := rat_ball hS (z := z) ⟨hzF, by simpa using hz⟩
  have hB : IsClosed (bal d) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  obtain ⟨t, ht, e⟩ := hc
  obtain ⟨m1, m2, m3⟩ := N79_1Graphs.firstTime_mem (c := c) hB ⟨t, ht, by rw [e]; exact ⟨_, ball_subset_closedBall h2, rfl⟩⟩
  set T := c.firstTime (bal d) with hT
  have hfin : (c.through (bal d)).finish = c.run T := N1_1J.part_finish _ _ _
  refine ⟨d, fun hm => ?_, hfin ▸ ⟨T, m1, rfl⟩, fun hm => ?_⟩
  · obtain ⟨s, hs, es⟩ := N37_3.trace_through_subset c _ hm
    have hs1 : s ∈ unitInterval := ⟨hs.1, hs.2.trans m1.2⟩
    have hsT : s = T := le_antisymm hs.2 (m3 s hs1 (by rw [es]; exact ⟨_, ball_subset_closedBall h2, rfl⟩))
    rw [hsT] at es
    have hT0 : 0 < T := lt_of_le_of_ne m1.1 fun h => by
      rw [← h] at es
      have h3 : pt 0 = pt (z : ℂ) := h0.symm.trans es
      exact hz (by simpa using (OnePoint.coe_injective h3).symm)
    have hO : IsOpen (pt '' ball ((d.1 : ℂ) + (d.2.1 : ℂ) * Complex.I) (d.2.2 : ℝ)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have h4 : ∀ᶠ x in 𝓝[<] T, c.run x ∈ pt '' ball ((d.1 : ℂ) + (d.2.1 : ℂ) * Complex.I) (d.2.2 : ℝ) :=
      ((N17_2Window.continuous_run c).continuousAt.eventually (hO.mem_nhds (by rw [es]; exact ⟨_, h2, rfl⟩))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨x, hx, hx1⟩ := (h4.and (Ioo_mem_nhdsLT hT0)).exists
    exact absurd (m3 x ⟨hx1.1.le, hx1.2.le.trans m1.2⟩ (image_mono ball_subset_closedBall hx)) (not_le.2 hx1.2)
  · rw [hfin] at hm
    obtain ⟨w, hw, ew⟩ := m2
    exact (h1 hw).1 (show pt w ∈ F by rw [show pt w = c.run T from ew]; exact hm)

end IGBlueprint.Lib.N78_XoneFin
