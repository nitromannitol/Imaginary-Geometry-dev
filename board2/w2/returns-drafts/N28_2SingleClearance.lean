import IGBlueprint.Lib.N28_2SingleRational

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- At a single point of a stopped prefix a physical disk can be
chosen to avoid the entire stopped path outside any prescribed open
time neighborhood of that visit, including its infinite past. -/
theorem exists_single_visit_disk {e : PlaneRay} {T s d : ℝ}
    (hg : e.geometricTo T) (hsT : s ≤ T) (hd : 0 < d) (hne : e.η s ≠ 0)
    (hsingle : ∀ t ≤ T, e.η t = e.η s → t = s) :
    ∃ ε > 0, 0 ∉ closedBall (e.η s) ε ∧
      ∀ t ≤ T, t ∉ Ioo (s-d) (s+d) → e.η t ∉ closedBall (e.η s) ε := by
  let C := Ioo (s-d) (s+d)
  let R := ‖e.η s‖/2
  have hR : 0 < R := half_pos (norm_pos_iff.2 hne)
  obtain ⟨L,hL⟩ := eventually_atBot.1 (hg.1.eventually (ball_mem_nhds (0 : ℂ) hR))
  let K := Icc L T ∩ Cᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  have hC : IsClosed (e.η '' K) := (hK.image_of_continuousOn
    (hg.2.2.1.mono fun _ hx => hx.1.2)).isClosed
  have hs : e.η s ∉ e.η '' K := by
    rintro ⟨x,hx,he⟩
    have hxs := hsingle x hx.1.2 he
    exact hx.2 (by rw [hxs]; exact ⟨by linarith,by linarith⟩)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (hC.isOpen_compl.mem_nhds hs)
  let r := min (ε/2) (R/2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hR)
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hrR : r < R := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨r,hr,?_,?_⟩
  · intro h0
    rw [mem_closedBall,dist_zero_left] at h0
    dsimp [R] at hrR
    linarith
  · intro t ht htC htr
    by_cases htL : L ≤ t
    · have hts : e.η t ∈ e.η '' K := ⟨t,⟨⟨htL,ht⟩,htC⟩,rfl⟩
      exact (hball (mem_ball.2 ((mem_closedBall.1 htr).trans_lt hrε))) hts
    · have hsmall := hL t (lt_of_not_ge htL).le
      have hbound := dist_triangle (e.η s) (e.η t) 0
      rw [dist_zero_right,dist_zero_right,dist_comm (e.η s) (e.η t)] at hbound
      rw [mem_ball,dist_zero_right] at hsmall
      have hh := mem_closedBall.1 htr
      dsimp [R] at hrR hsmall
      linarith

end IGBlueprint.Lib.N28_2
