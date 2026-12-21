import IGBlueprint.Lib.N28_2OrdinaryVisits

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Every nondegenerate open subinterval of an ordinary stopped ray
contains a rational time whose point is visited only once in the entire
prefix. The infinitely early history is separated using the seed limit. -/
theorem exists_rational_single_visit {e : PlaneRay} {T a b : ℝ}
    (hg : e.geometricTo T) (ho : e.ordinaryTo T) (hab : a < b) (hbT : b ≤ T) :
    ∃ q : ℚ, (q : ℝ) ∈ Ioo a b ∧
      ∀ t ≤ T, e.η t = e.η q → t = q := by
  have hc : ContinuousOn (fun x => ‖e.η x‖) (Icc a b) :=
    (hg.2.2.1.mono (fun _ hx => hx.2.trans hbT)).norm
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hc
  have hpos : 0 < ‖e.η x‖ := norm_pos_iff.2 (ho.2.2 x (hx.2.trans hbT)).1
  obtain ⟨L,hL⟩ := eventually_atBot.1 (hg.1.eventually (Metric.ball_mem_nhds (0 : ℂ) hpos))
  let A := min (a-1) L
  obtain ⟨hOpen,hDense⟩ := dense_single_visits_of_ordinary (L := A) hg ho
  let S := Ioo a b ∩ {s | ¬ (s ∈ Icc A T ∧ ∃ t ∈ Icc A T, s ≠ t ∧ e.η s = e.η t)}
  have hS : IsOpen S := isOpen_Ioo.inter hOpen
  obtain ⟨y,hy⟩ := hDense.inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.2 hab)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hS y hy
  obtain ⟨q,hqy,hqε⟩ := exists_rat_btwn (show y < y+ε by linarith)
  have hq : (q : ℝ) ∈ S := hball (by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.2 hqy)]
    linarith)
  have hqk : (q : ℝ) ∈ Icc A T :=
    ⟨(min_le_left _ _).trans (by linarith [hq.1.1]),hq.1.2.le.trans hbT⟩
  have hqn : ‖e.η x‖ ≤ ‖e.η q‖ := (isMinOn_iff.1 hmin) _ ⟨hq.1.1.le,hq.1.2.le⟩
  refine ⟨q,hq.1,fun t ht he => ?_⟩
  by_cases htA : A ≤ t
  · by_contra hne
    exact hq.2 ⟨hqk,t,⟨htA,ht⟩,hne.symm,he.symm⟩
  · have htL : t ≤ L := (lt_of_not_ge htA).le.trans (min_le_right _ _)
    have htball := hL t htL
    rw [Metric.mem_ball,dist_zero_right,he] at htball
    exact False.elim ((not_lt_of_ge hqn) htball)

end IGBlueprint.Lib.N28_2
