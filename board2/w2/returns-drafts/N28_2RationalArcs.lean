import IGBlueprint.Lib.N28_2OverlapInterior

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Disjoint rational closed time intervals can be chosen around two
ordered times inside any prescribed local neighborhoods. -/
theorem separated_rational_intervals {x y : ℝ} (hxy : x < y)
    {N M : Set ℝ} (hN : N ∈ 𝓝 x) (hM : M ∈ 𝓝 y) :
    ∃ a b c d : ℚ, x ∈ Icc (a : ℝ) b ∧ y ∈ Icc (c : ℝ) d ∧
      (b : ℝ) < c ∧ Icc (a : ℝ) b ⊆ N ∧ Icc (c : ℝ) d ⊆ M := by
  obtain ⟨ε,hε,hballN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨δ,hδ,hballM⟩ := Metric.mem_nhds_iff.1 hM
  obtain ⟨a,ha,hax⟩ := exists_rat_btwn (show x-ε < x by linarith)
  obtain ⟨b,hxb,hb⟩ := exists_rat_btwn (lt_min (show x < x+ε by linarith)
    (show x < (x+y)/2 by linarith))
  obtain ⟨c,hc,hcy⟩ := exists_rat_btwn (max_lt (show y-δ < y by linarith)
    (show (x+y)/2 < y by linarith))
  obtain ⟨d,hyd,hd⟩ := exists_rat_btwn (show y < y+δ by linarith)
  refine ⟨a,b,c,d,⟨hax.le,hxb.le⟩,⟨hcy.le,hyd.le⟩,
    ((lt_min_iff.1 hb).2).trans ((max_lt_iff.1 hc).2),?_,?_⟩
  · intro z hz
    apply hballN
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hz.1],by linarith [hz.2,(lt_min_iff.1 hb).1]⟩
  · intro z hz
    apply hballM
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hz.1,(max_lt_iff.1 hc).1],by linarith [hz.2]⟩

end IGBlueprint.Lib.N28_2
