import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap

/-! 27.1: an arc is fresh at a time whose point is not visited before. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem PastFresh {b : Passage} {t : ℝ} {z : ℂ} (ha : b.localArc t)
    (ht : Iic t ⊆ b.I) (hc : ContinuousOn b.pos (Iic t))
    (hb : Tendsto b.pos atBot (𝓝 z)) (hz : b.pos t ≠ z)
    (hn : ∀ u < t, b.pos u ≠ b.pos t) :
    b.fresh t := by

  refine ⟨ha, ⟨ht self_mem_Iic, self_mem_Iic⟩, fun N hN hcl => ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hd0 : 0 < dist z (b.pos t) := dist_pos.2 hz.symm
  obtain ⟨l, hlow⟩ := eventually_atBot.1
    (hb (Metric.closedBall_mem_nhds z (half_pos hd0)))
  have hsub : b.pos '' ((b.I ∩ Iic t) \ N) ⊆
      closedBall z (dist z (b.pos t) / 2) ∪ b.pos '' Icc l (t-δ) := by
    rintro _ ⟨u, ⟨⟨-, hut⟩, huN⟩, rfl⟩
    have h1 : u ≤ t - δ := by
      by_contra h
      refine huN (hball ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [not_le.1 h], by linarith [mem_Iic.1 hut]⟩
    rcases le_total u l with h2 | h2
    · exact Or.inl (hlow u h2)
    · exact Or.inr ⟨u, ⟨h2, h1⟩, rfl⟩
  have hcomp : IsCompact (b.pos '' Icc l (t-δ)) :=
    isCompact_Icc.image_of_continuousOn (hc.mono fun u hu => le_trans hu.2 (by linarith))
  rcases closure_minimal hsub (isClosed_closedBall.union hcomp.isClosed) hcl with h3 | ⟨u, hu, he⟩
  · rw [mem_closedBall, dist_comm] at h3
    linarith
  · exact hn u (lt_of_le_of_lt hu.2 (by linarith)) he

end IGBlueprint.Lib.N27_1
