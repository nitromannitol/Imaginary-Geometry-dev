import IGBlueprint.Lib.N27_4LocalRecMeas

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem incoming_exit {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p}
    {u t d : ℝ} (hu : localRec_tRec Ψ j w = u) (hut : u ≤ t) (htd : t < d) (hd : d < 1)
    (hc : ContinuousOn (fun v => value ((Ψ w).2.run v)) (Icc 0 1))
    (hi : ∀ v ∈ Icc u d, dist (value ((Ψ w).2.run v)) j.D.center < (j.D.rad : ℝ))
    (hm : ∀ v ∈ Icc u d, ‖localRec_invExt Ψ j w (value ((Ψ w).2.run v))‖ ≤ 1/2)
    (ho : (j.D.rad : ℝ) < dist (value ((Ψ w).2.run 1)) j.D.center) :
    t < localRec_tFin Ψ j w ∧ localRec_tFin Ψ j w < 1 := by
  have hdist : ContinuousOn (fun v => dist (value ((Ψ w).2.run v)) j.D.center) (Icc 0 1) :=
    continuous_dist.comp_continuousOn (hc.prodMk continuousOn_const)
  have hq0 : (0 : ℝ) ≤ (j.q_inc : ℝ) := j.hq_inc.1.le
  have hu0 : 0 ≤ u := by
    rw [← hu]
    refine le_csInf (insert_nonempty _ _) ?_
    rintro b (rfl | ⟨q, hq, rfl, -, -⟩)
    · exact zero_le_one
    · exact hq0.trans hq.le
  have hlow : d ≤ localRec_tFin Ψ j w := by
    refine le_csInf (insert_nonempty _ _) ?_
    rintro b (rfl | ⟨q_b, htq, rfl, hb1, hall⟩)
    · exact hd.le
    by_contra hlt
    obtain ⟨q, hq1, hq2, hq3⟩ := hall 1
    have hq : (q : ℝ) ∈ Icc u d := ⟨hu ▸ hq1, hq2.trans (not_le.mp hlt).le⟩
    rcases hq3 with h | h
    · have := hm q hq
      norm_num at h
      linarith
    · exact absurd (hi q hq) (not_lt.mpr h)
  refine ⟨htd.trans_le hlow, ?_⟩
  have hev : ∀ᶠ v in 𝓝[Icc (0 : ℝ) 1] 1, (j.D.rad : ℝ) < dist (value ((Ψ w).2.run v)) j.D.center :=
    (hdist 1 ⟨zero_le_one, le_rfl⟩).eventually (lt_mem_nhds ho)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max d (1 - ε) < 1 from max_lt hd (by linarith))
  have hdq : d < (q : ℝ) := (le_max_left _ _).trans_lt hq1
  have huq : u < (q : ℝ) := hut.trans_lt (htd.trans hdq)
  have hfar : (j.D.rad : ℝ) < dist (value ((Ψ w).2.run q)) j.D.center := by
    refine hsub ⟨?_, hu0.trans huq.le, hq2.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := (le_max_right d (1 - ε)).trans_lt hq1
    constructor <;> linarith
  refine lt_of_le_of_lt (csInf_le ?_ (mem_insert_of_mem _ ?_)) hq2
  · refine ⟨min 1 (localRec_tRec Ψ j w), ?_⟩
    rintro b (rfl | ⟨q_b, htq, rfl, -, -⟩)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans htq.le
  · exact ⟨q, hu.symm ▸ huq, rfl, hq2, fun m => ⟨q, hu.symm ▸ huq.le, le_rfl, Or.inr hfar.le⟩⟩

end IGBlueprint.Lib.N27_4
