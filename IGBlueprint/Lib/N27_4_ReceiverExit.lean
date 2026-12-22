import IGBlueprint.Lib.N27_4LocalRecMeas

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem receiver_exit {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p}
    {s d : ℝ} (hs : localRec_sRec Ψ j w = s) (hsd : s < d) (hd : d < 1)
    (hc : ContinuousOn (fun v => value ((Ψ w).1.run v)) (Icc 0 1))
    (hi : ∀ v ∈ Icc s d, dist (value ((Ψ w).1.run v)) j.D.center < (j.D.rad : ℝ))
    (ho : (j.D.rad : ℝ) < dist (value ((Ψ w).1.run 1)) j.D.center) :
    d ≤ localRec_uEx Ψ j w ∧ localRec_uEx Ψ j w < 1 := by
  have hdist : ContinuousOn (fun v => dist (value ((Ψ w).1.run v)) j.D.center) (Icc 0 1) :=
    continuous_dist.comp_continuousOn (hc.prodMk continuousOn_const)
  have hd0 : 0 < d := by
    by_contra h0
    have h0' : s < 0 := hsd.trans_le (not_lt.mp h0)
    have : 0 ≤ localRec_sRec Ψ j w := by
      refine le_csInf (insert_nonempty _ _) ?_
      rintro b (rfl | ⟨q, hq0, rfl, -, -⟩)
      · exact zero_le_one
      · exact hq0.le
    rw [hs] at this
    linarith
  constructor
  · refine le_csInf (insert_nonempty _ _) ?_
    rintro b (rfl | ⟨q_b, hsq, rfl, hb1, q, hsq', hqb, hfar⟩)
    · exact hd.le
    by_contra hlt
    exact absurd (hi q ⟨hs ▸ hsq', hqb.trans (not_le.mp hlt).le⟩) (not_lt.mpr hfar)
  · have hev : ∀ᶠ v in 𝓝[Icc (0 : ℝ) 1] 1, (j.D.rad : ℝ) < dist (value ((Ψ w).1.run v)) j.D.center :=
      (hdist 1 ⟨zero_le_one, le_rfl⟩).eventually (lt_mem_nhds ho)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max d (1 - ε) < 1 from max_lt hd (by linarith))
    have hdq : d < (q : ℝ) := (le_max_left _ _).trans_lt hq1
    have hfar : (j.D.rad : ℝ) < dist (value ((Ψ w).1.run q)) j.D.center := by
      refine hsub ⟨?_, (hd0.trans hdq).le, hq2.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := (le_max_right d (1 - ε)).trans_lt hq1
      constructor <;> linarith
    have hsq : s < (q : ℝ) := hsd.trans hdq
    refine lt_of_le_of_lt (csInf_le ?_ (mem_insert_of_mem _ ?_)) hq2
    · refine ⟨min 1 (localRec_sRec Ψ j w), ?_⟩
      rintro b (rfl | ⟨q_b, hsq', rfl, -, -⟩)
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans hsq'.le
    · exact ⟨q, hs.symm ▸ hsq, rfl, hq2, q, hs.symm ▸ hsq.le, le_rfl, hfar.le⟩

end IGBlueprint.Lib.N27_4
