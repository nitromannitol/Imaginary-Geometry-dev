import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N1_2Clock
import IGBlueprint.Lib.N1_2Axis

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem record_times {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p}
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (j.q_inc : ℝ) 1)
    (ha : (Ψ w).1.Simple) (he : (Ψ w).1.run s = (Ψ w).2.run t)
    (hgap : ∀ u ∈ Ico (j.q_inc : ℝ) t, (Ψ w).2.run u ∉ (Ψ w).1.run '' Icc 0 1) :
    localRec_tRec Ψ j w = t ∧ localRec_sRec Ψ j w = s := by
  have hca := N17_2Window.continuous_run (Ψ w).1
  have hcb := N17_2Window.continuous_run (Ψ w).2
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have htrec : localRec_tRec Ψ j w = t := by
    unfold localRec_tRec
    refine le_antisymm ?_ (le_csInf ⟨1, mem_insert _ _⟩ ?_)
    · by_contra hcon
      push_neg at hcon
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_min ht.2 hcon)
      have hbm := hb2.trans_le (min_le_right _ _)
      refine not_le.2 hbm (csInf_le ⟨(j.q_inc : ℝ), ?_⟩ (mem_insert_of_mem _ ?_))
      · rintro x (rfl | ⟨q, hq, rfl, -, -⟩)
        · exact (ht.1.trans ht.2).le
        · exact hq.le
      refine ⟨b, ht.1.trans hb1, rfl, hb2.trans_le (min_le_left _ _), fun m => ?_⟩
      have hev := eventually_localRec_distA_lt Ψ (w := w) (t := t) (s := s)
        (ε := 1 / ((m : ℝ) + 1)) hsI he.symm (by positivity)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (hev.and (Ioo_mem_nhds ht.1 hb1))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - ε < t by linarith)
      have hq3 := hball q (by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact ⟨q, hq3.2.1.le, hq3.2.2.le, hq3.1⟩
    · rintro x (rfl | ⟨qb, hqb, rfl, hqb1, hm⟩)
      · exact ht.2.le
      by_contra hcon
      push_neg at hcon
      let F : ℝ × ℝ → ℝ := fun z => IGBlueprint.sdist ((Ψ w).2.run z.1) ((Ψ w).1.run z.2)
      have hF : Continuous F :=
        continuous_sdist_comp (hcb.comp continuous_fst) (hca.comp continuous_snd)
      have hK : IsCompact (Icc (j.q_inc : ℝ) (qb : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn
        ⟨((j.q_inc : ℝ), (0 : ℝ)), ⟨le_rfl, hqb.le⟩, le_rfl, zero_le_one⟩ hF.continuousOn
      have hpos : 0 < F z := by
        refine lt_of_le_of_ne (N1_2.sdist_nonneg _ _) (fun h0 => ?_)
        have heq := N1_2.eq_of_sdist_eq_zero h0.symm
        exact hgap z.1 ⟨hz.1.1, hz.1.2.trans_lt hcon⟩ ⟨z.2, hz.2, heq.symm⟩
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hpos
      obtain ⟨q, hq1, hq2, hq3⟩ := hm m
      obtain ⟨r, hr0, hr1, hr⟩ := exists_of_localRec_distA_lt Ψ hq3
      have := hmin (show ((q : ℝ), (r : ℝ)) ∈ Icc (j.q_inc : ℝ) (qb : ℝ) ×ˢ Icc (0 : ℝ) 1
        from ⟨⟨hq1, hq2⟩, hr0, hr1⟩)
      exact absurd ((this.trans_lt hr).trans hm') (lt_irrefl _)
  refine ⟨htrec, ?_⟩
  unfold localRec_sRec
  rw [htrec]
  refine le_antisymm ?_ (le_csInf ⟨1, mem_insert _ _⟩ ?_)
  · by_contra hcon
    push_neg at hcon
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_min hs.2 hcon)
    have hbm := hb2.trans_le (min_le_right _ _)
    refine not_le.2 hbm (csInf_le ⟨(0 : ℝ), ?_⟩ (mem_insert_of_mem _ ?_))
    · rintro x (rfl | ⟨q, hq, rfl, -, -⟩)
      · exact zero_le_one
      · exact hq.le
    refine ⟨b, hs.1.trans hb1, rfl, hb2.trans_le (min_le_left _ _), fun m => ?_⟩
    have h1 : Continuous fun v : ℝ => IGBlueprint.sdist ((Ψ w).1.run v) ((Ψ w).2.run t) :=
      continuous_sdist_comp hca continuous_const
    have h2 : IGBlueprint.sdist ((Ψ w).1.run s) ((Ψ w).2.run t) < 1 / ((m : ℝ) + 1) := by
      rw [he, N1_2.sdist_self]; positivity
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((h1.continuousAt.eventually_lt_const h2).and (Ioo_mem_nhds hs.1 hb1))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s - ε < s by linarith)
    have hq3 := hball q (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨q, hq3.2.1.le, hq3.2.2.le, hq3.1⟩
  · rintro x (rfl | ⟨qb, hqb, rfl, hqb1, hm⟩)
    · exact hs.2.le
    by_contra hcon
    push_neg at hcon
    let F : ℝ → ℝ := fun v => IGBlueprint.sdist ((Ψ w).1.run v) ((Ψ w).2.run t)
    have hF : Continuous F := continuous_sdist_comp hca continuous_const
    obtain ⟨z, hz, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (qb : ℝ))).exists_isMinOn
      ⟨0, le_rfl, hqb.le⟩ hF.continuousOn
    have hpos : 0 < F z := by
      refine lt_of_le_of_ne (N1_2.sdist_nonneg _ _) (fun h0 => ?_)
      have heq := N1_2.eq_of_sdist_eq_zero h0.symm
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans hqb1.le⟩
      have := ha hzI hsI (heq.trans he.symm)
      exact absurd (this ▸ hz.2 : s ≤ (qb : ℝ)) (not_le.2 hcon)
    obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hpos
    obtain ⟨q, hq1, hq2, hq3⟩ := hm m
    have := hmin (show (q : ℝ) ∈ Icc (0 : ℝ) (qb : ℝ) from ⟨hq1, hq2⟩)
    exact absurd ((this.trans_lt hq3).trans hm') (lt_irrefl _)

end IGBlueprint.Lib.N27_4
