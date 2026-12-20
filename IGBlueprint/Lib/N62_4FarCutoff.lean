import IGBlueprint.Lib.N62_4HeldProbe
import IGBlueprint.Lib.N62_4GoodTerminal
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N6_3Nest

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
namespace IGBlueprint.Lib.N62_4

/-- A single finite radius excludes all original force marks on either bank. -/
theorem exists_marks_cutoff (w : Word) : ∃ R : ℝ,0<R ∧ ∀ y : ℝ,R < |y| → y∉w.marks ∧ ∀ s,Far w s y := by
  obtain ⟨R,hR⟩ := (N7_1H.finite_marks w).isBounded.subset_closedBall (0:ℝ)
  refine ⟨max R 1,zero_lt_one.trans_le (le_max_right _ _),fun y hy=>⟨?_,?_⟩⟩
  · intro h
    exact hy.not_ge ((by simpa [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hR h : |y|≤R).trans (le_max_left _ _))
  · intro s i
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i<(w.atSide s).length
    · rw [List.getElem?_eq_getElem hi]
      simp only [Option.getD_some]
      have hm : ((w.atSide s)[i]).1∈w.marks := by
        cases s
        · exact Or.inr (Or.inl ⟨⟨i,hi⟩,rfl⟩)
        · exact Or.inr (Or.inr ⟨⟨i,hi⟩,rfl⟩)
      have h := hR hm
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans hy.le)
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
      simp

/-- A terminal holder has a clock after which its whole trace is beyond
any prescribed finite radius, and all earlier finite points are bounded. -/
theorem exists_far_tail_clock {c : Curve} (hc : N4_5I.Good c) (R : ℝ) :
    ∃ T∈Ioo (0:ℝ) 1,∃ M : ℝ,(∀ r∈Icc 0 T,‖value (c.run r)‖≤M) ∧
      ∀ r∈Ico T 1,R<‖value (c.run r)‖ := by
  let K := pt '' closedBall (0:ℂ) R
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) R).image OnePoint.continuous_coe
  have hp : pole∉K := by rintro ⟨z,hz,he⟩; exact OnePoint.coe_ne_infty z he
  have h0 : c.run 1=pole := hc.2.2.1
  have hn : ∀ᶠ r in 𝓝 (1:ℝ),c.run r∉K := by
    have h := (N17_2Window.continuous_run c).continuousAt (x:= (1:ℝ)) |>.tendsto
    rw [h0] at h
    exact h (hK.isClosed.isOpen_compl.mem_nhds hp)
  obtain ⟨ε,hε,hεK⟩ := Metric.eventually_nhds_iff.1 hn
  let T := max (1/2:ℝ) (1-ε/2)
  have hT0 : 0<T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hT1 : T<1 := max_lt (by norm_num) (by linarith)
  have hfin (r : ℝ) (hr : r∈Ico (0:ℝ) 1) : c.run r≠pole := by
    intro he
    exact hr.2.ne (hc.1 ⟨hr.1,hr.2.le⟩ unitInterval.one_mem (he.trans h0.symm))
  have hcont : ContinuousOn (value ∘ c.run) (Icc 0 T) := by
    have hv : ContinuousOn value {z : Sph | z≠pole} := fun z hz=>(N4_5.continuousAt_value hz).continuousWithinAt
    exact hv.comp (N17_2Window.continuous_run c).continuousOn (fun r hr=>hfin r ⟨hr.1,hr.2.trans_lt hT1⟩)
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall (0:ℂ)
  refine ⟨T,⟨hT0,hT1⟩,M,fun r hr=>?_,fun r hr=>?_⟩
  · have h := hM (mem_image_of_mem (value ∘ c.run) hr)
    simpa [mem_closedBall,dist_zero_right,Function.comp_def] using h
  · have hdist : dist r 1<ε := by
      rw [Real.dist_eq,abs_of_nonpos (by linarith [hr.2])]
      have h := (le_max_right (1/2:ℝ) (1-ε/2)).trans hr.1
      linarith
    have hnot := hεK hdist
    have hnp := hfin r ⟨hT0.le.trans hr.1,hr.2⟩
    have hpt : pt (value (c.run r))=c.run r := by
      exact N4_5.pt_value' hnp
    by_contra! hR
    exact hnot ⟨_,by simpa [mem_closedBall,dist_zero_right] using hR,hpt⟩

end IGBlueprint.Lib.N62_4
