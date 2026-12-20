import IGBlueprint.Lib.N21_3CoherentLocal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib GapPath

theorem old_path_contract {e : PlaneRay} {s t : ℝ} (hst : s≤t)
    {g h : ℝ→ℝ}
    (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧ HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u)
    (hh : ∀ u∈Icc s t,h u+e.U u∈Ioo 0 fullTurn ∧ HasDerivWithinAt h (Real.cot ((h u+e.U u)/2)) (Icc s t) u) :
    Real.exp t*(h t-g t)^2≤Real.exp s*(h s-g s)^2 := by
  let F (u : ℝ) := Real.exp u*(h u-g u)^2
  have hgc : ContinuousOn g (Icc s t) := fun u hu=>(hg u hu).2.continuousWithinAt
  have hhc : ContinuousOn h (Icc s t) := fun u hu=>(hh u hu).2.continuousWithinAt
  have hF : ContinuousOn F (Icc s t) := Real.continuous_exp.continuousOn.mul ((hhc.sub hgc).pow 2)
  have hder (u : ℝ) (hu : u∈Ioo s t) : HasDerivAt F
      (Real.exp u*(h u-g u)^2+Real.exp u*(2*(h u-g u)*
        (Real.cot ((h u+e.U u)/2)-Real.cot ((g u+e.U u)/2)))) u := by
    have hdg := (hg u (Ioo_subset_Icc_self hu)).2.hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    have hdh := (hh u (Ioo_subset_Icc_self hu)).2.hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    have h' := (Real.hasDerivAt_exp u).mul ((hdh.sub hdg).pow 2)
    exact h'.congr_deriv (by simp only [Pi.sub_apply,Pi.pow_apply];norm_num <;> ring)
  have hle (u : ℝ) (hu : u∈Ioo s t) : deriv F u≤0 := by
    rw [(hder u hu).deriv]
    have h1 := (hg u (Ioo_subset_Icc_self hu)).1
    have h2 := (hh u (Ioo_subset_Icc_self hu)).1
    unfold fullTurn at h1 h2
    have hstrong :
        (h u-g u)^2+2*(h u-g u)*(Real.cot ((h u+e.U u)/2)-Real.cot ((g u+e.U u)/2))≤0 := by
      rcases le_total (g u) (h u) with hgh|hhg
      · have hcot := cot_half_add_le h1 h2 (add_le_add_left hgh _)
        have hm : 0≤h u-g u := sub_nonneg.2 hgh
        have hd : Real.cot ((h u+e.U u)/2)-Real.cot ((g u+e.U u)/2)≤ -(h u-g u)/2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hd hm]
      · have hcot := cot_half_add_le h2 h1 (add_le_add_left hhg _)
        have hm : 0≤g u-h u := sub_nonneg.2 hhg
        have hd : Real.cot ((g u+e.U u)/2)-Real.cot ((h u+e.U u)/2)≤ -(g u-h u)/2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hd hm]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg u) hstrong]
  have ha : AntitoneOn F (Icc s t) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hF
    (fun u hu=>by rw [interior_Icc] at hu;exact (hder u hu).differentiableAt.differentiableWithinAt)
    (fun u hu=>by rw [interior_Icc] at hu;exact hle u hu)
  exact ha ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst

theorem old_path_order {e : PlaneRay} {s t : ℝ} (hst : s≤t)
    {g h : ℝ→ℝ}
    (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧ HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u)
    (hh : ∀ u∈Icc s t,h u+e.U u∈Ioo 0 fullTurn ∧ HasDerivWithinAt h (Real.cot ((h u+e.U u)/2)) (Icc s t) u)
    (ht : g t<h t) : g s<h s := by
  by_contra hle
  push_neg at hle
  have hgc : ContinuousOn g (Icc s t) := fun u hu=>(hg u hu).2.continuousWithinAt
  have hhc : ContinuousOn h (Icc s t) := fun u hu=>(hh u hu).2.continuousWithinAt
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hst (hgc.sub hhc) (show (0:ℝ)∈Icc (g t-h t) (g s-h s) by
    exact ⟨by linarith,by linarith⟩)
  have hsub : Icc r t⊆Icc s t := Icc_subset_Icc_left hr.1
  have hg' (u : ℝ) (hu : u∈Icc r t) : g u+e.U u∈Ioo 0 fullTurn ∧ HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc r t) u := ⟨(hg u (hsub hu)).1,(hg u (hsub hu)).2.mono hsub⟩
  have hh' (u : ℝ) (hu : u∈Icc r t) : h u+e.U u∈Ioo 0 fullTurn ∧ HasDerivWithinAt h (Real.cot ((h u+e.U u)/2)) (Icc r t) u := ⟨(hh u (hsub hu)).1,(hh u (hsub hu)).2.mono hsub⟩
  have hbound := old_path_contract hr.2 hg' hh'
  change g r-h r=0 at he
  have he' : h r-g r=0 := by linarith
  rw [he',zero_pow (by norm_num),mul_zero] at hbound
  exact (not_le.2 (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.2 ht.ne.symm)))) hbound

end IGBlueprint.Lib.N21_3
