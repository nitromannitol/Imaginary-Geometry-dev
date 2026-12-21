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

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib GapPath

theorem old_path_margin {e : PlaneRay} (hU : Continuous e.U) {s t : ℝ} (hst : s≤t)
    {g : ℝ→ℝ} (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u) :
    ∃ ε>0,∀ u∈Icc s t,g u+e.U u∈Icc ε (2*π-ε) := by
  let f (u : ℝ) := min (g u+e.U u) (2*π-(g u+e.U u))
  have hgc : ContinuousOn g (Icc s t) := fun u hu=>(hg u hu).2.continuousWithinAt
  have hc : ContinuousOn (fun u=>g u+e.U u) (Icc s t) := hgc.add hU.continuousOn
  have hfc : ContinuousOn f (Icc s t) := ContinuousOn.min hc (continuousOn_const.sub hc)
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst) hfc
  have hpos : 0<f z := lt_min (hg z hz).1.1 (by have h := (hg z hz).1.2;unfold fullTurn at h;linarith)
  refine ⟨f z,hpos,fun u hu=>?_⟩
  have h := hm hu
  unfold f at h
  have h1 := h.trans (min_le_left (g u+e.U u) (2*π-(g u+e.U u)))
  have h2 := h.trans (min_le_right (g u+e.U u) (2*π-(g u+e.U u)))
  exact ⟨h1,by linarith⟩

/-- A surviving old-boundary angle between two others can be solved
backwards inside the same protected strip. -/
theorem oldPoint_image_ordConnected {e : PlaneRay} (hU : Continuous e.U) {s t : ℝ} (hst : s≤t) :
    Set.OrdConnected {y : ℝ | ∃ x,e.oldPoint s t x y} := by
  constructor
  rintro y₁ ⟨x₁,g₁,h₁s,h₁t,h₁⟩ y₂ ⟨x₂,g₂,h₂s,h₂t,h₂⟩ y hy
  by_cases heq : y=y₁
  · subst y
    exact ⟨x₁,g₁,h₁s,h₁t,h₁⟩
  by_cases heq' : y=y₂
  · subst y
    exact ⟨x₂,g₂,h₂s,h₂t,h₂⟩
  have hy1 : y₁<y := lt_of_le_of_ne hy.1 (Ne.symm heq)
  have hy2 : y<y₂ := lt_of_le_of_ne hy.2 heq'
  obtain ⟨ε₁,hε₁,hg₁⟩ := old_path_margin hU hst h₁
  obtain ⟨ε₂,hε₂,hg₂⟩ := old_path_margin hU hst h₂
  let ε := min (π/2) (min ε₁ ε₂)
  have hε : 0<ε := lt_min (by positivity) (lt_min hε₁ hε₂)
  have hεπ : ε<π := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  have hεle₁ : ε≤ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hεle₂ : ε≤ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hg₁' (u : ℝ) (hu : u∈Icc s t) : g₁ u+e.U u∈Icc ε (2*π-ε) :=
    ⟨hεle₁.trans (hg₁ u hu).1,by linarith [(hg₁ u hu).2]⟩
  have hg₂' (u : ℝ) (hu : u∈Icc s t) : g₂ u+e.U u∈Icc ε (2*π-ε) :=
    ⟨hεle₂.trans (hg₂ u hu).1,by linarith [(hg₂ u hu).2]⟩
  let b := sDrift (L:=0) ε
  obtain ⟨K,hK⟩ := lipschitzWith_sDrift (L:=0) hε hεπ
  let w (v : ℝ) := e.U (t-v)
  have hM (u : ℝ) : |(-b u)|≤Real.cot (ε/2)+π := by
    simpa [b] using abs_sDrift_le (L:=0) le_rfl hε hεπ u
  have hw : Continuous w := hU.comp (continuous_const.sub continuous_id)
  obtain ⟨v,hv0,hvd⟩ := exists_unc_sol (b:=fun u=> -b u) hK.neg hM hw (T:=t-s)
    (sub_nonneg.2 hst) (y-e.U t)
  let g (u : ℝ) := v (t-u)
  have hgEnd : g t+e.U t=y := by simp [g,hv0]
  have hsub (u : ℝ) (hu : u∈Icc s t) : t-u∈Icc 0 (t-s) :=
    ⟨sub_nonneg.2 hu.2,sub_le_sub_left hu.1 _⟩
  have hgg (u : ℝ) (hu : u∈Icc s t) : HasDerivWithinAt g (b (g u+e.U u)) (Icc s t) u := by
    have hd := (hvd (t-u) (hsub u hu)).comp u ((hasDerivAt_const u t).sub (hasDerivAt_id u)).hasDerivWithinAt hsub
    simpa [g,w,Function.comp_def,show t-(t-u)=u by ring] using hd
  have hgcont : ContinuousOn g (Icc s t) := fun u hu=>(hgg u hu).continuousWithinAt
  have h₁d (u : ℝ) (hu : u∈Icc s t) : HasDerivWithinAt g₁ (b (g₁ u+e.U u)) (Icc s t) u := by
    simpa [b,sDrift_of_mem (L:=0) le_rfl hε (hg₁' u hu)] using (h₁ u hu).2
  have h₂d (u : ℝ) (hu : u∈Icc s t) : HasDerivWithinAt g₂ (b (g₂ u+e.U u)) (Icc s t) u := by
    simpa [b,sDrift_of_mem (L:=0) le_rfl hε (hg₂' u hu)] using (h₂ u hu).2
  have hnc (f : ℝ→ℝ) (hf : ∀ u∈Icc s t,HasDerivWithinAt f (b (f u+e.U u)) (Icc s t) u)
      (hne : f t≠g t) (u : ℝ) (hu : u∈Icc s t) : f u≠g u := by
    intro he
    have hsub' : Icc u t⊆Icc s t := Icc_subset_Icc_left hu.1
    have hh (r : ℝ) : LipschitzWith K (fun a : ℝ=>b (a+e.U r)) := by
      apply LipschitzWith.of_dist_le_mul
      intro a c
      have h := hK.dist_le_mul (a+e.U r) (c+e.U r)
      rwa [dist_add_right] at h
    have h := ODE_solution_unique (v:=fun r a=>b (a+e.U r)) hh
      (fun r hr=>(hf r (hsub' hr)).continuousWithinAt.mono hsub')
      (fun r hr=>hasDerivWithinAt_Ici_of_Icc ((hf r (hsub' (Ico_subset_Icc_self hr))).mono hsub') hr)
      (hgcont.mono hsub')
      (fun r hr=>hasDerivWithinAt_Ici_of_Icc ((hgg r (hsub' (Ico_subset_Icc_self hr))).mono hsub') hr) he
    exact hne (h ⟨hu.2,le_rfl⟩)
  have hgt₁ : g₁ t<g t := by linarith
  have hgt₂ : g t<g₂ t := by linarith
  have hlt₁ (u : ℝ) (hu : u∈Icc s t) : g₁ u<g u := by
    by_contra hn
    push_neg at hn
    have hc₁ : ContinuousOn g₁ (Icc s t) := fun r hr=>(h₁d r hr).continuousWithinAt
    have hfc : ContinuousOn (fun r=>g₁ r-g r) (Icc u t) :=
      (ContinuousOn.sub hc₁ hgcont).mono (Icc_subset_Icc_left hu.1)
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hu.2 hfc (show (0:ℝ)∈Icc (g₁ t-g t) (g₁ u-g u) from ⟨by linarith,by linarith⟩)
    exact hnc g₁ h₁d hgt₁.ne r (Icc_subset_Icc_left hu.1 hr) (sub_eq_zero.1 he)
  have hlt₂ (u : ℝ) (hu : u∈Icc s t) : g u<g₂ u := by
    by_contra hn
    push_neg at hn
    have hc₂ : ContinuousOn g₂ (Icc s t) := fun r hr=>(h₂d r hr).continuousWithinAt
    have hfc : ContinuousOn (fun r=>g₂ r-g r) (Icc u t) :=
      (ContinuousOn.sub hc₂ hgcont).mono (Icc_subset_Icc_left hu.1)
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc hu.2 hfc (show (0:ℝ)∈Icc (g₂ u-g u) (g₂ t-g t) from ⟨by linarith,by linarith⟩)
    exact hnc g₂ h₂d hgt₂.ne.symm r (Icc_subset_Icc_left hu.1 hr) (sub_eq_zero.1 he)
  refine ⟨g s+e.U s,g,rfl,hgEnd,?_⟩
  intro u hu
  have hmem : g u+e.U u∈Icc ε (2*π-ε) :=
    ⟨by linarith [(hg₁' u hu).1,hlt₁ u hu],by linarith [(hg₂' u hu).2,hlt₂ u hu]⟩
  exact ⟨⟨hε.trans_le hmem.1,by unfold fullTurn;linarith [hmem.2]⟩,
    by simpa [b,sDrift_of_mem (L:=0) le_rfl hε hmem] using hgg u hu⟩

end IGBlueprint.Lib.N21_3