import IGBlueprint.Lib.N21_3CanonicalContract

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3

theorem oldPoint_congr_driver_on {e f : PlaneRay} {s t : ℝ} (h : EqOn e.U f.U (Icc s t))
    {x y : ℝ} (hst : s≤t) : e.oldPoint s t x y ↔ f.oldPoint s t x y := by
  constructor
  · rintro ⟨g,hs,ht,hg⟩
    refine ⟨g,?_,?_,fun u hu=>?_⟩
    · rwa [←h (left_mem_Icc.2 hst)]
    · rwa [←h (right_mem_Icc.2 hst)]
    · rw [←h hu]
      exact hg u hu
  · rintro ⟨g,hs,ht,hg⟩
    refine ⟨g,?_,?_,fun u hu=>?_⟩
    · rwa [h (left_mem_Icc.2 hst)]
    · rwa [h (right_mem_Icc.2 hst)]
    · rw [h hu]
      exact hg u hu

private theorem mem_open_between_closure {S : Set ℝ} (hS : Set.OrdConnected S)
    {a b c : ℝ} (ha : a∈closure S) (hb : b∈closure S) (hac : a<c) (hcb : c<b) : c∈S := by
  obtain ⟨x,hxc,hx⟩ := mem_closure_iff.1 ha (Iio c) isOpen_Iio hac
  obtain ⟨y,hyc,hy⟩ := mem_closure_iff.1 hb (Ioi c) isOpen_Ioi hcb
  exact hS.out hx hy ⟨hxc.le,hyc.le⟩

/-- Coherent passive marks contract on every interval with a surviving
old boundary point. The argument also covers an endpoint of the surviving
image by passage to interior angles. -/
theorem passive_cut_contract_ordered {e f : PlaneRay} {s t : ℝ} (he : e.passiveTo t) (hf : f.passiveTo t)
    (hU : EqOn e.U f.U (Icc s t)) (hUc : Continuous e.U) (hst : s<t)
    (hsurv : {y : ℝ | ∃ x,e.oldPoint s t x y}.Nonempty)
    (horder : e.cut t≤f.cut t) :
    Real.exp t*(f.cut t-e.cut t)^2≤Real.exp s*(f.cut s-e.cut s)^2 := by
  let S := {y : ℝ | ∃ x,e.oldPoint s t x y}
  have hS : OrdConnected S := oldPoint_image_ordConnected hUc hst.le
  have hS' : {y : ℝ | ∃ x,f.oldPoint s t x y}=S := by
    ext y
    simp only [S,mem_setOf_eq]
    exact exists_congr fun x=>(oldPoint_congr_driver_on (x:=x) (y:=y) hU hst.le).symm
  have hec := (he.2 s t hst le_rfl hsurv).1
  have hfc := (hf.2 s t hst le_rfl (hS'.symm ▸ hsurv)).1
  change e.cut t∈closure S at hec
  rw [hS'] at hfc
  rcases eq_or_lt_of_le horder with hEq|hLt
  · rw [hEq,sub_self,zero_pow (by norm_num),mul_zero]
    positivity
  let D := f.cut t-e.cut t
  have hD : 0<D := sub_pos.2 hLt
  let a (n : ℕ) := e.cut t+D/((n:ℝ)+3)
  let b (n : ℕ) := f.cut t-D/((n:ℝ)+3)
  have hab (n : ℕ) : e.cut t<a n ∧ a n<b n ∧ b n<f.cut t := by
    have hd : 3≤(n:ℝ)+3 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hsmall : 0<D/((n:ℝ)+3) := by positivity
    have hBound : D/((n:ℝ)+3)≤D/3 := div_le_div_of_nonneg_left hD.le (by norm_num) hd
    unfold a b D at *
    constructor
    · linarith
    · constructor <;> linarith
  have hbound (n : ℕ) : Real.exp t*(b n-a n)^2≤Real.exp s*(f.cut s-e.cut s)^2 := by
    have haS := mem_open_between_closure hS hec hfc (hab n).1 ((hab n).2.1.trans (hab n).2.2)
    have hbS := mem_open_between_closure hS hec hfc ((hab n).1.trans (hab n).2.1) (hab n).2.2
    obtain ⟨x,g,hgs,hgt,hg⟩ := haS
    obtain ⟨y,h,hhs,hht,hh⟩ := hbS
    have hxold : e.oldPoint s t x (a n) := ⟨g,hgs,hgt,hg⟩
    have hyold : f.oldPoint s t y (b n) := (oldPoint_congr_driver_on (x:=y) (y:=b n) hU hst.le).1 ⟨h,hhs,hht,hh⟩
    have hx : e.cut s≤x := by
      by_contra hn
      push_neg at hn
      exact ((not_lt.2 (hab n).1.le) ((he.1 s t hst le_rfl x (a n) hxold).1 hn))
    have hy : y≤f.cut s := by
      by_contra hn
      push_neg at hn
      exact ((not_lt.2 (hab n).2.2.le) ((hf.1 s t hst le_rfl y (b n) hyold).2 hn))
    have hxy : x<y := by
      have hgt' : g t<h t := by linarith [(hab n).2.1]
      have hgs' := old_path_order hst.le hg hh hgt'
      linarith
    have hbc := old_path_contract hst.le hg hh
    have hdiffT : h t-g t=b n-a n := by linarith
    have hdiffS : h s-g s=y-x := by linarith
    rw [hdiffT,hdiffS] at hbc
    have hsq : (y-x)^2≤(f.cut s-e.cut s)^2 := by
      apply pow_le_pow_left₀ (sub_nonneg.2 hxy.le) _ 2
      linarith
    exact hbc.trans (mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _))
  have hε : Tendsto (fun n : ℕ=>D/((n:ℝ)+3)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 2)
    have h' := h.const_mul D
    simpa [Function.comp_apply,Nat.cast_add,div_eq_mul_inv,show (2:ℝ)+1=3 by norm_num,add_assoc] using h'
  have ha : Tendsto a atTop (𝓝 (e.cut t)) := by simpa [a] using tendsto_const_nhds.add hε
  have hb : Tendsto b atTop (𝓝 (f.cut t)) := by simpa [b] using tendsto_const_nhds.sub hε
  exact le_of_tendsto_of_tendsto (((hb.sub ha).pow 2).const_mul _) tendsto_const_nhds
    (Eventually.of_forall hbound)

theorem passive_cut_contract {e f : PlaneRay} {s t : ℝ} (he : e.passiveTo t) (hf : f.passiveTo t)
    (hU : EqOn e.U f.U (Icc s t)) (hUc : Continuous e.U) (hVc : Continuous f.U) (hst : s<t)
    (hsurv : {y : ℝ | ∃ x,e.oldPoint s t x y}.Nonempty) :
    Real.exp t*(f.cut t-e.cut t)^2≤Real.exp s*(f.cut s-e.cut s)^2 := by
  rcases le_total (e.cut t) (f.cut t) with h|h
  · exact passive_cut_contract_ordered he hf hU hUc hst hsurv h
  · have hsurv' : {y : ℝ | ∃ x,f.oldPoint s t x y}.Nonempty := by
      obtain ⟨y,x,hx⟩ := hsurv
      exact ⟨y,x,(oldPoint_congr_driver_on (x:=x) (y:=y) hU hst.le).1 hx⟩
    have hh := passive_cut_contract_ordered hf he hU.symm hVc hst hsurv' h
    convert hh using 1 <;> ring

theorem passive_separator_unique_to {e f : PlaneRay} {T : ℝ}
    (he : e.passiveTo T) (hf : f.passiveTo T)
    (hU : EqOn e.U f.U (Iic T))
    (hUc : Continuous e.U) (hVc : Continuous f.U)
    (hXc : Continuous e.X) (hYc : Continuous f.X)
    (hX : ∀ u≤T,e.X u∈Icc 0 fullTurn)
    (hY : ∀ u≤T,f.X u∈Icc 0 fullTurn) : EqOn e.X f.X (Iic T) := by
  let F (u : ℝ) := Real.exp u*(f.cut u-e.cut u)^2
  have hF : Continuous F := Real.continuous_exp.mul
    (((continuous_const.sub hYc).sub
      (continuous_const.sub hXc)).pow 2)
  have hloc (a : ℝ) : ∃ δ>0,∀ u v, u∈Icc (a-δ) (a+δ)→v∈Icc (a-δ) (a+δ)→u<v→v≤T→F v≤F u := by
    obtain ⟨δ,hδ,g,_,hg⟩ := exists_local_old_path hUc a π
      (show π∈Ioo 0 fullTurn by unfold fullTurn;exact ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩) (η:=1) zero_lt_one
    refine ⟨δ,hδ,fun u v hu hv huv hvT=>?_⟩
    have hsub : Icc u v⊆Icc (a-δ) (a+δ) := Icc_subset_Icc hu.1 hv.2
    have hos : e.oldPoint u v (g u+e.U u) (g v+e.U v) :=
      ⟨g,rfl,rfl,fun w hw=>⟨(hg w (hsub hw)).1,(hg w (hsub hw)).2.mono hsub⟩⟩
    exact passive_cut_contract ⟨fun a b hab hb=>he.1 a b hab (hb.trans hvT),fun a b hab hb=>he.2 a b hab (hb.trans hvT)⟩
      ⟨fun a b hab hb=>hf.1 a b hab (hb.trans hvT),fun a b hab hb=>hf.2 a b hab (hb.trans hvT)⟩
      (hU.mono fun w hw=>hw.2.trans hvT) hUc hVc huv ⟨_,_,hos⟩
  have hanti : AntitoneOn F (Iic T) := by
    intro s hs t ht hst
    apply image_le_of_liminf_slope_right_le_deriv_boundary (f:=F) (B:=fun _=>F s) (B':=fun _=>0)
      hF.continuousOn le_rfl continuousOn_const (fun x _=>(hasDerivAt_const x (F s)).hasDerivWithinAt) _ ⟨hst,le_rfl⟩
    intro x hx r hr
    obtain ⟨δ,hδ,hδeq⟩ := hloc x
    have hN : ∀ᶠ z in 𝓝[>] x, z∈Ioo x (x+δ) := by
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2
        ⟨Iio (x+δ),Iio_mem_nhds (by linarith),fun z hz=>⟨hz.2,hz.1⟩⟩
    apply Eventually.frequently
    have hN' : ∀ᶠ z in 𝓝[>] x,z<t := by
      exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)
    filter_upwards [hN,hN'] with z hz hzt
    have hle := hδeq x z ⟨by linarith,by linarith⟩ ⟨by linarith [hz.1],hz.2.le⟩ hz.1 (hzt.le.trans ht)
    rw [slope_def_field]
    exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) (sub_nonneg.2 hz.1.le)).trans_lt hr
  intro t ht
  have hBound (n : ℕ) : F t≤Real.exp (t-(n:ℝ))*(2*π)^2 := by
    have h := hanti ((sub_le_self t (Nat.cast_nonneg n)).trans ht) ht (show t-(n:ℝ)≤t from sub_le_self _ (Nat.cast_nonneg n))
    let u := t-(n:ℝ)
    have h1 : e.cut u∈Icc 0 (2*π) := by
      have hh := hX u ((sub_le_self t (Nat.cast_nonneg n)).trans ht)
      unfold PlaneRay.cut fullTurn at *
      exact ⟨by linarith [hh.2],by linarith [hh.1]⟩
    have h2 : f.cut u∈Icc 0 (2*π) := by
      have hh := hY u ((sub_le_self t (Nat.cast_nonneg n)).trans ht)
      unfold PlaneRay.cut fullTurn at *
      exact ⟨by linarith [hh.2],by linarith [hh.1]⟩
    have hab : |f.cut u-e.cut u|≤2*π := abs_le.2 ⟨by linarith [h1.2,h2.1],by linarith [h2.2,h1.1]⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs] at hsq
    exact h.trans (mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _))
  have hLim : Tendsto (fun n : ℕ=>Real.exp (t-(n:ℝ))*(2*π)^2) atTop (𝓝 0) := by
    have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
    have h0 := tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left atTop (-t) (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have h1 : Tendsto (fun n : ℕ=>t-(n:ℝ)) atTop atBot := by
      exact h0.congr (fun n=>by simp [Function.comp_apply];ring)
    have h : Tendsto (fun n : ℕ=>Real.exp (t-(n:ℝ))) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp h1
    simpa only [zero_mul] using h.mul_const ((2*π)^2)
  have hzero : F t≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds hLim (Eventually.of_forall hBound)
  have hd : f.cut t-e.cut t=0 := by
    have hsq : (f.cut t-e.cut t)^2≤0 := by
      by_contra hn
      exact (not_le_of_gt (mul_pos (Real.exp_pos t) (lt_of_not_ge hn))) hzero
    nlinarith
  unfold PlaneRay.cut at hd
  linarith

end IGBlueprint.Lib.N22_1
