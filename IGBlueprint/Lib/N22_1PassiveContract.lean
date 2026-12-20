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

end IGBlueprint.Lib.N22_1
