import IGBlueprint.Lib.N25_6SameCutTurn
import IGBlueprint.Lib.N5_3LiftDivide

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N4_2 N5_3LiftBase N5_3LiftDivide

/-- The terminal derivative arguments of two genuine two-ended
coordinates of one compact crosscut agree after their common launch
calibration. The maps need only be holomorphic in open neighborhoods
of their respective compact crosscuts, including the reflected ends. -/
theorem same_cut_terminal_derivative {γ₁ γ₂ : ℝ→ℂ}
    (hc₁ : ContinuousOn γ₁ (Icc 0 1)) (hc₂ : ContinuousOn γ₂ (Icc 0 1))
    (hi₁ : InjOn γ₁ (Icc 0 1)) (hi₂ : InjOn γ₂ (Icc 0 1))
    (hγ₁ : ∀ t∈Ioo 0 1,0<(γ₁ t).im) (hγ₂ : ∀ t∈Ioo 0 1,0<(γ₂ t).im)
    (hγ₁0 : γ₁ 0=0) (hγ₂0 : γ₂ 0=0) (hγ₁1 : γ₁ 1=1) (hγ₂1 : γ₂ 1=1)
    {f₁ f₂ : ℂ→ℂ} {U₁ U₂ : Set ℂ}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hm₁ : MapsTo γ₁ (Icc 0 1) U₁) (hm₂ : MapsTo γ₂ (Icc 0 1) U₂)
    (hf₁ : DifferentiableOn ℂ f₁ U₁) (hf₂ : DifferentiableOn ℂ f₂ U₂)
    (hfi₁ : InjOn f₁ (γ₁ '' Icc 0 1)) (hfi₂ : InjOn f₂ (γ₂ '' Icc 0 1))
    (hn₁ : ∀ t∈Icc 0 1,deriv f₁ (γ₁ t)≠0)
    (hn₂ : ∀ t∈Icc 0 1,deriv f₂ (γ₂ t)≠0)
    (hPath : ∀ t∈Icc 0 1,f₁ (γ₁ t)=f₂ (γ₂ t))
    {θ₁ θ₂ : ℝ→ℝ} (hθ₁ : ContinuousOn θ₁ (Icc 0 1)) (hθ₂ : ContinuousOn θ₂ (Icc 0 1))
    (hθ₁a : ∀ t∈Icc 0 1,ArgOf (θ₁ t) (deriv f₁ (γ₁ t)))
    (hθ₂a : ∀ t∈Icc 0 1,ArgOf (θ₂ t) (deriv f₂ (γ₂ t)))
    (hθ0 : θ₁ 0=θ₂ 0)
    (hEnd : 0<(deriv f₁ 1/deriv f₂ 1).re ∧ (deriv f₁ 1/deriv f₂ 1).im=0) :
    θ₁ 1=θ₂ 1 := by
  let P := Icc (0:ℝ) 1×ˢ Icc (0:ℝ) 1
  let r₁ (p : ℝ×ℝ) := dd f₁ (γ₁ p.1) (γ₁ p.2)
  let r₂ (p : ℝ×ℝ) := dd f₂ (γ₂ p.1) (γ₂ p.2)
  let r (p : ℝ×ℝ) := r₁ p/r₂ p
  have hr₁ : ContinuousOn r₁ P := (continuousOn_dd hU₁ hf₁).comp
    (hc₁.prodMap hc₁) (fun p hp=>⟨hm₁ hp.1,hm₁ hp.2⟩)
  have hr₂ : ContinuousOn r₂ P := (continuousOn_dd hU₂ hf₂).comp
    (hc₂.prodMap hc₂) (fun p hp=>⟨hm₂ hp.1,hm₂ hp.2⟩)
  have hr₁n : ∀ p∈P,r₁ p≠0 := by
    intro p hp
    by_cases he : p.1=p.2
    · simpa [r₁,dd,he] using hn₁ p.2 hp.2
    · have hγ : γ₁ p.1≠γ₁ p.2 := fun h=>he (hi₁ hp.1 hp.2 h)
      simp only [r₁,dd,if_neg hγ]
      exact div_ne_zero (sub_ne_zero.2 fun h=>hγ (hfi₁ ⟨_,hp.1,rfl⟩ ⟨_,hp.2,rfl⟩ h)) (sub_ne_zero.2 hγ)
  have hr₂n : ∀ p∈P,r₂ p≠0 := by
    intro p hp
    by_cases he : p.1=p.2
    · simpa [r₂,dd,he] using hn₂ p.2 hp.2
    · have hγ : γ₂ p.1≠γ₂ p.2 := fun h=>he (hi₂ hp.1 hp.2 h)
      simp only [r₂,dd,if_neg hγ]
      exact div_ne_zero (sub_ne_zero.2 fun h=>hγ (hfi₂ ⟨_,hp.1,rfl⟩ ⟨_,hp.2,rfl⟩ h)) (sub_ne_zero.2 hγ)
  have hr : ContinuousOn r P := hr₁.div hr₂ hr₂n
  have hrn : ∀ p∈P,r p≠0 := fun p hp=>div_ne_zero (hr₁n p hp) (hr₂n p hp)
  have h00 : ((0:ℝ),(0:ℝ))∈P := ⟨by norm_num,by norm_num⟩
  have h0arg : ArgOf 0 (r (0,0)) := by
    have h := argOf_quotient (hθ₁a 0 h00.1) (hθ₂a 0 h00.2)
    simpa [r,r₁,r₂,dd,hθ0] using h
  obtain ⟨d,hd,hd00,hda⟩ := exists_arg_lift_convex
    ((convex_Icc (0:ℝ) 1).prod (convex_Icc (0:ℝ) 1)) hr hrn h00 h0arg
  have hdiag : EqOn (fun t=>d (t,t)) (fun t=>θ₁ t-θ₂ t) (Icc 0 1) := by
    apply arg_lifts_eqOn (convex_Icc (0:ℝ) 1).isPreconnected
      (hd.comp (continuous_id.prodMk continuous_id).continuousOn (fun t ht=>⟨ht,ht⟩))
      (hθ₁.sub hθ₂)
    · exact fun t ht=>hda (t,t) ⟨ht,ht⟩
    · intro t ht
      simpa [r,r₁,r₂,dd] using argOf_quotient (hθ₁a t ht) (hθ₂a t ht)
    · exact (show (0:ℝ)∈Icc 0 1 from by norm_num)
    · exact hd00.trans (sub_eq_zero.2 hθ0).symm
  have hratio {s t : ℝ} (hs : s∈Icc 0 1) (ht : t∈Icc 0 1) (hst : s≠t) :
      r (s,t)=(γ₂ s-γ₂ t)/(γ₁ s-γ₁ t) := by
    have hγ₁ne : γ₁ s≠γ₁ t := fun h=>hst (hi₁ hs ht h)
    have hγ₂ne : γ₂ s≠γ₂ t := fun h=>hst (hi₂ hs ht h)
    have hn : f₂ (γ₂ s)-f₂ (γ₂ t)≠0 := sub_ne_zero.2
      (fun h=>hγ₂ne (hfi₂ ⟨_,hs,rfl⟩ ⟨_,ht,rfl⟩ h))
    simp only [r,r₁,r₂,dd,if_neg hγ₁ne,if_neg hγ₂ne]
    rw [hPath s hs,hPath t ht]
    field_simp [sub_ne_zero.2 hγ₁ne,sub_ne_zero.2 hγ₂ne,hn]
  have h0ratio : 0<(r (0,0)).re ∧ (r (0,0)).im=0 := by
    have he := h0arg.2
    simp [cis] at he
    rw [he]
    exact ⟨norm_pos_iff.2 h0arg.1,by simp⟩
  have h01 : r (1,0)=1 := by
    rw [hratio (by norm_num) (by norm_num) (by norm_num),hγ₁0,hγ₂0,hγ₁1,hγ₂1]
    norm_num
  have h11 : 0<(r (1,1)).re∧(r (1,1)).im=0 := by
    simpa [r,r₁,r₂,dd,hγ₁1,hγ₂1] using hEnd
  have hend := two_edge_turn_transport hγ₁ hγ₂
    (hd.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>⟨ht,h00.2⟩))
    (hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨by norm_num,ht⟩))
    (hr.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>⟨ht,h00.2⟩))
    (hr.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨by norm_num,ht⟩))
    (fun t ht=>by simp only [Function.comp_apply,id_eq];rw [hratio (Ioo_subset_Icc_self ht) h00.2 ht.1.ne',hγ₁0,hγ₂0,sub_zero,sub_zero])
    (fun t ht=>by
      simp only [Function.comp_apply,id_eq]
      rw [hratio (by norm_num) (Ioo_subset_Icc_self ht) ht.2.ne',hγ₁1,hγ₂1,
        show (1:ℂ)-γ₂ t=-(γ₂ t-1) by ring,
        show (1:ℂ)-γ₁ t=-(γ₁ t-1) by ring,neg_div_neg_eq])
    (fun t ht=>hda (t,0) ⟨ht,h00.2⟩)
    (fun t ht=>hda (1,t) ⟨by norm_num,ht⟩)
    ⟨h0ratio.1,h0ratio.2,h01⟩ ⟨h01,h11.1,h11.2⟩ hd00 rfl
  exact sub_eq_zero.1 ((hdiag (show (1:ℝ)∈Icc 0 1 from by norm_num)).symm.trans hend)

end IGBlueprint.Lib.N25_6
