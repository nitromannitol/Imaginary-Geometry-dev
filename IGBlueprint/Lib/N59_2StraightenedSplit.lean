import IGBlueprint.Lib.N30_1ArcSphereChart
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open InteractingSLE.Foundations.ThetaCurve
namespace IGBlueprint.Lib.N59_2

/-- An interior point of a simple planar arc can be straightened with
its incoming part on the negative real half-diameter and its outgoing
part on the positive half. -/
theorem exists_straightened_incoming {w : ℝ→ℂ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    {τ : ℝ} (hτ : τ∈Ioo (0:ℝ) 1) :
    ∃ F : ℂ ≃ₜ ℂ, F 0=w τ ∧
      F '' (Complex.ofReal '' Ioo (-1:ℝ) 1)=w '' Ioo 0 1 ∧
      F '' (Complex.ofReal '' Ioc (-1:ℝ) 0)=w '' Ioc 0 τ := by
  obtain ⟨F,hF,hfull⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi
    (show w τ∈arcInt w from ⟨τ,hτ,rfl⟩)
  let q (t : ℝ) := (F.symm (w t)).re
  have hq (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
      q t∈Ioo (-1:ℝ) 1 ∧ (q t:ℂ)=F.symm (w t) := by
    obtain ⟨z,⟨r,hr,rfl⟩,he⟩ := (show w t∈F '' (Complex.ofReal '' Ioo (-1:ℝ) 1) from hfull.symm ▸ ⟨t,ht,rfl⟩)
    have he' : F.symm (w t)=(r:ℂ) := by rw [←he,F.symm_apply_apply]
    change F.symm (w t)=(r:ℂ) at he'
    dsimp [q]
    rw [he',Complex.ofReal_re]
    exact ⟨hr,rfl⟩
  have hqτ : q τ=0 := by dsimp [q]; rw [←hF,F.symm_apply_apply]; simp
  have hqcont : ContinuousOn q (Ioo 0 1) :=
    Complex.continuous_re.continuousOn.comp (F.symm.continuous.continuousOn.comp
      (hwc.mono Ioo_subset_Icc_self) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hqi : InjOn q (Ioo 0 1) := by
    intro s hs t ht he
    apply hwi (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
    apply F.symm.injective
    rw [←(hq s hs).2,←(hq t ht).2,he]
  have hor := hqcont.strictMonoOn_of_injOn_Ioo zero_lt_one hqi
  have hsplit (G : ℂ ≃ₜ ℂ) (hG : G 0=w τ)
      (hGfull : G '' (Complex.ofReal '' Ioo (-1:ℝ) 1)=w '' Ioo 0 1)
      (hqG : ∀ t∈Ioo (0:ℝ) 1,(G.symm (w t)).re∈Ioo (-1:ℝ) 1 ∧
        ((G.symm (w t)).re:ℂ)=G.symm (w t))
      (hmono : StrictMonoOn (fun t => (G.symm (w t)).re) (Ioo 0 1)) :
      G '' (Complex.ofReal '' Ioc (-1:ℝ) 0)=w '' Ioc 0 τ := by
    have hzτ : (G.symm (w τ)).re=0 := by rw [←hG,G.symm_apply_apply]; simp
    ext z
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      obtain ⟨t,ht,he⟩ := (show G (v:ℂ)∈w '' Ioo (0:ℝ) 1 from
        hGfull ▸ ⟨_,⟨v,⟨hv.1,hv.2.trans_lt zero_lt_one⟩,rfl⟩,rfl⟩)
      refine ⟨t,⟨ht.1,?_⟩,he⟩
      by_contra h
      have hh := hmono hτ ht (lt_of_not_ge h)
      change (G.symm (w τ)).re < (G.symm (w t)).re at hh
      rw [hzτ,he,G.symm_apply_apply,Complex.ofReal_re] at hh
      exact not_lt_of_ge hv.2 hh
    · rintro ⟨t,ht,rfl⟩
      have ht' : t∈Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_lt hτ.2⟩
      refine ⟨((G.symm (w t)).re:ℂ),⟨(G.symm (w t)).re,⟨(hqG t ht').1.1,?_⟩,rfl⟩,?_⟩
      · have hh := hmono.monotoneOn ht' hτ ht.2
        change (G.symm (w t)).re ≤ (G.symm (w τ)).re at hh
        rwa [hzτ] at hh
      · rw [(hqG t ht').2,G.apply_symm_apply]
  rcases hor with hmono|hanti
  · exact ⟨F,hF,hfull,hsplit F hF hfull hq hmono⟩
  · let G := (Homeomorph.neg ℂ).trans F
    have hG : G 0=w τ := by simpa [G] using hF
    have hGfull : G '' (Complex.ofReal '' Ioo (-1:ℝ) 1)=w '' Ioo 0 1 := by
      change (fun z : ℂ => F (-z)) '' (Complex.ofReal '' Ioo (-1:ℝ) 1)=w '' Ioo 0 1
      rw [←image_image (⇑F) (fun z : ℂ => -z) (Complex.ofReal '' Ioo (-1:ℝ) 1)]
      have he : (fun z : ℂ => -z) '' (Complex.ofReal '' Ioo (-1:ℝ) 1)=Complex.ofReal '' Ioo (-1:ℝ) 1 := by
        ext z
        constructor
        · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩
          exact ⟨-r,⟨by linarith [hr.2],by linarith [hr.1]⟩,by simp⟩
        · rintro ⟨r,hr,rfl⟩
          exact ⟨Complex.ofReal (-r),⟨-r,⟨by linarith [hr.2],by linarith [hr.1]⟩,rfl⟩,by simp⟩
      rwa [he]
    have hGsymm (z : ℂ) : G.symm z= -F.symm z := rfl
    have hqG (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
        (G.symm (w t)).re∈Ioo (-1:ℝ) 1 ∧ ((G.symm (w t)).re:ℂ)=G.symm (w t) := by
      rw [hGsymm,neg_re]
      refine ⟨⟨by linarith [(hq t ht).1.2],by linarith [(hq t ht).1.1]⟩,?_⟩
      rw [Complex.ofReal_neg,(hq t ht).2]
    have hGmono : StrictMonoOn (fun t => (G.symm (w t)).re) (Ioo 0 1) := by
      intro s hs t ht hst
      simp only [hGsymm,neg_re,neg_lt_neg_iff]
      exact hanti hs ht hst
    exact ⟨G,hG,hGfull,hsplit G hG hGfull hqG hGmono⟩

end IGBlueprint.Lib.N59_2
