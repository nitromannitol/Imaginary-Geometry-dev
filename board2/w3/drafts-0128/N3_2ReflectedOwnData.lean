import IGBlueprint.Lib.N3_2ReflectedSetup
import InteractingSLE.Spec.Sec5.CfDownRec
import InteractingSLE.Spec.Supplement.SB4RSymState

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper
open LP (reflectC)
open Restart.FCPlumb.FCKerD

/-- Reflection of a complex function by the upper half-plane
reflection on both sides. -/
def reflectedChart (F : ℂ→ℂ) (z : ℂ) := reflectC (F (reflectC z))

theorem reflectedChart_involutive (F : ℂ→ℂ) : reflectedChart (reflectedChart F)=F := by
  funext z
  simp [reflectedChart,LP.reflectC_reflectC]

theorem reflected_frzChart (W : ℝ→ℝ) {t : ℝ} (ht : 0≤t) :
    frzChart (-W) t=reflectedChart (frzChart W t) := by
  funext z
  unfold frzChart reflectedChart
  rw [←LP.reflectC_reflectC z,LP.fwdMap_neg W ht,LP.reflectC_add,LP.reflectC_reflectC]
  simp [LP.reflectC_ofReal]

theorem reflected_chart_deriv (F : ℂ→ℂ) (z : ℂ) :
    deriv (reflectedChart F) z=conj (deriv F (reflectC z)) :=
  Sec5.CfDown.deriv_reflectC_comp F z

theorem reflected_chart_differentiableOn {F : ℂ→ℂ} {K : Set ℂ}
    (hK : IsOpen K) (hF : DifferentiableOn ℂ F K) :
    DifferentiableOn ℂ (reflectedChart F) (reflectC '' K) := by
  rintro z ⟨w,hw,rfl⟩
  apply DifferentiableAt.differentiableWithinAt
  unfold reflectedChart
  apply differentiableAt_reflectC_comp
  rw [LP.reflectC_reflectC]
  exact hF.differentiableAt (hK.mem_nhds hw)

theorem reflected_image_hull {W : ℝ→ℝ} {K : Set ℂ} {t : ℝ} (ht : 0≤t) :
    ((fun z=>fwdMap (-W) t z+(-W) t) '' (reflectC '' K))=
      reflectC '' ((fun z=>fwdMap W t z+W t) '' K) := by
  rw [show (fun z=>fwdMap (-W) t z+(-W) t)=frzChart (-W) t from rfl,reflected_frzChart W ht]
  ext w
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨frzChart W t v,mem_image_of_mem _ hv,by simp [reflectedChart,LP.reflectC_reflectC]⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨reflectC v,mem_image_of_mem _ hv,by simp [reflectedChart,LP.reflectC_reflectC]⟩

/-- The reflecting operation on the actual map-out record keeps
the capacity clock and reflects both the original and mapped
drivers. The native rate condition is preserved exactly. -/
theorem OwnData.reflect_actual {W U a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T : ℝ}
    (h : OwnData W K φ T a U) :
    OwnData (-W) (reflectC '' K) (reflectedChart φ) T a (-U) := by
  refine ⟨h.cont.neg,by simp [h.zero],h.pos,isHPHull_image_reflectC h.hull,
    isMapOut_reflect h.hull h.mapOut,?_,h.contW'.neg,h.a0,h.mono,h.contA,?_,?_⟩
  · rw [LP.fwdHull_neg,←LP.reflectHomeo.image_closure,←LP.reflectHomeo.image_closure]
    exact disjoint_image_of_injective LP.reflectC_injective h.disj
  · intro t ht
    rw [LP.fwdHull_neg,h.img t ht,LP.fwdHull_neg]
    ext z
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨reflectC w,mem_image_of_mem _ hw,by simp [reflectedChart,LP.reflectC_reflectC]⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨φ w,mem_image_of_mem _ hw,by simp [reflectedChart,LP.reflectC_reflectC]⟩
  · intro t ht R hR
    let R₀ := reflectedChart R
    have hImg : IsHPHull (((fun z=>fwdMap (-W) t z+(-W) t) '' (reflectC '' K))) := by
      rw [reflected_image_hull ht.1]
      exact isHPHull_image_reflectC (h.isHPHull_E ht)
    have hR₀ : IsMapOut (((fun z=>fwdMap W t z+W t) '' K)) R₀ := by
      have hh := isMapOut_reflect hImg hR
      rw [reflected_image_hull ht.1,image_image] at hh
      simpa [R₀,reflectedChart,LP.reflectC_reflectC] using hh
    obtain ⟨hComp,hLim,hExt,hRate⟩ := h.rate t ht R₀ hR₀
    have ha := (h.mapsTo_clock ht).1
    have hRF (F : ℂ→ℂ) (z : ℂ) : reflectedChart F (reflectC z)=reflectC (F z) := by
      simp [reflectedChart,LP.reflectC_reflectC]
    have hlimC : Tendsto reflectC (𝓝[H] ((-W t:ℝ):ℂ)) (𝓝[H] (W t:ℂ)) := by
      simpa [LP.reflectC_ofReal] using Sec7.FlowReflect.tendsto_reflectC_nhdsWithin_H ((-W t:ℝ):ℂ)
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      have hz' : reflectC z∈H\(K∪fwdHull W t) := by
        rw [LP.fwdHull_neg,←image_union,LP.H_diff_reflectC_image] at hz
        obtain ⟨w,hw,rfl⟩ := hz
        simpa [LP.reflectC_reflectC]
      have hh := congrArg reflectC (hComp (reflectC z) hz')
      change fwdMap (-U) (a t) (reflectedChart φ z)+((-U) (a t):ℂ)=
        R (frzChart (-W) t z)
      rw [reflected_frzChart W ht.1,reflected_frzChart U ha]
      change reflectedChart (frzChart U (a t)) (reflectedChart φ z)=R (reflectedChart (frzChart W t) z)
      simpa [reflectedChart,R₀,frzChart,LP.reflectC_reflectC] using hh
    · have hh := LP.continuous_reflectC.continuousAt.tendsto.comp (hLim.comp hlimC)
      simpa [R₀,reflectedChart,Function.comp_def,LP.reflectC_reflectC,LP.reflectC_ofReal] using hh
    · obtain ⟨δ,hδ,G,hG,hGe⟩ := hExt
      have hBall : reflectC '' ball (W t:ℂ) δ=ball ((-W t:ℝ):ℂ) δ := by
        rw [LP.image_reflectC_ball,LP.reflectC_ofReal]
      refine ⟨δ,hδ,reflectedChart G,by rw [←hBall];exact reflected_chart_differentiableOn isOpen_ball hG,?_⟩
      intro z hz
      have hz' : reflectC z∈ball (W t:ℂ) δ∩H := by
        refine ⟨?_,Sec7.FlowReflect.reflectC_mem_H hz.2⟩
        rw [←hBall] at hz
        obtain ⟨w,hw,rfl⟩ := hz.1
        simpa [LP.reflectC_reflectC]
      rw [reflectedChart,hGe hz']
      simp [R₀,reflectedChart,LP.reflectC_reflectC]
    · intro δ hδ G hG hGe
      have hBall : reflectC '' ball ((-W t:ℝ):ℂ) δ=ball (W t:ℂ) δ := by
        rw [LP.image_reflectC_ball,LP.reflectC_ofReal,neg_neg]
      have hG₀ : DifferentiableOn ℂ (reflectedChart G) (ball (W t:ℂ) δ) := by
        rw [←hBall];exact reflected_chart_differentiableOn isOpen_ball hG
      have hG₀e : EqOn (reflectedChart G) R₀ (ball (W t:ℂ) δ∩H) := by
        intro z hz
        have hz' : reflectC z∈ball ((-W t:ℝ):ℂ) δ∩H := by
          refine ⟨?_,Sec7.FlowReflect.reflectC_mem_H hz.2⟩
          rw [←hBall] at hz
          obtain ⟨w,hw,rfl⟩ := hz.1
          simpa [LP.reflectC_reflectC]
        unfold reflectedChart R₀
        rw [hGe hz']
      obtain ⟨hPos,hIm,hDer⟩ := hRate δ hδ (reflectedChart G) hG₀ hG₀e
      rw [reflected_chart_deriv,LP.reflectC_ofReal,Complex.conj_re] at hPos hDer
      rw [reflected_chart_deriv,LP.reflectC_ofReal,Complex.conj_im] at hIm
      exact ⟨hPos,by linarith,hDer⟩

end IGBlueprint.Lib.N3_2
