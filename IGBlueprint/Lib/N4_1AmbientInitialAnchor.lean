import IGBlueprint.Lib.N4_1AmbientImageAnchor
import IGBlueprint.Lib.N4_1CompositeRealOrder
import InteractingSLE.Spec.Sec5.CrossRestartChart

/-! The actual initial chart approaches its real left-anchor value
from the upper half-plane inside the retargeted cap. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.ambient_initial_left_limit (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) :
    let F := canonicalChart a K (fun u => W u) 0
    Tendsto (φ ∘ Sec7.targetChange a) (𝓝[H] (l:ℂ)) (𝓝[H] ((F (l:ℂ)).re:ℂ)) ∧
      (∀ᶠ z in 𝓝[H] (l:ℂ), Sec7.targetChange a z∉K) ∧
      ∃ b : ℝ, 0<b ∧ Tendsto (deriv (φ ∘ Sec7.targetChange a)) (𝓝[H] (l:ℂ)) (𝓝 (b:ℂ)) := by
  intro F
  have hC0 : p.C 0=0 := clk_zero _
  have hE0 : obstacle p.V K (p.C 0)=K := by
    rw [hC0,obstacle]
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      rw [Sec5.CrossRestart.gmap_zero_apply p.Vcont (hK.1 hq)]
      exact hq
    · intro hz
      exact ⟨z,hz,Sec5.CrossRestart.gmap_zero_apply p.Vcont (hK.1 hz)⟩
  have hv0 := p.pull.vk_zero (show 0<(p.S:ℝ≥0∞) from ENNReal.coe_pos.2 (bot_le.trans_lt p.hTS))
  have hG := p.canonical_eq hW hK (t:=0) bot_le
  let G := reflectMapOut (mapOut (obstacle p.V K (p.C 0))) ∘ mobC a (fun u => W u) p.vk 0
  have hFG : F=G := by simpa only [F,G,NNReal.coe_zero] using hG
  obtain ⟨ε,hε,η,hη,hO,hOc,hint,hhol,hGc,hGd,hGdd,hcl⟩ := actual_local_composite_chart
    hW p.Vcont p.Vzero p.Ucont (hl.trans hr) hra p.hTS p.pull p.Veq p.Vhull p.leftFlow p.rightFlow
    p.anchorFlow p.targetLeft p.targetRight hK hφ p.disjoint p.scont p.s_nonneg p.imageHull p.conjugation
    p.δpos p.clearance (t:=0) bot_le
  simp only [NNReal.coe_zero] at hO hOc hint hhol hGc hGd hGdd hcl
  let O := thickening η (Complex.ofReal '' Icc (gmap W 0 l).re (gmap W 0 r).re)
  have hzero (x : ℝ) {u : ℝ → ℂ} (hu : IsForwardSol W (x:ℂ) T u) : (gmap W 0 x).re=x := by
    rw [gmap,fwdMap_eq_of_isForwardSol hW hu ⟨le_rfl,T.coe_nonneg⟩]
    have he := (hu.2 0 ⟨le_rfl,T.coe_nonneg⟩).2
    simp only [intervalIntegral.integral_same,add_zero] at he
    rw [he]
    simp
  have hlO : (l:ℂ)∈O := hint ⟨l,by rw [hzero l p.leftFlow,hzero r p.rightFlow]; exact ⟨le_rfl,(hl.trans hr).le⟩,rfl⟩
  have h0J : (0:ℝ)∈Icc 0 (T:ℝ) ∩ closedBall 0 ε := ⟨⟨le_rfl,T.coe_nonneg⟩,mem_closedBall_self hε.le⟩
  have hclear : ∀ z∈O, mobC a (fun u => W u) p.vk 0 z∉obstacle p.V K (p.C 0) := hcl 0 h0J
  have hreal := composite_real_point p.pull.pos (p.obstacleHull _ (p.clock_mem ⟨le_rfl,T.coe_nonneg⟩)) hO hclear hlO
    (by rw [Real.toNNReal_zero,hv0]; exact (hl.trans (hr.trans hra)).ne)
  change (G (l:ℂ)).im=0 at hreal
  have hGr : G (l:ℂ)=((F (l:ℂ)).re:ℂ) := by rw [hFG]; exact Complex.ext (by simp) (by simpa only [ofReal_im] using hreal)
  have hupper (z : ℂ) (hzO : z∈O) (hzH : z∈H) : Sec7.targetChange a z∉K ∧ G z=(φ ∘ Sec7.targetChange a) z ∧ (φ ∘ Sec7.targetChange a) z∈H := by
    have hza : (a:ℂ)-z≠0 := by
      intro he
      have he' := congrArg Complex.im (sub_eq_zero.1 he)
      exact (show 0<z.im from hzH).ne' (by simpa using he'.symm)
    have hm : mobC a (fun u => W u) p.vk 0 z=Sec7.targetChange a z := mobC_zero hv0 hza
    have hzK := hclear z hzO
    rw [hm,hE0] at hzK
    have hyH := Sec7.targetChange_mem_H p.pull.pos hzH
    refine ⟨hzK,?_,hφ.1.2.mapsTo ⟨hyH,hzK⟩⟩
    change reflectMapOut (mapOut (obstacle p.V K (p.C 0))) (mobC a (fun u => W u) p.vk 0 z)=_
    rw [hm,hE0,reflectMapOut_of_pos _ hyH]
    exact (ConformalImage.isMapOut_mapOut hK).eqOn hK hφ ⟨hyH,hzK⟩
  have hupperEv : ∀ᶠ z in 𝓝[H] (l:ℂ), Sec7.targetChange a z∉K ∧ G z=(φ ∘ Sec7.targetChange a) z ∧ (φ ∘ Sec7.targetChange a) z∈H := by
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hlO),self_mem_nhdsWithin] with z hzO hzH
    exact hupper z hzO hzH
  have hcont : ContinuousAt G (l:ℂ) := (hhol 0 h0J).1.continuousOn.continuousAt (hO.mem_nhds hlO)
  have hlim := hcont.tendsto.mono_left (show 𝓝[H] (l:ℂ)≤𝓝 (l:ℂ) from nhdsWithin_le_nhds)
  rw [hGr] at hlim
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨hlim.congr' (hupperEv.mono fun _ h => h.2.1),hupperEv.mono fun _ h => h.2.2⟩,
    hupperEv.mono fun _ h => h.1,?_⟩
  have hp := composite_real_deriv_pos p.pull.pos (p.obstacleHull _ (p.clock_mem ⟨le_rfl,T.coe_nonneg⟩)) hO hclear hlO
    (by rw [Real.toNNReal_zero,hv0]; exact (hl.trans (hr.trans hra)).ne)
  have hdreal : deriv G (l:ℂ)=((deriv G (l:ℂ)).re:ℂ) := hp.2
  have hdlim := (((hhol 0 h0J).1.deriv hO).continuousOn.continuousAt (hO.mem_nhds hlO)).tendsto.mono_left
    (show 𝓝[H] (l:ℂ)≤𝓝 (l:ℂ) from nhdsWithin_le_nhds)
  change Tendsto (deriv G) (𝓝[H] (l:ℂ)) (𝓝 (deriv G (l:ℂ))) at hdlim
  rw [hdreal] at hdlim
  refine ⟨_,hp.1,hdlim.congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hlO),self_mem_nhdsWithin] with z hzO hzH
  have he : G =ᶠ[𝓝 z] φ ∘ Sec7.targetChange a := by
    filter_upwards [(hO.inter QuantumZipper.isOpen_H).mem_nhds ⟨hzO,hzH⟩] with q hq
    exact (hupper q hq.1 hq.2).2.1
  exact he.deriv_eq

end IGBlueprint.Lib.N4_1
