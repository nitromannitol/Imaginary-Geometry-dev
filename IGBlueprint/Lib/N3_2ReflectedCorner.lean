import IGBlueprint.Lib.N3_2ReflectedOwnData
import IGBlueprint.Lib.N3_2ActualCornerDerivatives

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper
open LP (reflectC)
open Restart.FCPlumb.FCKerD

/-- The physical Schwarz-reflected own charts agree as analytic
germs at every protected real point. This compares the actual
canonical mapping-out functions of the two reflected hulls. -/
theorem reflected_ownExt_germ {W U a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ}
    {T t r z : ℝ} (h : OwnData W K φ T a U) (ht : t∈Icc 0 T) (hr : 0<r)
    (hclear : Disjoint (ball (z:ℂ) r) ((fun v=>fwdMap W t v+W t) '' K)) :
    ownExt (-W) (-U) a (reflectedChart φ) t=ᶠ[𝓝 ((-z:ℝ):ℂ)]
      reflectedChart (ownExt W U a φ t) := by
  let F := ownExt W U a φ t
  let F' := ownExt (-W) (-U) a (reflectedChart φ) t
  let V := ball ((-z:ℝ):ℂ) (r/2)
  have hclear' : Disjoint (ball ((-z:ℝ):ℂ) r) ((fun v=>fwdMap (-W) t v+(-W) t) '' (reflectC '' K)) := by
    rw [reflected_image_hull ht.1,←LP.reflectC_ofReal,←LP.image_reflectC_ball]
    exact disjoint_image_of_injective LP.reflectC_injective hclear
  have hF := h.ownExt_props ht hclear
  have hF' := h.reflect_actual.ownExt_props ht hclear'
  have hd : DifferentiableOn ℂ (reflectedChart F) V := by
    rw [show V=reflectC '' ball (z:ℂ) (r/2) by rw [LP.image_reflectC_ball,LP.reflectC_ofReal];rfl]
    exact reflected_chart_differentiableOn isOpen_ball hF.1
  obtain ⟨R,hR⟩ := (h.isHPHull_E ht).exists_isMapOut
  have hR' : IsMapOut ((fun v=>fwdMap (-W) t v+(-W) t) '' (reflectC '' K)) (reflectedChart R) := by
    rw [reflected_image_hull ht.1]
    exact isMapOut_reflect (h.isHPHull_E ht) hR
  have hEq : EqOn F' (reflectedChart F) (V∩H) := by
    intro w hw
    have hw' : reflectC w∈ball (z:ℂ) (r/2)∩H := by
      refine ⟨?_,Sec7.FlowReflect.reflectC_mem_H hw.2⟩
      have hh := hw.1
      change w∈ball ((-z:ℝ):ℂ) (r/2) at hh
      rw [←LP.reflectC_ofReal,←LP.image_reflectC_ball] at hh
      obtain ⟨v,hv,rfl⟩ := hh
      simpa [LP.reflectC_reflectC]
    rw [hF'.2.2.2.2.2 (reflectedChart R) hR' hw]
    unfold reflectedChart
    rw [hF.2.2.2.2.2 R hR hw']
  let w₀ : ℂ := (-z:ℝ)+(r/4:ℝ)*Complex.I
  have hw₀ : w₀∈V∩H := by
    refine ⟨?_,?_⟩
    · change dist w₀ ((-z:ℝ):ℂ)<r/2
      rw [dist_eq_norm,show w₀-((-z:ℝ):ℂ)=(r/4:ℝ)*Complex.I by dsimp [w₀];ring,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<r/4),Complex.norm_I,mul_one]
      linarith
    · change 0<w₀.im
      simp [w₀,hr]
  have hAll := (hF'.1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hw₀.1
    (hEq.eventuallyEq_of_mem ((isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds hw₀))
  exact hAll.eventuallyEq_of_mem (ball_mem_nhds _ (half_pos hr))

/-- The reflected holomorphic second and third derivatives have the
alternating real signs expected from reflection of the real axis. -/
theorem reflected_chart_jet {F : ℂ→ℂ} (z : ℝ) :
    (reflectedChart F (-z:ℝ)).re= -(F z).re ∧
    (deriv (reflectedChart F) (-z:ℝ)).re=(deriv F z).re ∧
    (deriv (deriv (reflectedChart F)) (-z:ℝ)).re= -(deriv (deriv F) z).re ∧
    (deriv (deriv (deriv (reflectedChart F))) (-z:ℝ)).re=(deriv (deriv (deriv F)) z).re := by
  have h1 (G : ℂ→ℂ) : deriv (reflectedChart G)= -(reflectedChart (deriv G)) := by
    funext w
    rw [reflected_chart_deriv]
    simp [reflectedChart,LP.reflectC]
  have h2 : deriv (deriv (reflectedChart F))=reflectedChart (deriv (deriv F)) := by
    rw [h1 F,deriv.neg,h1,neg_neg]
  have h3 : deriv (deriv (deriv (reflectedChart F)))= -(reflectedChart (deriv (deriv (deriv F)))) := by
    rw [h2,h1]
  rw [h1 F,h2,h3]
  simp [reflectedChart,LP.reflectC_ofReal,LP.reflectC]

/-- Actual reflected own-coordinate scalar jets at a protected
real point have the exact alternating signs. -/
theorem reflected_ownExt_jets {W U a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ}
    {T t r z : ℝ} (h : OwnData W K φ T a U) (ht : t∈Icc 0 T) (hr : 0<r)
    (hclear : Disjoint (ball (z:ℂ) r) ((fun v=>fwdMap W t v+W t) '' K)) :
    let F := ownExt W U a φ t
    let F' := ownExt (-W) (-U) a (reflectedChart φ) t
    (F' (-z:ℝ)).re= -(F z).re ∧ (deriv F' (-z:ℝ)).re=(deriv F z).re ∧
    (deriv (deriv F') (-z:ℝ)).re= -(deriv (deriv F) z).re ∧
    (deriv (deriv (deriv F')) (-z:ℝ)).re=(deriv (deriv (deriv F)) z).re := by
  intro F F'
  have hEq := reflected_ownExt_germ h ht hr hclear
  obtain ⟨h0,h1,h2,h3⟩ := reflected_chart_jet F z
  rw [hEq.eq_of_nhds,hEq.deriv.eq_of_nhds,hEq.deriv.deriv.eq_of_nhds,hEq.deriv.deriv.deriv.eq_of_nhds]
  exact ⟨h0,h1,h2,h3⟩

end IGBlueprint.Lib.N3_2

namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- Reflection negates the four positions of a corner, preserves
the four derivative factors and the common Schwarzian integral. -/
def IntermediateCorner.reflect (d : IntermediateCorner) : IntermediateCorner :=
  ⟨-d.A,-d.O,-d.B,-d.C,d.A1,d.O1,d.B1,d.C1,d.logF⟩

theorem cornerDensity_reflect (k ρ p r₁ r₂ : ℝ) (d : IntermediateCorner) :
    cornerDensity k ρ p r₁ r₂ d.reflect=cornerDensity k ρ p r₁ r₂ d := by
  have hDet : d.reflect.det=d.det := by
    unfold IntermediateCorner.det IntermediateCorner.reflect
    rw [show -d.B- -d.C= -(d.B-d.C) by ring,neg_sq]
  have hCross : d.reflect.cross=d.cross := by
    unfold IntermediateCorner.cross IntermediateCorner.reflect intermediateCross
    rw [show -d.A- -d.B= -(d.A-d.B) by ring,
      show -d.O- -d.C= -(d.O-d.C) by ring,
      show -d.A- -d.C= -(d.A-d.C) by ring,
      show -d.O- -d.B= -(d.O-d.B) by ring,neg_mul_neg,neg_mul_neg]
  have hNoise : d.reflect.noise=d.noise := by
    unfold IntermediateCorner.noise IntermediateCorner.reflect
    rw [show -d.A- -d.O= -(d.A-d.O) by ring,neg_sq]
  unfold cornerDensity
  rw [hDet,hCross,hNoise]
  rfl

theorem reflected_fwdMap (W : ℝ→ℝ) {t : ℝ} (ht : 0≤t) :
    fwdMap (-W) t=reflectedChart (fwdMap W t) := by
  funext z
  unfold reflectedChart
  rw [←LP.reflectC_reflectC z,LP.fwdMap_neg W ht,LP.reflectC_reflectC]

/-- Exact reflected actual corner read through positive or zero
own times, when the genuine own seed interval is protected. -/
theorem actual_corner_reflect {W U a V : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ}
    {T t r ζ ζ₀ : ℝ} (h : OwnData W K φ T a U) (ht : t∈Icc 0 T) (hr : 0<r)
    (hclear : ∀ s∈Icc 0 T,∀ x∈uIcc (W s) (V s),
      Disjoint (ball (x:ℂ) r) ((fun z=>fwdMap W s z+W s) '' K)) :
    intermediateCornerAt (-W) (-U) a (-V) (reflectedChart φ) (-ζ) (-ζ₀) t=
      (intermediateCornerAt W U a V φ ζ ζ₀ t).reflect := by
  have ha := (h.mapsTo_clock ht).1
  have hJet (s : ℝ) (hs : s∈Icc 0 T) :=
    reflected_ownExt_jets h hs hr (hclear s hs (W s) left_mem_uIcc)
  have hVJet := reflected_ownExt_jets h ht hr (hclear t ht (V t) right_mem_uIcc)
  have hA0 (s : ℝ) (hs : s∈Icc 0 T) :
      frzA (-W) (-U) a (reflectedChart φ) 0 s= -frzA W U a φ 0 s := by
    simpa [frzA] using (hJet s hs).1
  have hA1 (s : ℝ) (hs : s∈Icc 0 T) :
      frzA (-W) (-U) a (reflectedChart φ) 1 s=frzA W U a φ 1 s := by
    simpa [frzA] using (hJet s hs).2.1
  have hA2 (s : ℝ) (hs : s∈Icc 0 T) :
      frzA (-W) (-U) a (reflectedChart φ) 2 s= -frzA W U a φ 2 s := by
    simpa [frzA,Function.iterate_succ_apply'] using (hJet s hs).2.2.1
  have hA3 (s : ℝ) (hs : s∈Icc 0 T) :
      frzA (-W) (-U) a (reflectedChart φ) 3 s=frzA W U a φ 3 s := by
    simpa [frzA,Function.iterate_succ_apply'] using (hJet s hs).2.2.2
  have hImg (v : ℝ) : frzImg (-U) a (-v) t= -frzImg U a v t := by
    unfold frzImg
    rw [reflected_fwdMap U ha]
    simp [reflectedChart,LP.reflectC_ofReal,LP.reflectC]
  have hImgD (v : ℝ) : frzImgD (-U) a (-v) t=frzImgD U a v t := by
    unfold frzImgD
    rw [reflected_fwdMap U ha,reflected_chart_deriv]
    simp [LP.reflectC_ofReal]
  have hLog : frzLogF (-W) (-U) a (reflectedChart φ) t=frzLogF W U a φ t := by
    unfold frzLogF
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hs' : s∈Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    simp only [frzRate,hA1 s hs',hA2 s hs',hA3 s hs',neg_div,neg_sq]
  unfold intermediateCornerAt IntermediateCorner.reflect
  rw [hA0 t ht,hA1 t ht,hImg,hImg,hImgD,hImgD,hLog]
  congr 1
  · exact hVJet.1
  · exact hVJet.2.1

end IGBlueprint.Lib.N3_2
