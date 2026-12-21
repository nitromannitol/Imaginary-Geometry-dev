import IGBlueprint.Lib.N28_2ActualAnnulusLog
import IGBlueprint.Lib.N24_3PhysicalChartHistory

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3 N24_3

/-- Read the exact W3 actual transition on the entire part of the
source exterior lying in its fixed physical chart, including the
inner portion of the seed annulus. -/
theorem actual_transition_interior {e y : PlaneRay} {s t : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (hy : reciprocalDisk (y.trace t) t (y.inv t))
    {U O : Set ℂ} (hU : IsOpen U) (hO : IsOpen O) (hOU : O⊆U)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F U) (hFi : InjOn F U) (hF0 : F 0=0)
    (W : ℂ≃ₜℂ) {A : ℂ→ℂ} (hWF : EqOn W F O)
    (hA : MapsTo A D D)
    (hChart : ∀ q∈D,y.inv t (pt (A q))=W.onePointCongr (e.inv s (pt q))) :
    let V := (puncDisc:Set ℂ)∩(chart (e.inv s))⁻¹' O
    IsOpen V ∧ MapsTo A V (puncDisc:Set ℂ) ∧ DifferentiableOn ℂ A V ∧
      ∀ q∈V,chart (y.inv t) (A q)=F (chart (e.inv s) q) := by
  intro V
  have hC := (isConformalBijection_chart he).1
  have hVo : IsOpen V := hC.continuousOn.isOpen_inter_preimage isOpen_puncDisc hO
  have hP (q : ℂ) (hq : q∈V) : A q∈(puncDisc:Set ℂ) := by
    refine ⟨hA hq.1.1,?_⟩
    intro h0
    have hh := hChart q hq.1.1
    rw [h0,hy.2.1,chart_spec he hq.1] at hh
    exact OnePoint.coe_ne_infty _ hh.symm
  have hEq (q : ℂ) (hq : q∈V) : chart (y.inv t) (A q)=F (chart (e.inv s) q) := by
    apply OnePoint.coe_injective
    rw [←chart_spec hy (hP q hq),hChart q hq.1.1,chart_spec he hq.1]
    change pt (W (chart (e.inv s) q))=pt (F (chart (e.inv s) q))
    rw [hWF hq.2]
  have hG : MapsTo (fun q=>F (chart (e.inv s) q)) V (y.exterior t) := by
    intro q hq
    rw [←hEq q hq]
    exact chart_mem_exterior hy (hP q hq)
  have hJ := differentiableOn_jCoord hy
  have hAeq : EqOn A (fun q=>y.jCoord t (F (chart (e.inv s) q))) V := fun q hq=>by
    rw [←hEq q hq,jCoord_chart hy (hP q hq)]
  have hD := hJ.comp (hF.comp (hC.mono inter_subset_left) (fun q hq=>hOU hq.2)) hG
  exact ⟨hVo,hP,hD.congr hAeq,hEq⟩

/-- The actual relative complex log on any open subregion of the
fixed chart exterior. This supplies holomorphicity and the exact
exponential without postulating regularity of individual boundary
exterior logarithms. -/
theorem actual_annular_log_interior {e y : PlaneRay} {s t : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (hy : reciprocalDisk (y.trace t) t (y.inv t))
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {F A D₀ K : ℂ→ℂ} (hF : DifferentiableOn ℂ F U) (hFi : InjOn F U) (hF0 : F 0=0)
    (hD : DifferentiableOn ℂ D₀ U) (hK : DifferentiableOn ℂ K U)
    (hExp : ∀ x∈U,Complex.exp (D₀ x)=deriv F x ∧ Complex.exp (K x)=N4_2.dd F x 0)
    (hSrc : V⊆(puncDisc:Set ℂ)) (hSrcU : MapsTo (chart (e.inv s)) V U)
    (hA : DifferentiableOn ℂ A V) (hAP : MapsTo A V (puncDisc:Set ℂ))
    (hEq : ∀ q∈V,chart (y.inv t) (A q)=F (chart (e.inv s) q)) :
    let G := fun q=>extL y t (A q)-extL e s q-(extQ y t (A q)-extQ e s q)+
      D₀ (chart (e.inv s) q)-K (chart (e.inv s) q)
    DifferentiableOn ℂ G V ∧ ∀ q∈V,Complex.exp (G q)=q*deriv A q/A q := by
  intro G
  have hSD : V⊆D := fun q hq=>(hSrc hq).1
  have hAD : MapsTo A V D := fun q hq=>(hAP hq).1
  have hLc := differentiableOn_extDisc he (extLog_L_spec he).1 (extLog_L_spec he).2.1
  have hQc := differentiableOn_extDisc he (extLog_Q_spec he).1 (extLog_Q_spec he).2.1
  have hLy := differentiableOn_extDisc hy (extLog_L_spec hy).1 (extLog_L_spec hy).2.1
  have hQy := differentiableOn_extDisc hy (extLog_Q_spec hy).1 (extLog_Q_spec hy).2.1
  have hC := (isConformalBijection_chart he).1.mono hSrc
  refine ⟨((((hLy.comp hA hAD).sub (hLc.mono hSD)).sub ((hQy.comp hA hAD).sub (hQc.mono hSD))).add
    (hD.comp hC hSrcU)).sub (hK.comp hC hSrcU),?_⟩
  intro q hq
  have hFN := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hU hF hFi (hSrcU hq)
  exact actual_annular_log_exp he hy hF0 (hSrc hq) (hAP hq)
    (hF.differentiableAt (hU.mem_nhds (hSrcU hq))) hFN
    (hExp _ (hSrcU hq)).1 (hExp _ (hSrcU hq)).2 (hA.differentiableAt (hV.mem_nhds hq))
    (by filter_upwards [hV.mem_nhds hq] with v hv;exact ⟨hSrc hv,hAP hv,hEq v hv⟩)

end IGBlueprint.Lib.N28_2
