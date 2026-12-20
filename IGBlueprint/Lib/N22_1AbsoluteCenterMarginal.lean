import IGBlueprint.Lib.N22_1AbsoluteExitLaw
import IGBlueprint.Lib.N22_1CenterCoarsen
import IGBlueprint.Lib.N22_1CenterObservation
import IGBlueprint.Lib.N22_1StoppedTraceBound
import IGBlueprint.Lib.N22_1UnpinnedLaw
import IGBlueprint.Lib.N21_3CutNoise
import IGBlueprint.Lib.N30_1PastGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- The center at any sufficiently early deterministic capacity has
Lebesgue intensity under an arbitrary full absolute exit prescription. -/
theorem absolute_center_marginal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : Measurable h)
    {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    (hField : J.map Prod.snd=(P.prod volume).map (model 1 h))
    (hV : 0∈points V) {B r δ s : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hvar : 0<greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s) :
    J.map (fun x=>centerValue x.1 p s)=volume := by
  have hCont : ∀ᵐ x∂J,x.1∈planeCont := hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1
  -- The fixed time is a record stop even on an infinite intensity.
  have hτ : RecordStop (J.map Prod.fst) PlaneRay.absolute (fun _=>s) := by
    refine ⟨aemeasurable_const,?_⟩
    intro t
    by_cases hst : s≤t
    · exact ⟨univ,MeasurableSet.univ,ae_of_all _ fun _=>by simp [hst]⟩
    · exact ⟨∅,@MeasurableSet.empty PlaneRay (observed (fun e : PlaneRay=>e.absolute t)),ae_of_all _ fun _=>by simp [hst]⟩
  obtain ⟨_,K,hK,M,hM,hGiven,hChar,hRep⟩ := hJ.2.2 _ hτ hs
  letI := hK
  let H := markedObservation (fun _=>s)
  let N (x : PlaneRay×PlaneField) := centerValue x.1 p s
  let Y (x : PlaneRay×PlaneField) := x.2 (planeTest ψ)
  have hGeom : ∀ᵐ x∂J,x.1.trace s⊆closedBall 0 B ∧ IsClosed (x.1.trace s) ∧
      reciprocalDisk (x.1.trace s) s (x.1.inv s) := by
    filter_upwards [hJ.2.1,hs] with x hx hxs
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hxs
    exact ⟨(stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).2 _ hxs,
      isClosed_trace _ _ hg.1 hg.2.2.1,(hg.2.2.2 _ le_rfl).2.1.1⟩
  obtain ⟨hGY,hLaw⟩ := given_absolute_center p hB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
    hGeom hGiven (hChar (planeTest ψ)) (hRep.mono fun _ hx=>hx.2)
  let C (z : MarkedHistory) := centerValue z.2 p s
  have hC : Measurable C := (measurable_centerValue p s).comp measurable_snd
  have hN : N=ᵐ[J] C∘H := ae_of_all _ fun x=>by
    change centerValue x.1 p s=centerValue (x.1.absolute s) p s
    simp [centerValue_explicit,PlaneRay.absolute,PlaneRay.V,Function.comp_apply]
  let L := K.map (fun T=>T (planeTest ψ))
  haveI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ (measurable_distOn_apply _)
  have hGivenN := center_given_coarsen L hGY hC hN hLaw
  have hY : J.map Y=volume := by
    change J.map ((fun g : PlaneField=>g (planeTest ψ))∘Prod.snd)=_
    rw [←Measure.map_map (measurable_distOn_apply _) measurable_snd,hField]
    exact unpinned_mass_one hh ((mass_planeTest ψ).trans hψ1)
  exact center_intensity_of_gaussian ((measurable_centerValue p s).comp measurable_fst)
    ((measurable_distOn_apply _).comp measurable_snd) (ne_of_gt (Real.toNNReal_pos.2 hvar)) hGivenN hY

end IGBlueprint.Lib.N22_1
