import IGBlueprint.Lib.N22_1CompletedCenterRestart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer

/-- Forgetting the initial gap in the actual independent restart
gives the common completed center path law at a deterministic cut. -/
theorem absolute_completed_center_cut {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLaw p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    let P := J.prod ν
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    P.map (C s)=volume ∧
    ∃ H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath,Measurable H ∧
      P.map (fun z=>(C s z,H z))=volume.prod W ∧
      ∀ᵐ z∂P,∀ u : ℝ≥0,C (s+u) z=C s z+canonBM0 u (H z) := by
  intro P C
  letI := hJ.1
  let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
  let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
    ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
      (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  let H := toCPath F hFc
  obtain ⟨hHm,hLaw⟩ := completed_center_restart hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hν hW hW0
  have hInit : C s=ᵐ[P] fun z=>centerValue z.1.1 p s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ.2.1,
      Measure.quasiMeasurePreserving_fst.ae hs] with z hz hsx
    simp [C,completedAbsoluteCenter,extendedCenter,planeContinuous,continuous_stopped_plane hz.1 hz.2.1,min_eq_left hsx]
  have hVol : P.map (C s)=volume := by
    rw [Measure.map_congr hInit]
    change (J.prod ν).map ((fun x : PlaneRay×PlaneField=>centerValue x.1 p s)∘Prod.fst)=_
    have hCM : Measurable (fun x : PlaneRay×PlaneField=>centerValue x.1 p s) :=
      (measurable_centerValue p s).comp measurable_fst
    rw [←Measure.map_map hCM measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,hCenter]
  refine ⟨hVol,H,hHm,?_,?_⟩
  · let A (z : (PlaneRay×PlaneField)×(CPath×CPath)) := (centerValue z.1.1 p s,z.1.1.X s)
    have hAm : Measurable A := ((measurable_centerValue p s).comp measurable_fst.fst).prodMk
      (((measurable_pi_apply s).comp measurable_planeX).comp measurable_fst.fst)
    have hh := congrArg (fun m : Measure ((ℝ×ℝ)×CPath)=>m.map (Prod.map Prod.fst id)) hLaw
    have hm : Measurable (Prod.map Prod.fst id : (ℝ×ℝ)×CPath→ℝ×CPath) :=
      measurable_fst.fst.prodMk measurable_snd
    rw [Measure.map_map hm (hAm.prodMk hHm),←Measure.map_prod_map _ _ measurable_fst measurable_id,
      Measure.map_id,Measure.map_map measurable_fst hAm] at hh
    change P.map (fun z=>(centerValue z.1.1 p s,H z))=(P.map (fun z=>centerValue z.1.1 p s)).prod W at hh
    rw [←Measure.map_congr hInit, hVol] at hh
    exact (Measure.map_congr (hInit.prodMk EventuallyEq.rfl)).trans hh
  · exact ae_of_all _ fun z u=>by
      change C (s+u) z=C s z+(F u z-F 0 z)
      simp [F]
      ring

end IGBlueprint.Lib.N22_1
