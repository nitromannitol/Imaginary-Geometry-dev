import IGBlueprint.Lib.N22_1CompletedCenterRead
import IGBlueprint.Lib.N22_1CompletedCenterRestartSlab
import IGBlueprint.Lib.N22_1AbsoluteSlabExpCompletion
import IGBlueprint.Lib.N22_1StoppedAnglesRead
import IGBlueprint.Lib.N22_1SlabJointProduct
import IGBlueprint.Lib.N22_1WienerPathJoint
import InteractingSLE.Spec.ZhanGT4.A1RefCDProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer
open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar LQGMetric

attribute [local irreducible] completedAbsoluteCenter

/-- The common completed center has an independent full Brownian
innovation at every uniformly early deterministic cut, jointly with
the center and initial sided gap at that cut. -/
theorem completed_center_restart {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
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
    let A (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      (centerValue z.1.1 p s,z.1.1.X s)
    let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
    let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
      ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
        (continuous_const.add NNReal.continuous_coe)).sub continuous_const
    let H := toCPath F hFc
    Measurable H ∧ P.map (fun z=>(A z,H z))=(P.map A).prod W := by
  intro P C A F hFc H
  letI := hJ.1
  have hAm : Measurable A := ((measurable_centerValue p s).comp measurable_fst.fst).prodMk
    (((measurable_pi_apply s).comp measurable_planeX).comp measurable_fst.fst)
  have hCm (t : ℝ) : Measurable (C t) :=
    (measurable_completedAbsoluteCenter p V t).comp (measurable_fst.fst.prodMk measurable_snd)
  have hHm : Measurable H := measurable_toCPath (fun u=>(hCm _).sub (hCm _)) hFc
  refine ⟨hHm,?_⟩
  have hCM : Measurable (fun x : PlaneRay×PlaneField=>centerValue x.1 p s) :=
    (measurable_centerValue p s).comp measurable_fst
  have hvol : P.map (Prod.fst∘A)=volume := by
    change (J.prod ν).map ((fun x : PlaneRay×PlaneField=>centerValue x.1 p s)∘Prod.fst)=_
    rw [←Measure.map_map hCM measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,hCenter]
  apply joint_product_of_normalized_slabs hAm hHm measurable_fst hvol W
  intro n
  let l := -(n+1:ℝ)
  let b : ℝ := n+1
  have hlb : l<b := by dsimp [l,b]; linarith [show (0:ℝ)≤(n:ℝ) by positivity]
  let S := (fun x : PlaneRay×PlaneField=>centerValue x.1 p s) ⁻¹' Icc l b
  let P₀ := (ENNReal.ofReal (b-l))⁻¹ • J.restrict S
  obtain ⟨hP₀,hPac,_⟩ := absolute_slab_kernel hJ hs hCenter hlb
  letI := hP₀
  have hmass : J S=ENNReal.ofReal (b-l) := by
    rw [←Measure.map_apply hCM measurableSet_Icc,hCenter,Real.volume_Icc]
  have hR : MeasurableSet S := ((measurable_centerValue p s).comp measurable_fst) measurableSet_Icc
  have he : (P ((Prod.fst∘A) ⁻¹' Icc l b))⁻¹ • P.restrict ((Prod.fst∘A) ⁻¹' Icc l b)=P₀.prod ν := by
    change ((J.prod ν) (Prod.fst ⁻¹' S))⁻¹ • (J.prod ν).restrict (Prod.fst ⁻¹' S)=
      (((ENNReal.ofReal (b-l))⁻¹ • J.restrict S).prod ν)
    have hSprod : Prod.fst ⁻¹' S=S×ˢ(univ : Set (CPath×CPath)) := by
      ext z
      simp
    rw [←Measure.map_apply measurable_fst hR,Measure.map_fst_prod,measure_univ,one_smul,hmass,
      hSprod,←Measure.restrict_prod_eq_prod_univ,Measure.prod_smul_left]
  change (((P ((Prod.fst∘A) ⁻¹' Icc l b))⁻¹ • P.restrict ((Prod.fst∘A) ⁻¹' Icc l b)).map
    (fun z=>(A z,H z)))=(((P ((Prod.fst∘A) ⁻¹' Icc l b))⁻¹ • P.restrict ((Prod.fst∘A) ⁻¹' Icc l b)).map A).prod W
  rw [he]
  exact completed_center_restart_slab hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
    hvar hν hW hW0 hlb

end IGBlueprint.Lib.N22_1
