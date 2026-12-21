import IGBlueprint.Lib.N22_1CompletedCenterRestart
import IGBlueprint.Lib.N22_1AbsoluteCompletedGap

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS
open InteractingSLE InteractingSLE.WholeField LQGMetric

/-- Use the common bilateral continuation to obtain the actual
Brownian restart of each center-gap pair at every early cut. -/
theorem absolute_completed_restart_data {p : Seed} (hp : p.good)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hForce : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-base)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    let P := J.prod ν
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    (∀ s : ℝ,s ≤ base→P.map (C s)=volume) ∧
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ t,Measurable (X t)) ∧ (∀ z,Continuous (fun t=>X t z)) ∧
      (∀ᵐ z∂P,∀ t : ℝ,t≤z.1.1.exitTime V→X t z=z.1.1.X t ∧
        extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t) ∧
      ∀ s : ℝ,s ≤ base→∃ H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath,Measurable H ∧
        P.map (fun z=>((C s z,X s z),H z))=(P.map (fun z=>(C s z,X s z))).prod W ∧
        ∀ᵐ z∂P,(∀ u : ℝ≥0,C (s+u) z=C s z+canonBM0 u (H z)) ∧
          GoodGap p.q p.ρ p.μ (X s z) (fun u=>canonBM0 u (H z)) (fun u=>X (s+u) z) := by
  intro P C
  letI := hJ.1
  have hCont : ∀ᵐ x∂J,x.1∈planeCont :=
    hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1
  have hInit (s : ℝ) (h : s≤base) : C s=ᵐ[P] fun z=>centerValue z.1.1 p s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hCont,
      Measure.quasiMeasurePreserving_fst.ae (hs s h)] with z hz hsz
    simp [C,completedAbsoluteCenter,extendedCenter,planeContinuous,hz,min_eq_left hsz]
  refine ⟨?_,?_⟩
  · intro s h
    rw [Measure.map_congr (hInit s h)]
    change (J.prod ν).map ((fun x : PlaneRay×PlaneField=>centerValue x.1 p s)∘Prod.fst)=_
    have hCM : Measurable (fun x : PlaneRay×PlaneField=>centerValue x.1 p s) :=
      (measurable_centerValue p s).comp measurable_fst
    rw [←Measure.map_map hCM measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,hCenter s h]
  obtain ⟨X,hX,hXc,hPre,hGap⟩ := exists_absolute_completed_gap hp hJ hν
  refine ⟨X,hX,hXc,hPre,?_⟩
  intro s h
  have hvar' : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s := by linarith
  let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
  let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
    ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
      (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  let H := toCPath F hFc
  obtain ⟨hHm,hLaw⟩ := completed_center_restart hJ (hs s h) (hCenter s h)
    hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar' hν hW hW0
  have hPair : (fun z=> (C s z,X s z))=ᵐ[P] fun z=>(centerValue z.1.1 p s,z.1.1.X s) := by
    filter_upwards [hInit s h,hPre,Measure.quasiMeasurePreserving_fst.ae (hs s h)] with z hz hp hs
    exact Prod.ext hz (hp s hs).1
  have hJoint : (fun z=>((C s z,X s z),H z))=ᵐ[P]
      fun z=>((centerValue z.1.1 p s,z.1.1.X s),H z) := hPair.prodMk EventuallyEq.rfl
  refine ⟨H,hHm,?_,?_⟩
  · rw [Measure.map_congr hJoint,Measure.map_congr hPair]
    exact hLaw
  · filter_upwards [hGap s (hs s h) (hForce s h)] with z hz
    have hRead (u : ℝ≥0) : canonBM0 u (H z)=C (s+u) z-C s z := by
      change F u z-F 0 z=C (s+u) z-C s z
      simp [F]
    refine ⟨fun u=>by rw [hRead];ring,?_⟩
    have he : (fun u=>canonBM0 u (H z))=fun u : ℝ≥0=>C (s+u) z-C s z := funext hRead
    rw [he]
    exact hz

end IGBlueprint.Lib.N22_1
