import IGBlueprint.Lib.N22_1AbsoluteCompletedRayLaw
import IGBlueprint.Lib.N22_1AbsoluteCompletedRestartData
import IGBlueprint.Lib.N22_1CompletedStationaryRestart
import IGBlueprint.Lib.N22_1AbsoluteCompletedPathLaw
import IGBlueprint.Lib.N22_1AbsoluteCompletedCenterCut
import IGBlueprint.Lib.N22_1CompletedCenterPathLaw
import IGBlueprint.Lib.N22_1AbsoluteForce

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw QuantumZipper.RS RadTransfer

/-- Every absolute compact-exit prescription with the common center
intensity has the same stopped ray law. Retain one complete angle
realization for the subsequent conditional field comparison. -/
theorem absolute_ray_uniqueness {p : Seed} (hp : p.good) {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J) (hJ' : AbsoluteExitLaw p V J')
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hs' : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : ∀ s : ℝ,s ≤ base→J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hδ : 0<δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha0 : ∀ z,0≤a z) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0)
    (hvar : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-base)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    J.map Prod.fst=J'.map Prod.fst ∧
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
        extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
          (p.ρ≠0→X t z=z.1.1.X t)) ∧
      ∀ s : ℝ,s ≤ base→∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
        (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
        (fun u=>X (s+u) z) := by
  letI := hJ.1
  letI := hJ'.1
  let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := completedAbsoluteCenter p V z.1.1 z.2 t
  have hCm (t : ℝ) : Measurable (C t) :=
    (measurable_completedAbsoluteCenter p V t).comp (measurable_fst.fst.prodMk measurable_snd)
  have hCc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (fun t=>C t z) :=
    continuous_completedAbsoluteCenter p V z.1.1 z.2
  have hr : 0<B⁻¹ := inv_pos.2 hB
  by_cases hρ:p.ρ=0
  · have hCut (s : ℝ) (h : s≤base) := absolute_completed_center_cut hJ (hs s h) (hCenter s h)
      hV hB hVB hr le_rfl hδ hδB a ha0 ha has har (by linarith : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s) hν hW hW0
    have hCut' (s : ℝ) (h : s≤base) := absolute_completed_center_cut hJ' (hs' s h) (hCenter' s h)
      hV hB hVB hr le_rfl hδ hδB a ha0 ha has har (by linarith : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s) hν hW hW0
    have hLaw := completed_center_path_law hCm hCm (fun s h=>(hCut s h).2) (fun s h=>(hCut' s h).2)
    let X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ := fun _ _=>0
    let F (c : ℝ→ℝ) (t : ℝ) := (c t,(0:ℝ))
    have hF : Measurable F := Measurable.of_eval fun t=>(measurable_pi_apply t).prodMk measurable_const
    have hPath := congrArg (fun m : Measure (ℝ→ℝ)=>m.map F) hLaw
    rw [Measure.map_map hF (Measurable.of_eval hCm),Measure.map_map hF (Measurable.of_eval hCm)] at hPath
    have hPre (J₀ : Measure (PlaneRay×PlaneField)) (hJ₀ : AbsoluteExitLaw p V J₀) :
        ∀ᵐ z∂J₀.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
          extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t ∧ (p.ρ≠0→X t z=z.1.1.X t) := by
      letI := hJ₀.1
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ₀.2.1] with z hz t ht
      have hh := extended_angles_prefix p hp z.1.1 (z.1.1.exitTime V) (fun u=>bilateralNoise u z.2) (fun _=>0) ht
      refine ⟨?_,fun hn=>False.elim (hn hρ)⟩
      have hu : uu p=0 := by simp [uu,hρ]
      simpa [extendedDriver,hu,C,completedAbsoluteCenter,planeContinuous,continuous_stopped_plane hz.1 hz.2.1] using hh.1
    refine ⟨absolute_completed_ray_law hJ hJ' (hCenter' base le_rfl) hCm (fun _=>measurable_const)
      hCm (fun _=>measurable_const) hCc (fun _=>continuous_const) hCc (fun _=>continuous_const)
      (hPre J hJ) (hPre J' hJ') hPath (hCut' base le_rfl).1, X,hPre J hJ,?_⟩
    exact fun _ _=>ae_of_all _ fun _ hn=>False.elim (hn hρ)
  · have hu : uu p≠0 := by unfold uu;exact div_ne_zero hρ (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.2 hp.1))
    have hForce (s : ℝ) (h : s≤base) := absolute_force hp hu hJ (hs s h) (hCenter s h)
      hV hB hVB hδ.le hδB a f g ha has har hfr hgi hC
    have hForce' (s : ℝ) (h : s≤base) := absolute_force hp hu hJ' (hs' s h) (hCenter' s h)
      hV hB hVB hδ.le hδB a f g ha has har hfr hgi hC
    obtain ⟨hVol,X,hX,hXc,hPre,hCut⟩ := absolute_completed_restart_data hp hJ hs hCenter hForce
      hV hB hVB hr le_rfl hδ hδB a ha0 ha has har hvar hν hW hW0
    obtain ⟨hVol',Y,hY,hYc,hPre',hCut'⟩ := absolute_completed_restart_data hp hJ' hs' hCenter' hForce'
      hV hB hVB hr le_rfl hδ hδB a ha0 ha has har hvar hν hW hW0
    have hRest := completed_stationary_restart hp.1 hp.2 hW hW0 hCm hX hVol hCut
    have hRest' := completed_stationary_restart hp.1 hp.2 hW hW0 hCm hY hVol' hCut'
    have hLaw := absolute_completed_path_law hp.1 hp.2 (c₀:=1) hCm hX hCm hY
      (fun s h=>by simpa only [one_mul] using hRest s h) (fun s h=>by simpa only [one_mul] using hRest' s h)
    refine ⟨absolute_completed_ray_law hJ hJ' (hCenter' base le_rfl) hCm hX hCm hY hCc hXc hCc hYc
      (hPre.mono fun z hz t ht=>⟨(hz t ht).2,fun _=>(hz t ht).1⟩)
      (hPre'.mono fun z hz t ht=>⟨(hz t ht).2,fun _=>(hz t ht).1⟩) hLaw (hVol' base le_rfl),
      X,hPre.mono (fun z hz t ht=>⟨(hz t ht).2,fun _=>(hz t ht).1⟩),?_⟩
    intro s hs₀
    obtain ⟨H,hH,hPair,hGood⟩ := hCut s hs₀
    filter_upwards [hGood,hPre,Measure.quasiMeasurePreserving_fst.ae (hs s hs₀)] with z hz hp hsx hn
    have hNoise : (fun u=>canonBM0 u (H z))=fun u : ℝ≥0=>C (s+u) z-C s z := by
      funext u
      rw [hz.1 u]
      ring
    have h := hz.2
    rw [(hp s hsx).1,hNoise] at h
    exact h

end IGBlueprint.Lib.N22_1
