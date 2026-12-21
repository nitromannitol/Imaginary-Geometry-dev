import IGBlueprint.Lib.N22_1AbsoluteSlabMeanZero
import IGBlueprint.Lib.N22_1TerminalSlabChar

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 OneRad QuantumZipper.RS

/-- The actual terminal characteristic over every ray event agrees
on each normalized finite center slab for an initially exterior test. -/
theorem absolute_slab_char_comparison {Ω : Type} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P₀)
    {p : Seed} (hp : p.good) {V : Window} {J J' : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLaw p V J) (hJ' : AbsoluteExitLaw p V J')
    (hField : J.map Prod.snd=(P₀.prod volume).map (model 1 h))
    (hField' : J'.map Prod.snd=(P₀.prod volume).map (model 1 h))
    (hRay : J.map Prod.fst=J'.map Prod.fst)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hs' : ∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ}
    (hPre : ∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
        (p.ρ≠0→X t z=z.1.1.X t))
    (hGap : ∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
      (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
      (fun u=>X (s+u) z))
    (φ : PlaneTest) (hSupport : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s)
    {a b : ℝ} (hab : a<b) :
    let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict (C ⁻¹' Icc a b)
    let Q := (ENNReal.ofReal (b-a))⁻¹ • J'.restrict (C ⁻¹' Icc a b)
    ∀ S : Set PlaneRay,MeasurableSet S→
      ∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂P=∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂Q := by
  intro C P Q S hS
  obtain ⟨hP,hPac,_⟩ := absolute_slab_kernel hJ hs hCenter hab
  obtain ⟨hQ,hQac,_⟩ := absolute_slab_kernel hJ' hs' hCenter' hab
  letI := hP
  letI := hQ
  have hLaw : P.map Prod.fst=Q.map Prod.fst := by
    let E := (fun e=>centerValue e p s) ⁻¹' Icc a b
    have hE : MeasurableSet E := measurable_centerValue p s measurableSet_Icc
    change (((ENNReal.ofReal (b-a))⁻¹ • J.restrict (Prod.fst ⁻¹' E)).map Prod.fst)=
      (((ENNReal.ofReal (b-a))⁻¹ • J'.restrict (Prod.fst ⁻¹' E)).map Prod.fst)
    rw [Measure.map_smul,Measure.map_smul,←Measure.restrict_map measurable_fst hE,
      ←Measure.restrict_map measurable_fst hE,hRay] <;> exact measurable_fst.aemeasurable
  obtain ⟨K,M,hK,hM,hGivenP,hCharP,hRepP,hCP,hiP⟩ := slab_mean_process_data hh hJ hField hs hCenter
    hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hab
  obtain ⟨L,N,hL,hN,hGivenQ,hCharQ,hRepQ,hCQ,hiQ⟩ := slab_mean_process_data hh hJ' hField' hs' hCenter'
    hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hab
  let A (t : ℝ≥0) := canonicalMarkedClock V s t
  have hRP : ∀ᵐ x∂P,Represents (M 0 (A 0 x.1)) (x.1.outside s) (x.1.mean p s) := by
    filter_upwards [hRepP 0,hPac.ae_le hs] with x hx hsx
    simpa only [NNReal.coe_zero,add_zero,min_eq_left hsx] using hx
  have hRQ : ∀ᵐ x∂Q,Represents (N 0 (A 0 x.1)) (x.1.outside s) (x.1.mean p s) := by
    filter_upwards [hRepQ 0,hQac.ae_le hs'] with x hx hsx
    simpa only [NNReal.coe_zero,add_zero,min_eq_left hsx] using hx
  have hMean := absolute_slab_mean_zero hp hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
    hvar hab hν hPre hGap φ hSupport K L M N hK hL hM hN hLaw hGivenP hGivenQ hCharP hCharQ hRP hRQ
    (fun t=>(hCP t).mono fun _ hx=>⟨hx.1,hx.2.1⟩) (fun t=>(hCQ t).mono fun _ hx=>hx.1) (hiP φ) (hiQ φ)
  let H := (Real.log B-s).toNNReal
  have hRead (J₀ : Measure (PlaneRay×PlaneField)) (hJ₀ : AbsoluteExitLaw p V J₀) :
      ∀ᵐ x∂J₀,(A H x.1).2=x.1 := by
    filter_upwards [hJ₀.2.1] with x hx
    have hcap : x.1.exitTime V ≤ s+H := by
      have hh := (stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).1
      have h' := Real.le_coe_toNNReal (Real.log B-s)
      linarith
    rw [show A H x.1=canonicalMarkedClock V s H x.1 from rfl,
      canonicalMarkedClock_eq V s H (continuous_stopped_plane hx.1 hx.2.1),min_eq_right hcap]
    exact hx.1.2.2
  have hCont : ∀ᵐ x∂P,x.1∈planeCont := hPac.ae_le (hJ.2.1.mono fun _ hx=>continuous_stopped_plane hx.1 hx.2.1)
  have hCharQ' : ∀ᵐ x∂P,(L H (A H x.1)).map (fun g=>g φ)=
      gaussianReal (N H (A H x.1) φ) (greenCov (x.1.outside (min (s+H) (x.1.exitTime V))) φ φ).toNNReal := by
    have hContQ : ∀ᵐ x∂Q,x.1∈planeCont :=
      ae_transfer_ray_predicate hCont hLaw (A:=fun e=>e∈planeCont) hCont
    exact ae_transfer_ray_predicate hContQ hLaw.symm
      (A:=fun e=>(L H (A H e)).map (fun g=>g φ)=
        gaussianReal (N H (A H e) φ) (greenCov (e.outside (min (s+H) (e.exitTime V))) φ φ).toNNReal)
      (hCharQ H φ)
  have hEq : ∀ᵐ x∂P,(K H (A H x.1)).map (fun g=>g φ)=(L H (A H x.1)).map (fun g=>g φ) := by
    filter_upwards [hCharP H φ,hCharQ',hMean H] with x hp hq hm
    rw [hp,hq,hm]
  letI := hK H
  letI := hL H
  exact terminal_slab_char hCont hLaw (measurable_canonicalMarkedClock V s H) measurable_snd
    (hPac.ae_le (hRead J hJ)) (hQac.ae_le (hRead J' hJ')) (hGivenP H) (hGivenQ H) φ hEq S hS

end IGBlueprint.Lib.N22_1
