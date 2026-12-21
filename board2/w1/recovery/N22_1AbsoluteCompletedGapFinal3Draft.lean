import IGBlueprint.Lib.N22_1CanonicalGapVersion
import IGBlueprint.Lib.N22_1CompletedGapEquation
import IGBlueprint.Lib.N22_1CompletedCenterRead
import IGBlueprint.Lib.N22_1RandomFutureCPath
import IGBlueprint.Lib.N22_1AbsoluteExitLaw

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] canonicalGapVersion gapPath

/-- Continue the actual stopped gap using the very same bilateral
noise used to complete the center. The resulting measurable paths
have the canonical strong-solution equation at every early cut. -/
theorem exists_absolute_completed_gap {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν) :
    let P := J.prod ν
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ t,Measurable (X t)) ∧ (∀ z,Continuous (fun t=>X t z)) ∧
      (∀ᵐ z∂P,∀ t : ℝ,t≤z.1.1.exitTime V→X t z=z.1.1.X t ∧
        extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t) ∧
      ∀ s : ℝ,(∀ᵐ x∂J,s≤x.1.exitTime V)→
        (∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
          ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→x.1.V (s+t)-x.1.V s=
            cotInt (fun u=>x.1.X (s+u)) t)→
        ∀ᵐ z∂P,GoodGap p.q p.ρ p.μ (X s z)
          (fun u=>C (s+u) z-C s z) (fun u=>X (s+u) z) := by
  intro P C
  letI := hJ.1
  let R (x : PlaneRay×PlaneField) := planeContinuous x.1
  have hR : Measurable R := measurable_planeContinuous.comp measurable_fst
  let T (x : PlaneRay×PlaneField) := (R x).exitTime V
  have hT : Measurable T := (measurable_exitTime_version V).comp measurable_fst
  let Z (x : PlaneRay×PlaneField) := (R x).X (T x)
  have hZ : Measurable Z := (measurable_planeEval hR (fun _=>planeContinuous_cont _) hT).2.1
  obtain ⟨W,hW,H,hH,hWB,hHread,hPair⟩ := random_future_cpath (P:=J) (Q:=ν)
    measurable_bilateralNoise continuous_bilateralNoise hν hT
  letI := hW
  have hPZ : P.map (Z∘Prod.fst)=J.map Z := by
    change (J.prod ν).map (Z∘Prod.fst)=_
    rw [←Measure.map_map hZ measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have hProd : P.map (fun z=>(Z z.1,H z))=(J.map Z).prod W := by
    have hm : Measurable (Prod.map Z id : (PlaneRay×PlaneField)×CPath→ℝ×CPath) := (hZ.comp measurable_fst).prodMk measurable_snd
    have h := congrArg (fun m : Measure ((PlaneRay×PlaneField)×CPath)=>m.map (Prod.map Z id)) hPair
    rw [Measure.map_map hm (measurable_fst.prodMk hH),←Measure.map_prod_map _ _ hZ measurable_id,Measure.map_id] at h
    exact h
  have hGood : ∀ᵐ x∂J,x.1∈planeCont ∧ x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) :=
    hJ.2.1.mono fun x hx=>⟨continuous_stopped_plane hx.1 hx.2.1,hx.1,hx.2.1⟩
  have hZrange : ∀ᵐ x∂J,Z x∈Icc 0 (2*π) := by
    filter_upwards [hGood] with x hx
    simp only [Z,T,R,planeContinuous,if_pos hx.1]
    simpa [fullTurn] using (hx.2.2.1.2.2.2 _ le_rfl).1
  have hEvent : ∀ᵐ z∂P,(Z z.1,H z)∈canonicalGapEvent p.q p.ρ p.μ := by
    have hS := measurableSet_canonicalGapEvent (μ:=p.μ) hp.1 hp.2
    apply (ae_map_iff ((hZ.comp measurable_fst).prodMk hH).aemeasurable hS).1
    change ∀ᵐ z∂P.map (fun z=>(Z z.1,H z)),z∈canonicalGapEvent p.q p.ρ p.μ
    rw [hProd,Measure.ae_prod_mem_iff_ae_ae_mem hS]
    filter_upwards [(ae_map_iff hZ.aemeasurable measurableSet_Icc).2 hZrange] with x hx
    filter_upwards [ae_fin_eq (q:=p.q) (μ:=p.μ) hWB measurable_canonBM0 continuous_canonBM0 hp.2 hx] with w hw
    have hh := goodGap_gapPath continuous_canonBM0 hp.2 hw.1 hw.2
    exact ⟨hw.1,fun r=>hh.2.2.2 (r:ℝ).toNNReal⟩
  let X (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
    extendedGap (R z.1) (T z.1) (canonicalGapVersion p.q p.ρ p.μ (Z z.1,H z)) t
  have hXm (t : ℝ) : Measurable (X t) := by
    have hM := (measurable_planeEval hR (fun _=>planeContinuous_cont _) (measurable_const (a:=t))).2.1
    have hG : Measurable (fun z : (PlaneRay×PlaneField)×(CPath×CPath)=>
        canonicalGapVersion p.q p.ρ p.μ (Z z.1,H z) (t-T z.1).toNNReal) :=
      (measurable_canonicalGapVersion_eval (μ:=p.μ) hp.1 hp.2).comp
      (((hZ.comp measurable_fst).prodMk hH).prodMk
        ((measurable_const.sub (hT.comp measurable_fst)).real_toNNReal))
    exact Measurable.ite (measurableSet_le measurable_const (hT.comp measurable_fst))
      (hM.comp measurable_fst) hG
  have hXc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (fun t=>X t z) :=
    continuous_extendedGap (planeContinuous_cont _).2 (continuous_canonicalGapVersion hp.2 _)
      (canonicalGapVersion_zero hp.2 _)
  refine ⟨X,hXm,hXc,?_,?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood] with z hz t ht
    have h := extended_angles_prefix p hp z.1.1 (z.1.1.exitTime V)
      (fun u=>bilateralNoise u z.2) (canonicalGapVersion p.q p.ρ p.μ (Z z.1,H z)) ht
    simpa [X,C,completedAbsoluteCenter,R,T,planeContinuous,hz.1] using And.intro h.2 h.1
  · intro s hs hForce
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood,Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_fst.ae hForce,hEvent] with z hz hs hf he
    have hG := goodGap_of_canonicalGapEvent hp.2 he
    have hZero : Z z.1=z.1.1.X (z.1.1.exitTime V) := by simp [Z,T,R,planeContinuous,hz.1]
    have hβ : (fun u=>canonBM0 u (H z))=fun u : ℝ≥0=>bilateralNoise (z.1.1.exitTime V+u) z.2-bilateralNoise (z.1.1.exitTime V) z.2 := by
      funext u
      simp [hHread,entranceFuture,T,R,planeContinuous,hz.1]
    have hG₁ : GoodGap p.q p.ρ p.μ (Z z.1) (fun u=>canonBM0 u (H z))
        (gapPath p.q p.ρ p.μ (Z z.1) canonBM0 (H z)) := hG
    rw [hZero,hβ] at hG₁
    have hG' : GoodGap p.q p.ρ p.μ (z.1.1.X (z.1.1.exitTime V))
      (fun u : ℝ≥0=>bilateralNoise (z.1.1.exitTime V+u) z.2-bilateralNoise (z.1.1.exitTime V) z.2)
      (canonicalGapVersion p.q p.ρ p.μ (Z z.1,H z)) := by
      rw [canonicalGapVersion,if_pos he,hZero]
      exact hG₁
    have h := completed_gap_equation hp hs hz.1.1.1 hz.1.2
      (fun t ht=>by simpa [fullTurn] using (hz.2.2.1.2.2.2 t ht).1)
      (fun t ht=>noCollisionTime_mono hf.1 ht) hf.2 (continuous_bilateralNoise _) hG'
    simpa [C,X,completedAbsoluteCenter,R,T,planeContinuous,hz.1,extendedGap,hs] using h

end IGBlueprint.Lib.N22_1
