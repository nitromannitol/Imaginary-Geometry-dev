import IGBlueprint.Lib.N22_1AbsoluteSampleCode
import IGBlueprint.Lib.N22_1CPathCode
import IGBlueprint.Lib.N22_1RayLawFromCompletedAngles

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 QuantumZipper.RS
open InteractingSLE.Sec2.Assembly (PCode)

/-- Use the standard Borel continuous-ray code to couple the common
completed center and gap law and identify the actual ray marginal. -/
theorem absolute_completed_ray_law {p : Seed} {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J) (hJ' : AbsoluteExitLaw p V J')
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    {s : ℝ} (hvol : J'.map (fun x=>centerValue x.1 p s)=volume)
    {C X D Y : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ}
    (hC : ∀ t,Measurable (C t)) (hX : ∀ t,Measurable (X t))
    (hD : ∀ t,Measurable (D t)) (hY : ∀ t,Measurable (Y t))
    (hCc : ∀ z,Continuous (fun t=>C t z)) (hXc : ∀ z,Continuous (fun t=>X t z))
    (hDc : ∀ z,Continuous (fun t=>D t z)) (hYc : ∀ z,Continuous (fun t=>Y t z))
    (hRpre : ∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t ∧ (p.ρ≠0→X t z=z.1.1.X t))
    (hSpre : ∀ᵐ z∂J'.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      extendedDriver p (fun u=>D u z) (fun u=>Y u z) t=z.1.1.U t ∧ (p.ρ≠0→Y t z=z.1.1.X t))
    (hLaw : (J.prod ν).map (fun x t=>(C t x,X t x))=(J'.prod ν).map (fun x t=>(D t x,Y t x)))
    (hDvol : (J'.prod ν).map (D s)=volume) :
    J.map Prod.fst=J'.map Prod.fst := by
  letI := hJ.1
  letI := hJ'.1
  let Q := J'.map (fun x=>(encodePlane x.1,x.2))
  let d (z : PlaneCode×PlaneField) := (decodePlane z.1,z.2)
  let enc (z : CPath×CPath) := (codeCPath z.1,codeCPath z.2)
  let dec (z : PCode×PCode) := (decodeCPath z.1,decodeCPath z.2)
  let νc := ν.map enc
  have henc : Measurable enc := (measurable_codeCPath.comp measurable_fst).prodMk (measurable_codeCPath.comp measurable_snd)
  have hdec : Measurable dec := (measurable_decodeCPath.comp measurable_fst).prodMk (measurable_decodeCPath.comp measurable_snd)
  haveI : IsProbabilityMeasure νc := (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).2 inferInstance
  have hνc : νc.map dec=ν := by
    rw [show νc=ν.map enc from rfl,Measure.map_map hdec henc]
    conv_rhs => rw [←Measure.map_id (μ:=ν)]
    apply Measure.map_congr
    exact ae_of_all _ fun z=>Prod.ext (decodeCPath_codeCPath _) (decodeCPath_codeCPath _)
  let E (z : (PlaneCode×PlaneField)×(PCode×PCode)) := (d z.1,dec z.2)
  have hd : Measurable d := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hE : Measurable E := (hd.comp measurable_fst).prodMk (hdec.comp measurable_snd)
  obtain ⟨hQ,hDecode⟩ := absolute_sample_code hJ' hvol
  letI : SigmaFinite Q := hQ
  have hEJ : (Q.prod νc).map E=J'.prod ν := by
    change (Q.prod νc).map (Prod.map d dec)=_
    rw [←Measure.map_prod_map _ _ hd hdec,hνc]
    exact congrArg (fun m : Measure (PlaneRay×PlaneField)=>m.prod ν) hDecode
  let R (z : (PlaneRay×PlaneField)×(CPath×CPath)) := z.1.1
  let S := R∘E
  have hR : Measurable R := measurable_fst.fst
  have hS : Measurable S := hR.comp hE
  have hRG : ∀ᵐ z∂J.prod ν,R z∈planeCont ∧ (R z).stoppedAt V ∧
      (R z).admissibleTo ((R z).exitTime V) ∧ (p.ρ=0→(R z).passiveTo ((R z).exitTime V)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ.2.1] with z hz
    exact ⟨continuous_stopped_plane hz.1 hz.2.1,hz⟩
  have hSG' : ∀ᵐ z∂J'.prod ν,R z∈planeCont ∧ (R z).stoppedAt V ∧
      (R z).admissibleTo ((R z).exitTime V) ∧ (p.ρ=0→(R z).passiveTo ((R z).exitTime V)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ'.2.1] with z hz
    exact ⟨continuous_stopped_plane hz.1 hz.2.1,hz⟩
  have hSG : ∀ᵐ z∂Q.prod νc,S z∈planeCont ∧ (S z).stoppedAt V ∧
      (S z).admissibleTo ((S z).exitTime V) ∧ (p.ρ=0→(S z).passiveTo ((S z).exitTime V)) :=
    ae_of_ae_map hE.aemeasurable (hEJ.symm ▸ hSG')
  have hSp : ∀ᵐ z∂Q.prod νc,∀ t : ℝ,t≤(S z).exitTime V→
      extendedDriver p (fun u=>D u (E z)) (fun u=>Y u (E z)) t=(S z).U t ∧
        (p.ρ≠0→Y t (E z)=(S z).X t) :=
    ae_of_ae_map hE.aemeasurable (hEJ.symm ▸ hSpre)
  have hPath : (J.prod ν).map (fun x t=>(C t x,X t x))=
      (Q.prod νc).map (fun x t=>(D t (E x),Y t (E x))) := by
    rw [hLaw,←hEJ,Measure.map_map (Measurable.of_eval fun t=>(hD t).prodMk (hY t)) hE]
    rfl
  have hVol : (Q.prod νc).map (D s∘E)=volume := by
    rw [←Measure.map_map (hD s) hE,hEJ,hDvol]
  have hra := ray_law_of_completed_angles hR hS hC hX
    (fun t=>(hD t).comp hE) (fun t=>(hY t).comp hE)
    (ae_of_all _ fun x=>⟨hCc x,hXc x⟩) (ae_of_all _ fun x=>⟨hDc (E x),hYc (E x)⟩)
    hRG hSG hRpre hSp hPath hVol
  have hPMap (J₀ : Measure (PlaneRay×PlaneField)) : (J₀.prod ν).map R=J₀.map Prod.fst := by
    change (J₀.prod ν).map (Prod.fst∘Prod.fst)=_
    rw [←Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have hSMap : (Q.prod νc).map S=J'.map Prod.fst := by
    change (Q.prod νc).map (R∘E)=_
    rw [←Measure.map_map hR hE,hEJ,hPMap]
  rw [hPMap,hSMap] at hra
  exact hra

end IGBlueprint.Lib.N22_1
