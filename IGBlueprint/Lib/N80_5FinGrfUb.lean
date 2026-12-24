import IGBlueprint.Lib.N80_5FinGrfUa

/-! # Node 80.5: uniqueness for the path without banks (2 of 5)

The theorems of `N80_5FinJnEru2` (other group, `80.5/ExteriorRayUnique.lean`) which speak of `AbsoluteExtLaw`, with the same words and
proofs, for the law without the clause `hasBanks` (`True` stands in its place). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.Ext.E
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 Semimart
end IGBlueprint.Lib.N22_1.Ext.E
end
section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1.Ext.E
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Encode the actual ray while retaining the entire sampled plane
field. Decoding is an exact sigma-finite realization of the original
joint law in a standard Borel space. -/
theorem absolute_sample_code {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
    (hvol : J.map (fun x=>centerValue x.1 p s)=volume) :
    let Q := J.map (fun x=>(encodePlane x.1,x.2))
    SigmaFinite Q ∧ Q.map (fun x=>(decodePlane x.1,x.2))=J := by
  intro Q
  let D (x : PlaneCode×PlaneField) := (decodePlane x.1,x.2)
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hE : Measurable (fun x : PlaneRay×PlaneField=>(encodePlane x.1,x.2)) :=
    (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hDecode : Q.map D=J := by
    rw [show Q=J.map (fun x=>(encodePlane x.1,x.2)) from rfl,Measure.map_map hD hE]
    conv_rhs => rw [←Measure.map_id (μ:=J)]
    apply Measure.map_congr
    filter_upwards [hJ.2.1] with x hx
    exact Prod.ext (decodePlane_encode (continuous_stopped_plane hx.1 hx.2.1)) rfl
  have hRead : Q.map (((fun e=>centerValue e p s)∘Prod.fst)∘D)=volume := by
    rw [←Measure.map_map ((measurable_centerValue p s).comp measurable_fst) hD,hDecode]
    exact hvol
  refine ⟨?_,hDecode⟩
  apply SigmaFinite.of_map _ (((measurable_centerValue p s).comp measurable_fst).comp hD).aemeasurable
  rw [hRead]
  infer_instance

end IGBlueprint.Lib.N22_1.Ext.E
end
section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1.Ext.E
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 QuantumZipper.RS
open InteractingSLE.Sec2.Assembly (PCode)

/-- Use the standard Borel continuous-ray code to couple the common
completed center and gap law and identify the actual ray marginal. -/
theorem absolute_completed_ray_law {Θ : Set ℂ} {p : Seed} {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J) (hJ' : AbsoluteExtLaw Θ p V J')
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

end IGBlueprint.Lib.N22_1.Ext.E
end
section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N22_1.Ext.E
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Every finite early-center restriction retains the full conditional
field law at every later truncated capacity. -/
theorem absolute_slab_kernel {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    {a b : ℝ} (hab : a<b) :
    let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict (C ⁻¹' Icc a b)
    IsProbabilityMeasure P ∧ P≪J ∧
    ∀ t : ℝ≥0,
      let τ (e : PlaneRay) := min (s+t) (e.exitTime V)
      let H := markedObservation τ
      ∃ R : PlaneRay×PlaneField→MarkedHistory,Measurable R ∧ R=ᵐ[P] H ∧
        ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,∃ M : MarkedHistory→PlaneField,
          Measurable M ∧ Given P R Prod.snd K ∧
          (∀ φ : PlaneTest,tsupport φ⊆Θ→∀ᵐ x∂P,(K (R x)).map (fun g=>g φ)=gaussianReal (M (R x) φ)
            (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
          ∀ᵐ x∂P,True ∧ Represents (M (R x)) Θ (x.1.mean p (τ x.1)) := by
  intro C P
  have hCm : Measurable C := (measurable_centerValue p s).comp measurable_fst
  have hP : IsProbabilityMeasure P := by
    constructor
    have hmass : J (C ⁻¹' Icc a b)=ENNReal.ofReal (b-a) := by
      rw [←Measure.map_apply hCm measurableSet_Icc,hCenter,Real.volume_Icc]
    rw [show P=(ENNReal.ofReal (b-a))⁻¹ • J.restrict (C ⁻¹' Icc a b) from rfl,
      Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,hmass,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 (sub_pos.2 hab)) ENNReal.ofReal_ne_top
  have hPac : P≪J := Measure.AbsolutelyContinuous.smul_left (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) _
  refine ⟨hP,hPac,?_⟩
  intro t τ H
  have hJc : ∀ᵐ x∂J,x.1∈planeCont := hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1
  -- Descend arbitrary path predicates by the continuous code of the
  -- joint law before forgetting the field.
  let E (x : PlaneRay×PlaneField) : PlaneCode×PlaneField := (encodePlane x.1,x.2)
  let D (x : PlaneCode×PlaneField) : PlaneRay×PlaneField := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := J.map E
  have hBD : B.map D=J := by
    have hDE : D∘E=ᵐ[J] id := hJc.mono fun x hx=>by
      change (decodePlane (encodePlane x.1),x.2)=x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
  haveI : SigmaFinite J := hJ.1
  haveI : SigmaFinite B := by apply SigmaFinite.of_map _ hD.aemeasurable;rw [hBD];infer_instance
  have hRay : B.map (Prod.fst∘D)=J.map Prod.fst := by rw [←Measure.map_map measurable_fst hD,hBD]
  have hGeom : ∀ᵐ e∂J.map Prod.fst,e∈planeCont ∧ e.stoppedAt V := by
    rw [←hRay]
    exact ae_map_continuous_ray_sigmaFinite (measurable_fst.comp hD).aemeasurable
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hJc))
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hJc.and (hJ.2.1.mono fun x hx=>hx.1))))
  have hτ : RecordStop (J.map Prod.fst) PlaneRay.absolute τ := exit_clock_recordStop hGeom (s+t)
  obtain ⟨_,K,hK,M,hM,hGiven,hChar,hRep⟩ := hJ.2.2 τ hτ (ae_of_all _ fun _=>min_le_right _ _)
  letI := hK
  let R := hGiven.1.mk H
  have hR := hGiven.1.measurable_mk
  have hHR : H=ᵐ[J] R := hGiven.1.ae_eq_mk
  have hGiven' : Given J R Prod.snd K := RMk.given_congr hGiven hHR EventuallyEq.rfl
  let g (z : MarkedHistory) := centerValue z.2 p s
  have hg : Measurable g := (measurable_centerValue p s).comp measurable_snd
  have hCg : C=ᵐ[J] g∘R := by
    filter_upwards [hs,hHR] with x hx he
    change H x=R x at he
    change C x=g (R x)
    rw [←he]
    change centerValue x.1 p s=centerValue (x.1.absolute (τ x.1)) p s
    have ht : s≤τ x.1 := le_min (le_add_of_nonneg_right t.2) hx
    simp [centerValue_explicit,PlaneRay.absolute,PlaneRay.V,Function.comp_apply,min_eq_right ht]
  obtain ⟨_,hPG,_⟩ := given_center_slab hR measurable_snd K hGiven' hCm hCenter hg hCg hab
  refine ⟨R,hR,hPac.ae_le hHR.symm,K,hK,M,hM,hPG,?_,?_⟩
  · intro φ hφ
    filter_upwards [hPac.ae_le (hChar φ hφ),hPac.ae_le hHR] with x hx hr
    change H x=R x at hr
    rwa [←hr]
  · filter_upwards [hPac.ae_le hRep,hPac.ae_le hHR] with x hx hr
    change H x=R x at hr
    rwa [←hr]

end IGBlueprint.Lib.N22_1.Ext.E
end
section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1.Ext.E
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar

/-- On each finite early-center slab the actual stopped absolute
center is Brownian in the marked filtration, with a continuation
independent of the initial marked observation. -/
theorem absolute_slab_exp_completion {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {a b : ℝ} (hab : a<b)
    {Ξ : Type} [mΞ : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {𝓦 : Filtration ℝ≥0 mΞ} {β : ℝ≥0→Ξ→ℝ}
    (hβ : IsFilteredPreBrownian β 𝓦 Q)
    (hβc : ∀ x,Continuous (β · x)) (hβ0 : ∀ x,β 0 x=0) :
    let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict (C ⁻¹' Icc a b)
    let hPc : ∀ᵐ x∂P,x.1∈planeCont := (absolute_slab_kernel hJ hs hCenter hab).2.1.ae_le
      (hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1)
    let F₀ := absoluteExitFiltration P Prod.fst hPc
    let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlaneRay×PlaneField)) :=
      ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
    let T (x : PlaneRay×PlaneField) := ((planeContinuous x.1).exitTime V-s).toNNReal
    let N (t : ℝ≥0) (x : PlaneRay×PlaneField) := centerValue (planeContinuous x.1) p (s+min t (T x))
    IsFilteredBrownianReal (prodFiltration F 𝓦)
      (complNoise (fun t x=>N t x-N 0 x) (fun t x=>min t (T x)) β) (P.prod Q) := by
  intro C P hPc F₀ F T N
  obtain ⟨hP,hPac,hKernel⟩ := absolute_slab_kernel hJ hs hCenter hab
  letI := hP
  have hGood : ∀ᵐ x∂P,x.1∈planeCont ∧ x.1.stoppedAt V ∧ s≤x.1.exitTime V :=
    hPac.ae_le (by
      filter_upwards [hJ.2.1,hs] with x hx hxs
      exact ⟨continuous_stopped_plane hx.1 hx.2.1,hx.1,hxs⟩)
  obtain ⟨hℓ,hN,hNc,hNe⟩ := stopped_center_read measurable_fst V p s hGood
  choose A hA hAR K hK M hM hGiven hChar hRep using hKernel
  have hF (t : ℝ≥0) : F t=readSigma P (A t) := by
    have hEq := exit_clock_readSigma (P:=P) (R:=Prod.fst) (V:=V)
      (hGood.mono fun _ hx=>⟨hx.1,hx.2.1⟩) (s+t)
    change readSigma P (fun x : PlaneRay×PlaneField=>x.1.absolute (s+t))=_
    rw [←hEq]
    exact (N21_1Pair.disk_readSigma_congr (hAR t)).symm
  let D₀ := greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s
  let Y (x : PlaneRay×PlaneField) := x.2 (planeTest ψ)
  have hCap (t : ℝ≥0) : ∀ᵐ x∂P,s+((min t (T x):ℝ≥0):ℝ)=min (s+t) (x.1.exitTime V) := by
    filter_upwards [hGood] with x hx
    change s+((min t ((planeContinuous x.1).exitTime V-s).toNNReal:ℝ≥0):ℝ)=_
    rw [planeContinuous,if_pos hx.1,NNReal.coe_min,Real.coe_toNNReal _ (sub_nonneg.2 hx.2.2),add_min,add_sub_cancel]
  have hGeom (t : ℝ≥0) : ∀ᵐ x∂P,
      let u := min (s+t) (x.1.exitTime V)
      x.1.trace u⊆closedBall 0 B ∧ IsClosed (x.1.trace u) ∧ reciprocalDisk (x.1.trace u) u (x.1.inv u) := by
    filter_upwards [hPac.ae_le hJ.2.1] with x hx
    dsimp
    let u := min (s+t) (x.1.exitTime V)
    have hu : u≤x.1.exitTime V := min_le_right _ _
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hu
    exact ⟨(stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).2 _ hu,
      isClosed_trace _ _ hg.1 hg.2.2.1,(hg.2.2.2 _ le_rfl).2.1.1⟩
  have hVar (t : ℝ≥0) : ∀ᵐ x∂P,0≤D₀-((min t (T x):ℝ≥0):ℝ) := by
    filter_upwards [hGeom t,hCap t,hPac.ae_le hJ.2.1] with x hx hcap hg
    let u := min (s+t) (x.1.exitTime V)
    have hgu := N30_1PastGeometry.geometricTo_mono hg.2.1.1 (min_le_right (s+t) (x.1.exitTime V))
    let W : Window := ⟨x.1.outside u,hx.2.1.isOpen_compl⟩
    have hZ : ZBAdmissible W := trace_zbAdmissible_to hgu
    have hpos : 0≤greenCov (x.1.outside u) (planeTest ψ) (planeTest ψ) := by
      change 0≤greenCov (points W) (planeTest ψ) (planeTest ψ)
      rw [plane_ambient_cov_eq_inner hZ]
      exact real_inner_self_nonneg
    rw [center_variance hB hr hrB hδ hδr hx.1 hx.2.1 hx.2.2 ψ hψ0 hψ1 hsupp hrad] at hpos
    dsimp [D₀]
    linarith
  have hScalar (t : ℝ≥0) : ∃ L : Kernel MarkedHistory ℝ,∃ _ : IsMarkovKernel L,Given P (A t) Y L ∧
      ∀ᵐ x∂P,L (A t x)=gaussianReal (N t x) (D₀-((min t (T x):ℝ≥0):ℝ)).toNNReal := by
    letI := hK t
    obtain ⟨hL,hLaw⟩ := given_center_ext p hB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
      (hGeom t) (hGiven t) (hChar t (planeTest ψ) (planeTest_sub hB (hδr.trans_le hrB) ψ hsupp)) ((hRep t).mono fun _ hx=>hx.2)
      (planeTest_sub hB (hδr.trans_le hrB) ψ hsupp)
    let L := (K t).map (fun g=>g (planeTest ψ))
    refine ⟨L,Kernel.IsMarkovKernel.map _ (measurable_distOn_apply _),hL,?_⟩
    filter_upwards [hLaw,hNe,hCap t] with x hx hn hc
    rw [hx,←hn t]
    congr 1
    apply congrArg Real.toNNReal
    dsimp [D₀]
    linarith
  have hCbound : ∀ᵐ x∂P,|N 0 x| ≤ max (|a|) (|b|) := by
    have hSlab : ∀ᵐ x∂P,C x∈Icc a b :=
      Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (((measurable_centerValue p s).comp measurable_fst) measurableSet_Icc))
    filter_upwards [hSlab,hGood] with x hx hg
    change |centerValue (planeContinuous x.1) p (s+min (0:ℝ≥0) (T x))|≤_
    rw [planeContinuous,if_pos hg.1,min_eq_left (by positivity : (0:ℝ≥0)≤T x),NNReal.coe_zero,add_zero]
    exact abs_le.2 ⟨by linarith [neg_abs_le a,le_max_left |a| |b|,hx.1],by linarith [le_abs_self b,le_max_right |a| |b|,hx.2]⟩
  have hi (a₀ : ℝ) : Integrable (fun x=>Real.exp (a₀*Y x)) P := by
    obtain ⟨K₀,hK₀,hG₀,hGauss⟩ := hScalar 0
    letI := hK₀
    exact exp_integrable_of_bounded_gaussian_given (hA 0) K₀ hG₀
      (le_trans (abs_nonneg a) (le_max_left _ _)) hvar
      (v:=fun _=>D₀.toNNReal)
      (by filter_upwards [hGauss] with x hx; simpa only [min_eq_left (by positivity : (0:ℝ≥0)≤T x),NNReal.coe_zero,sub_zero] using hx)
      (hCbound.mono fun x hx=>⟨hx,by change (D₀.toNNReal:ℝ)≤D₀; rw [Real.coe_toNNReal _ hvar]⟩) a₀
  have hExp := center_exp_martingale F A hA hF
    ((measurable_distOn_apply _).comp measurable_snd) hi N hN
    (fun t x=>min t (T x)) hℓ D₀ hVar hScalar
  have hNa : StronglyAdapted F N := hN
  have hM := fun a₀=>center_exp_normalize hNa hℓ hCbound a₀ (hExp a₀)
  exact stopped_center_exp_completion (fun x=>(hNc x).sub continuous_const)
    (fun x=>sub_self _) (fun t x=>by
      change centerValue _ _ (s+min (min t (T x)) (T x))-N 0 x=
        centerValue _ _ (s+min t (T x))-N 0 x
      rw [min_assoc,min_self]) hℓ hM hβ hβc hβ0

end IGBlueprint.Lib.N22_1.Ext.E
end
section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1.Ext.E
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer
open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar LQGMetric
attribute [local irreducible] completedAbsoluteCenter

/-- The normalized actual center-slab law has the independent completed
Brownian future jointly with its two initial angular coordinates. -/
theorem completed_center_restart_slab {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) {l b : ℝ} (hlb : l<b) :
    let P₀ := (ENNReal.ofReal (b-l))⁻¹ • J.restrict ((fun x=>centerValue x.1 p s) ⁻¹' Icc l b)
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    let A (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      (centerValue z.1.1 p s,z.1.1.X s)
    let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
    let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
      ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
        (continuous_const.add NNReal.continuous_coe)).sub continuous_const
    let H := toCPath F hFc
    (P₀.prod ν).map (fun z=>(A z,H z))=((P₀.prod ν).map A).prod W := by
  intro P₀ C A F hFc H
  obtain ⟨hP₀,hPac,_⟩ := absolute_slab_kernel hJ hs hCenter hlb
  letI := hP₀
  have hGood : ∀ᵐ x∂P₀,x.1∈planeCont ∧ x.1.stoppedAt V ∧ s≤x.1.exitTime V :=
    hPac.ae_le (by
      filter_upwards [hJ.2.1,hs] with x hx ht
      exact ⟨continuous_stopped_plane hx.1 hx.2.1,hx.1,ht⟩)
  let F₀ := absoluteExitFiltration P₀ Prod.fst (hGood.mono fun _ hx=>hx.1)
  let G : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlaneRay×PlaneField)) :=
    ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
  let T (x : PlaneRay×PlaneField) := ((planeContinuous x.1).exitTime V-s).toNNReal
  let N (t : ℝ≥0) (x : PlaneRay×PlaneField) := centerValue (planeContinuous x.1) p (s+min t (T x))
  let β := entranceFuture bilateralNoise s
  have hβm (t : ℝ≥0) : Measurable (β t) := (measurable_bilateralNoise _).sub (measurable_bilateralNoise _)
  have hβc (w : CPath×CPath) : Continuous (β · w) :=
    ((continuous_bilateralNoise w).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hβ0 (w : CPath×CPath) : β 0 w=0 := by simp [β,entranceFuture]
  let 𝓦 := Filtration.natural β (fun t=>(hβm t).stronglyMeasurable)
  have hβ := InteractingSLE.ZhanGT4.A1RefCD.isFilteredBrownianReal_natural
    (isBrownianReal_entranceFuture hν s) hβm
  let B₀ := complNoise (fun t x=>N t x-N 0 x) (fun t x=>min t (T x)) β
  have hBrown : IsFilteredBrownianReal (prodFiltration G 𝓦) B₀ (P₀.prod ν) :=
    absolute_slab_exp_completion hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
      hvar hlb (LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hβ) hβc hβ0
  obtain ⟨hℓ,hN,hNc,hNe⟩ := stopped_center_read measurable_fst V p s hGood
  have hBc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (B₀ · z) :=
    (((hNc z.1).sub continuous_const).add (hβc z.2)).sub
      ((hβc z.2).comp (continuous_id.min continuous_const))
  obtain ⟨_,hX,_,_,hXeq⟩ := stopped_angles_read measurable_fst s (hGood.mono fun _ hx=>hx.1)
  let A₀ (z : (PlaneRay×PlaneField)×(CPath×CPath)) := (N 0 z.1,(planeContinuous z.1.1).X s)
  have hA₀m : Measurable[prodFiltration G 𝓦 0] A₀ := by
    have hm : Measurable[G 0] (fun x : PlaneRay×PlaneField=>(planeContinuous x.1).X s) := by
      simpa only [NNReal.coe_zero,add_zero] using (hX 0).measurable
    exact (((hN 0).measurable.prodMk hm).comp (measurable_fst : @Measurable
      ((PlaneRay×PlaneField)×(CPath×CPath)) (PlaneRay×PlaneField)
      (prodFiltration G 𝓦 0) (G 0) Prod.fst))
  have hJoint := filtered_wiener_joint hBrown hBc hA₀m hW hW0
  have hAeq : A₀=ᵐ[P₀.prod ν] A := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood,Measure.quasiMeasurePreserving_fst.ae hNe] with z hg hn
    change (N 0 z.1,(planeContinuous z.1.1).X s)=(centerValue z.1.1 p s,z.1.1.X s)
    simp [N,planeContinuous,hg.1]
  have hHeq : toCPath B₀ hBc=ᵐ[P₀.prod ν] H := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood] with z hz
    apply Subtype.ext
    funext t
    have h := completedAbsoluteCenter_increment p V hz.1 hz.2.2 z.2 t
    change B₀ t z=C (s+t) z-C s z
    rw [h]
    simp [B₀,complNoise,N,T,planeContinuous,hz.1,β,min_eq_left (by positivity : (0:ℝ≥0)≤(z.1.1.exitTime V-s).toNNReal)]
  rw [←Measure.map_congr (hAeq.prodMk hHeq),←Measure.map_congr hAeq]
  exact hJoint

end IGBlueprint.Lib.N22_1.Ext.E
end
section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1.Ext.E
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer
open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar LQGMetric
attribute [local irreducible] completedAbsoluteCenter

/-- The common completed center has an independent full Brownian
innovation at every uniformly early deterministic cut, jointly with
the center and initial sided gap at that cut. -/
theorem completed_center_restart {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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

end IGBlueprint.Lib.N22_1.Ext.E
end
section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1.Ext.E
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer
end IGBlueprint.Lib.N22_1.Ext.E
end
end
