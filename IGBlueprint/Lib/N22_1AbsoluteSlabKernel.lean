import IGBlueprint.Lib.N22_1AeMapSourceSigma
import IGBlueprint.Lib.N22_1AbsoluteExitLaw
import IGBlueprint.Lib.N22_1CenterSlabGiven
import IGBlueprint.Lib.N22_1StoppedCenterRead
import IGBlueprint.Lib.N21_3CutNoise

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Every finite early-center restriction retains the full conditional
field law at every later truncated capacity. -/
theorem absolute_slab_kernel {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLaw p V J) {s : ℝ}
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
          (∀ φ : PlaneTest,∀ᵐ x∂P,(K (R x)).map (fun g=>g φ)=gaussianReal (M (R x) φ)
            (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
          ∀ᵐ x∂P,x.1.hasBanks p (τ x.1) ∧ Represents (M (R x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) := by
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
  · intro φ
    filter_upwards [hPac.ae_le (hChar φ),hPac.ae_le hHR] with x hx hr
    change H x=R x at hr
    rwa [←hr]
  · filter_upwards [hPac.ae_le hRep,hPac.ae_le hHR] with x hx hr
    change H x=R x at hr
    rwa [←hr]

end IGBlueprint.Lib.N22_1
