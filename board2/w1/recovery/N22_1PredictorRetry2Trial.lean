import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N22_1KnownTilt
import IGBlueprint.Lib.N22_1PlaneAmbientIso
import IGBlueprint.Lib.N22_1PlanePredictorTransport

/- Trial section PlanePredictorPin -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open SupercriticalConformalCovariance.Markov
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2AmbientCov

/-- The genuine full ambient Riesz vector is linear on plane tests,
even for tests crossing the removed set. -/
def plane_ambientVectorLin {V : Window} (hV : ZBAdmissible V) (hVne : (points V).Nonempty) :
    PlaneTest→ₗ[ℝ] gradClosure V (zeroSpace V) where
  toFun := ambientVector V
  map_add' φ ψ := by
    obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
    letI := hP
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left]
    refine (denseRange_gradLin V).induction_on v ?_ fun f=>?_
    · exact isClosed_eq (continuous_const.inner continuous_id) ((continuous_const.inner continuous_id).add (continuous_const.inner continuous_id))
    · change ⟪ambientRiesz V (φ+ψ),gradFeat V f⟫=
        ⟪ambientRiesz V φ,gradFeat V f⟫+⟪ambientRiesz V ψ,gradFeat V f⟫
      rw [ambientRiesz_eq_plane_rieszFun,ambientRiesz_eq_plane_rieszFun,ambientRiesz_eq_plane_rieszFun,
        inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ f.2,
        inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ f.2,
        inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ f.2]
      change (∫ z,(φ z+ψ z)*f.1 z)=(∫ z,φ z*f.1 z)+∫ z,ψ z*f.1 z
      rw [show (fun z=>(φ z+ψ z)*f.1 z)=(fun z=>φ z*f.1 z+ψ z*f.1 z) from funext fun z=>by ring]
      exact integral_add ((φ.continuous.mul f.2.1.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right)
          ((ψ.continuous.mul f.2.1.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right)
  map_smul' c φ := by
    obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
    letI := hP
    apply ext_inner_right ℝ
    intro v
    rw [RingHom.id_apply,real_inner_smul_left]
    refine (denseRange_gradLin V).induction_on v ?_ fun f=>?_
    · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.mul (continuous_const.inner continuous_id))
    · change ⟪ambientRiesz V (c • φ),gradFeat V f⟫=c*⟪ambientRiesz V φ,gradFeat V f⟫
      rw [ambientRiesz_eq_plane_rieszFun,ambientRiesz_eq_plane_rieszFun,
        inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ f.2,
        inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ f.2]
      change (∫ z,(c*φ z)*f.1 z)=c*∫ z,φ z*f.1 z
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by ring

/-- Restore the observed pin to a mean-zero whole-plane predictor.
The corresponding completed proper predictor converges with the
original ambient test, including its nonzero mass. -/
theorem plane_predictor_restore_pin {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {V A : Window} (hV : ZBAdmissible V) (hVne : (points V).Nonempty) (hAV : A≤V)
    (α : PlaneTest) (hα : mass α=1) (φ : PlaneTest) (χ : ℕ→TestC0)
    (w : gradClosure A (zeroSpace A))
    (hLim : Tendsto (fun n=>(memLp_pair hh (χ n)).toLp (pairProc h (χ n))) atTop
      (𝓝 ((memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ))-cmIso hh A w))) :
    Tendsto (fun n=>ambientVector V ((χ n).1+mass φ • α)) atTop (𝓝 (ambientVector V φ-inclEnergy hAV w)) := by
  have h := plane_predictor_to_proper hh hV hVne hAV (pinZeroTest α hα φ) χ w hLim
  let L := plane_ambientVectorLin hV hVne
  have h' := h.add (tendsto_const_nhds (x:=L (mass φ • α)))
  change Tendsto (fun n=>L (χ n).1+L (mass φ • α)) atTop
    (𝓝 (L (φ-mass φ • α)-inclEnergy hAV w+L (mass φ • α))) at h'
  simp only [map_sub] at h'
  rw [sub_right_comm (L φ) (L (mass φ • α)) (inclEnergy hAV w),sub_add_cancel] at h'
  simp_rw [←map_add] at h'
  exact h'

end IGBlueprint.Lib.N22_1

/- Trial section TiltKernelAe -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Normalize the tilted conditional measure on precisely the records
where its weight is positive and finite. A default Markov kernel on
null records makes the result globally measurable. -/
theorem given_intensity_tilt_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {H : Ω→X} {F : Ω→Y} (hH : Measurable H) (hF : Measurable F)
    [SigmaFinite (P.map H)] {K : Kernel X Y} [IsMarkovKernel K] (h : Given P H F K)
    {d : Y→ℝ≥0∞} (hd : Measurable d)
    (hN : ∀ᵐ z∂P.map H,(∫⁻ y,d y∂K z)≠0 ∧ (∫⁻ y,d y∂K z)≠∞) :
    let N := fun z=>∫⁻ y,d y∂K z
    let Q := P.withDensity (d∘F)
    ∃ L : Kernel X Y,∃ _ : IsMarkovKernel L,
      Q.map H=(P.map H).withDensity N ∧ Given Q H F L ∧
      ∀ᵐ z∂P.map H,(K z).withDensity d=N z • L z := by
  intro N Q
  have hNm : Measurable N := hd.lintegral_kernel
  let A := {z | N z≠0 ∧ N z≠∞}
  have hA : MeasurableSet A := (measurableSet_eq_fun hNm measurable_const).compl.inter (measurableSet_eq_fun hNm measurable_const).compl
  have hD : Measurable (Function.uncurry fun z y=>d y/N z) :=
    (hd.comp measurable_snd).div (hNm.comp measurable_fst)
  let J := K.withDensity (fun z y=>d y/N z)
  let L := Kernel.piecewise hA J K
  haveI : IsMarkovKernel L := by
    constructor
    intro z
    rw [Kernel.piecewise_apply]
    split_ifs with hz
    · constructor
      change J z univ=1
      rw [Kernel.withDensity_apply _ hD,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' (N z)⁻¹ d (ENNReal.inv_ne_top.2 hz.1)]
      exact ENNReal.mul_inv_cancel hz.1 hz.2
    · infer_instance
  have he : ∀ᵐ z∂P.map H,(K z).withDensity d=N z • L z := by
    filter_upwards [hN] with z hz
    rw [Kernel.piecewise_apply,if_pos (show z∈A from hz)]
    ext B hB
    rw [Measure.smul_apply,Kernel.withDensity_apply _ hD,withDensity_apply _ hB,withDensity_apply _ hB]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' (N z)⁻¹ d (ENNReal.inv_ne_top.2 hz.1),smul_eq_mul,←mul_assoc]
    change (∫⁻ y in B,d y∂K z)= (N z*(∫⁻ y in B,d y∂K z))*(N z)⁻¹
    rw [mul_comm (N z),mul_assoc,ENNReal.mul_inv_cancel hz.1 hz.2,mul_one]
  obtain ⟨hQmap,hGiven⟩ := given_known_tilt hH hF (given_sigmaFinite_pair hH hF h) hd hNm he
  exact ⟨L,inferInstance,hQmap,hGiven,he⟩

end IGBlueprint.Lib.N22_1
