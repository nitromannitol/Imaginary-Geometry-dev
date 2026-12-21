import IGBlueprint.Lib.N22_1AmbientGaussian
import SupercriticalConformalCovariance.Markov.GeneralLaw
import IGBlueprint.Lib.N22_1CollarTransport
import IGBlueprint.Lib.N22_1EnergyRange
import Mathlib.Analysis.InnerProductSpace.Adjoint
import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureComp
import IGBlueprint.Lib.N22_1GivenWeight
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

noncomputable section
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2 N21_2 LQGMetric InteractingSLE.GFF

/-- Every Greenian plane complement has its intrinsic full ambient
zero-extended Gaussian law, including evaluations through the trace. -/
theorem exists_plane_ambient_zb_law {V : Window} (hV : ZBAdmissible V) :
    ∃ ν : Measure PlaneField,IsProbabilityMeasure ν ∧
      IsZBGFFExtOn V ⊤ id ν ∧
      ∀ φ : PlaneTest,(∫ T,cis (T φ)∂ν)=charGaussian 0 (greenCov (points V) φ φ) := by
  obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP
  obtain ⟨Z,M,hZm,hZae,hZsupp,hZg,hMm,hMh,hInd⟩ :=
    SupercriticalConformalCovariance.Markov.exists_joint_markov_general hh hV
  have hExt := SupercriticalConformalCovariance.Markov.isZBExtField_general hh hV hZm hZae
  have hZ : IsZBGFFExtOn V ⊤ Z P := ⟨hZm,hExt.gaussian,hExt.centered,hExt.covariance_eq⟩
  let ν := P.map Z
  letI : IsProbabilityMeasure ν := inferInstance
  have hν : IsZBGFFExtOn V ⊤ id ν :=
    IsZBGFFExtOn.of_map_eq hZm measurable_id (by rw [Measure.map_id]) measurable_id hZ
  refine ⟨ν,inferInstance,hν,?_⟩
  intro φ
  have hφ := hν.gaussian.hasGaussianLaw_eval φ
  have hi := integral_exp_I_mul_of_hasGaussianLaw hφ (hν.centered φ)
  rw [←covariance_self hφ.aemeasurable,hν.covariance_eq'] at hi
  have he : (fun T : PlaneField=>cis (T φ))=fun T=>cexp (I*(T φ:ℂ)) := by
    funext T;unfold cis;rw [mul_comm]
  change (∫ T : PlaneField,cexp (I*(T φ:ℂ))∂ν)=_ at hi
  rw [he,hi]
  unfold charGaussian
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  dsimp [points]
  ring

/-- Any complete Gaussian kernel on a geometrically admissible plane
complement equals the intrinsic zero extension translated by its full
distributional mean. -/
theorem plane_gaussian_law_eq {V : Window} (hV : ZBAdmissible V)
    {K : Measure PlaneField} [IsProbabilityMeasure K] (M : PlaneField)
    (hK : ∀ φ : PlaneTest,K.map (fun T=>T φ)=gaussianReal (M φ) (greenCov (points V) φ φ).toNNReal) :
    ∃ ν : Measure PlaneField,IsProbabilityMeasure ν ∧ IsZBGFFExtOn V ⊤ id ν ∧
      K=ν.map (fun T=>T+M) := by
  obtain ⟨ν,hν,hZ,hChar⟩ := exists_plane_ambient_zb_law hV
  letI := hν
  haveI : IsProbabilityMeasure (ν.map (fun T=>T+M)) := inferInstance
  refine ⟨ν,hν,hZ,?_⟩
  apply fld_measure_eq_of_comb_char
  intro c
  let φ := comb (⊤:Window) c
  change (∫ T,cis (T φ)∂K)=_
  rw [ambient_shift_char hChar]
  have he := hK φ
  have hCov : 0≤greenCov (points V) φ φ := by
    change 0≤QuantumZipper.zeroGFFTestCov V φ φ
    rw [←hZ.covariance_eq' φ φ]
    rw [covariance_self (hZ.gaussian.hasGaussianLaw_eval φ).aemeasurable]
    exact variance_nonneg _ _
  have hMeas : Measurable (fun T : PlaneField=>T φ) := measurable_distOn_apply φ
  rw [←integral_map hMeas.aemeasurable continuous_cis.measurable.aestronglyMeasurable,he]
  have h := charFun_gaussianReal (μ:=M φ) (v:=(greenCov (points V) φ φ).toNNReal) 1
  rw [charFun_apply_real] at h
  simp at h
  rw [Real.coe_toNNReal _ hCov] at h
  simpa [charGaussian,cis,mul_comm Complex.I] using h

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open N30_2MultiplierRiesz N30_2EnergyDistribution

/-- Riesz representatives are linear as a function of the actual
ambient smooth test, as follows from the distributional energy pairing. -/
def testVectorLin {U : Opens ℂ} (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U) :
    TestOn U →ₗ[ℝ] gradClosure U (zeroSpace U) where
  toFun := testVector
  map_add' φ ψ := by
    apply ext_inner_right ℝ
    intro v
    change ⟪testVector (φ+ψ),v⟫=⟪testVector φ+testVector ψ,v⟫
    rw [inner_add_left]
    change energyDist hUne hU v (φ+ψ)=energyDist hUne hU v φ+energyDist hUne hU v ψ
    rw [map_add]
  map_smul' c φ := by
    apply ext_inner_right ℝ
    intro v
    rw [RingHom.id_apply,real_inner_smul_left]
    change energyDist hUne hU v (c • φ)=c*energyDist hUne hU v φ
    rw [map_smul,smul_eq_mul]

/-- A projection onto the closed span of a collar's actual smooth
field tests is approached by a sequence of individual collar tests. -/
theorem exists_collar_approx {U Y : Opens ℂ} (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U) (hYU : Y≤U)
    {v : gradClosure U (zeroSpace U)} (hv : v∈(collarNull U (Y:Set ℂ))ᗮ) :
    ∃ f : ℕ→TestOn Y,Tendsto (fun n=>testVector (testIncl Y U (f n))) atTop (𝓝 v) := by
  let T := (testVectorLin hUne hU).comp (testIncl Y U).toLinearMap
  have hRange : (Set.range T)=testVector '' {φ : TestOn U|tsupport φ⊆(Y:Set ℂ)} := by
    ext w
    constructor
    · rintro ⟨φ,rfl⟩
      refine ⟨testIncl Y U φ,?_,rfl⟩
      change tsupport (⇑(testIncl Y U φ))⊆(Y:Set ℂ)
      rw [coe_testIncl hYU]
      exact φ.tsupport_subset
    · rintro ⟨φ,hφ,rfl⟩
      let ψ : TestOn Y := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
      refine ⟨ψ,?_⟩
      change testVector (testIncl Y U ψ)=testVector φ
      congr 1
      ext z
      rw [coe_testIncl hYU]
      rfl
  have hS : Submodule.span ℝ (testVector '' {φ : TestOn U|tsupport φ⊆(Y:Set ℂ)})=LinearMap.range T := by
    rw [←hRange]
    change Submodule.span ℝ (↑(LinearMap.range T):Set (gradClosure U (zeroSpace U)))=_
    exact Submodule.span_coe _
  unfold collarNull at hv
  rw [hS,Submodule.orthogonal_orthogonal_eq_closure] at hv
  obtain ⟨g,hg,hlim⟩ := mem_closure_iff_seq_limit.1 hv
  choose f hf using hg
  refine ⟨f,?_⟩
  change Tendsto (fun n=>T (f n)) atTop (𝓝 v)
  simpa only [hf] using hlim

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1
open N30_2CompletedMultiplier N30_2MultiplierRiesz N30_2EnergyDistribution

/-- A multiplier equal to one on the support of an energy vector leaves
its energy pairing with every other vector unchanged. -/
theorem inner_mulGrad_of_supported {U : Opens ℂ} (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {χ : ℂ→ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχK : HasCompactSupport (fderiv ℝ χ))
    {P : ℝ} (hP : 0≤P) (hval : ∀ z,|χ z|≤P) {B : Set ℂ} (hone : EqOn χ (fun _=>1) B)
    {v : gradClosure U (zeroSpace U)} (hv : v∈supportedEnergy U B)
    (w : gradClosure U (zeroSpace U)) : ⟪v,mulGrad U χ hχ w⟫=⟪v,w⟫ := by
  let S := ((zsSub ((U:Set ℂ)∩B)).comap (zsSub U).subtype).map (gradLin U)
  have hS : (S:Set _)⊆{v : gradClosure U (zeroSpace U)|⟪v,mulGrad U χ hχ w⟫=⟪v,w⟫} := by
    rintro _ ⟨f,hf,rfl⟩
    change f.1∈zeroSpace ((U:Set ℂ)∩B) at hf
    obtain ⟨Ω,_,Q,Z,hQ,hZ⟩ := GFFExist.exists_wholePlaneGFF
    letI := hQ
    have he : testVector (cmTestOn f)=gradLin U f := Subtype.ext (zbRiesz_cmTestOn hZ hU f)
    change ⟪gradLin U f,mulGrad U χ hχ w⟫=⟪gradLin U f,w⟫
    rw [←he,inner_mulGrad_test hUne hU hχ hχK hP hval]
    have hcut : cutoffTest χ hχ (cmTestOn f)=cmTestOn f := by
      ext z
      change χ z*cmTestOn f z=cmTestOn f z
      by_cases hz : z∈B
      · rw [hone hz,one_mul]
      · have hzero : cmTestOn f z=0 := image_eq_zero_of_notMem_tsupport (fun h=>hz (hf.2.2 (tsupport_cmTest_subset f.2 h)).2)
        rw [hzero,mul_zero]
    rw [hcut]
  have hc : IsClosed {v : gradClosure U (zeroSpace U)|⟪v,mulGrad U χ hχ w⟫=⟪v,w⟫} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  exact closure_minimal hS hc hv

/-- Restricting a completed ambient energy to a smooth compactly
supported common interior, and embedding it in the other ambient
energy, transports the corresponding compact-test Riesz vectors. -/
def localEnergyTransport {U V A : Opens ℂ} (hAU : A≤U) (hAV : A≤V)
    (χ : ℂ→ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) :
    gradClosure V (zeroSpace V)→L[ℝ] gradClosure U (zeroSpace U) :=
  (inclEnergy hAU).toContinuousLinearMap.comp ((inclEnergy hAV).toContinuousLinearMap.adjoint.comp (mulGrad V χ hχ))

/-- On a compactly supported inner residual energy, the adjoint of
localization is just the other ambient isometric inclusion. -/
theorem localEnergyTransport_adjoint_supported {U V A : Opens ℂ} (hAU : A≤U) (hAV : A≤V)
    (hVne : (V:Set ℂ).Nonempty) (hV : ZBAdmissible V)
    {χ : ℂ→ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχK : HasCompactSupport (fderiv ℝ χ))
    {P : ℝ} (hP : 0≤P) (hval : ∀ z,|χ z|≤P) {B : Set ℂ} (hone : EqOn χ (fun _=>1) B)
    {v : gradClosure A (zeroSpace A)} (hv : inclEnergy hAV v∈supportedEnergy V B) :
    (localEnergyTransport hAU hAV χ hχ).adjoint (inclEnergy hAU v)=inclEnergy hAV v := by
  unfold localEnergyTransport
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_adjoint]
  have he : (inclEnergy hAU).toContinuousLinearMap.adjoint (inclEnergy hAU v)=v := by
    apply ext_inner_left ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (inclEnergy hAU).inner_map_map w v
  rw [he]
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm]
  change ⟪inclEnergy hAV v,mulGrad V χ hχ w⟫=⟪w,inclEnergy hAV v⟫
  rw [inner_mulGrad_of_supported hVne hV hχ hχK hP hval hone hv,real_inner_comm]

/-- Common compact tests are transported exactly by the adjoint of
the local energy map. -/
theorem localEnergyTransport_adjoint_test {U V A : Opens ℂ} (hAU : A≤U) (hAV : A≤V)
    (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U)
    (hVne : (V:Set ℂ).Nonempty) (hV : ZBAdmissible V) (hAne : (A:Set ℂ).Nonempty)
    {χ : ℂ→ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχK : HasCompactSupport (fderiv ℝ χ))
    {P : ℝ} (hP : 0≤P) (hval : ∀ z,|χ z|≤P) (hχA : tsupport χ⊆(A:Set ℂ))
    (φ : TestOn U) (ψ : TestOn V) (hφA : tsupport φ⊆(A:Set ℂ)) (hψA : tsupport ψ⊆(A:Set ℂ))
    (hφψ : (φ:ℂ→ℝ)=ψ) (hone : EqOn χ (fun _=>1) (tsupport ψ)) :
    (localEnergyTransport hAU hAV χ hχ).adjoint (testVector φ)=testVector ψ := by
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
  unfold localEnergyTransport
  simp only [ContinuousLinearMap.comp_apply]
  have hRange : mulGrad V χ hχ w∈LinearMap.range (inclEnergy hAV).toLinearMap := by
    rw [←supportedEnergy_eq_range hAV]
    exact mulGrad_mem_supported_of_compact_deriv hVne hV hχ hχK hP hval hχA w
  obtain ⟨u,hu⟩ := hRange
  change inclEnergy hAV u=mulGrad V χ hχ w at hu
  have hAdj : (inclEnergy hAV).toContinuousLinearMap.adjoint (mulGrad V χ hχ w)=u := by
    rw [←hu]
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (inclEnergy hAV).inner_map_map y u
  rw [hAdj]
  rw [real_inner_comm (testVector ψ) w]
  change ⟪testVector φ,inclEnergy hAU u⟫=⟪testVector ψ,w⟫
  rw [inner_inclEnergy_local hUne hU hAne hAU φ hφA]
  have hlocal : localTest φ hφA=localTest ψ hψA := by
    ext z
    exact congrFun hφψ z
  rw [hlocal,←inner_inclEnergy_local hVne hV hAne hAV ψ hψA,hu,inner_mulGrad_test hVne hV hχ hχK hP hval]
  have he : cutoffTest χ hχ ψ=ψ := by
    ext z
    change χ z*ψ z=ψ z
    by_cases hz : z∈tsupport ψ
    · rw [hone hz,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  rw [he]

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Sample the new entire field conditional on the retained collar and
interior observation. The target field marginal is exactly the desired
new marginal, and the joint retained path/observation law is preserved. -/
theorem resample_retained {R X Y Z : Type} [MeasurableSpace R] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableEq Y] [StandardBorelSpace Z] [Nonempty Z]
    {Q : Measure (R×X)} [IsProbabilityMeasure Q] {P : Measure Z} [IsProbabilityMeasure P]
    {H : X→Y} {G : Z→Y} (hH : Measurable H) (hG : Measurable G)
    (hLaw : Q.map (H ∘ Prod.snd)=P.map G) :
    ∃ J : Measure (R×Z),IsProbabilityMeasure J ∧ J.map Prod.snd=P ∧
      J.map (fun z=>(z.1,G z.2))=Q.map (fun z=>(z.1,H z.2)) := by
  let κ := condDistrib id G P
  let η : Kernel (R×X) Z := κ.comap (H ∘ Prod.snd) (hH.comp measurable_snd)
  let C := Q ⊗ₘ η
  let I (z : (R×X)×Z) := (z.1.1,z.2)
  have hI : Measurable I := measurable_fst.fst.prodMk measurable_snd
  have hC : IsProbabilityMeasure C := inferInstance
  let J := C.map I
  have hκ : P.map G ⊗ₘ κ=P.map (fun z=>(G z,z)) := compProd_map_condDistrib hG.aemeasurable measurable_id.aemeasurable
  have hS : ∀ᵐ z∂P.map G,∀ᵐ w∂κ z,G w=z := by
    let S : Set (Y×Z) := {z|G z.2=z.1}
    have hSm : MeasurableSet S := measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst
    apply (Measure.ae_compProd_iff hSm).1
    rw [hκ]
    exact (ae_map_iff (hG.prodMk measurable_id).aemeasurable hSm).2 (ae_of_all _ fun _=>rfl)
  have hM : ∀ᵐ z∂C,G z.2=H z.1.2 := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hG.comp measurable_snd) (hH.comp measurable_fst.snd))
    have hAE := ae_of_ae_map (hH.comp measurable_snd).aemeasurable (hLaw.symm ▸ hS)
    filter_upwards [hAE] with z hz
    exact hz
  refine ⟨J,(Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance,?_,?_⟩
  · change (C.map I).map Prod.snd=P
    rw [Measure.map_map measurable_snd hI]
    change C.map Prod.snd=P
    ext B hB
    rw [Measure.map_apply measurable_snd hB,Measure.compProd_apply (measurable_snd hB)]
    have he (z : R×X) : η z (Prod.mk z ⁻¹' (Prod.snd ⁻¹' B))=κ (H z.2) B := by rw [Kernel.comap_apply];rfl
    simp_rw [he]
    change (∫⁻ z,κ ((H∘Prod.snd) z) B∂Q)=P B
    rw [←lintegral_map (κ.measurable_coe hB) (hH.comp (measurable_snd : Measurable (Prod.snd : R×X→X))),hLaw]
    have hh := congrArg (fun ν : Measure (Y×Z)=>ν (Prod.snd ⁻¹' B)) hκ
    have hm : Measurable (fun z : Z=>(G z,z)) := hG.prodMk measurable_id
    rw [Measure.compProd_apply (measurable_snd hB),Measure.map_apply hm (measurable_snd hB)] at hh
    exact hh
  · change (C.map I).map _=_
    have hG' : Measurable (fun z : R×Z=>(z.1,G z.2)) := measurable_fst.prodMk (hG.comp measurable_snd)
    rw [Measure.map_map hG' hI]
    have he : (fun z : (R×X)×Z=>(z.1.1,G z.2))=ᵐ[C] fun z=>(z.1.1,H z.1.2) := hM.mono fun z hz=>Prod.ext rfl hz
    change C.map (fun z=>(z.1.1,G z.2))=_
    rw [Measure.map_congr he]
    change C.map ((fun z : R×X=>(z.1,H z.2)) ∘ Prod.fst)=_
    have hH' : Measurable (fun z : R×X=>(z.1,H z.2)) := measurable_fst.prodMk (hH.comp measurable_snd)
    rw [←Measure.map_map hH' measurable_fst]
    rw [show C.map Prod.fst=Q from Measure.fst_compProd Q η]

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1

/-- Weighting an arbitrary source by a density of one observed marginal
has exactly the corresponding weighted marginal. -/
theorem map_withDensity_read {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {H : Ω→X} (hH : Measurable H)
    {d : X→ℝ≥0∞} (hd : Measurable d) :
    (P.withDensity (d∘H)).map H=(P.map H).withDensity d := by
  ext A hA
  rw [Measure.map_apply hH hA,withDensity_apply _ (hH hA),withDensity_apply _ hA,
    setLIntegral_map hA hd hH]
  rfl

/-- The Radon-Nikodym tilt of the original source by a probability
observation marginal is a probability measure on the original source. -/
theorem tilt_to_observation {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {H : Ω→X} (hH : Measurable H)
    [SigmaFinite (P.map H)] {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : ν≪P.map H) :
    let d := ν.rnDeriv (P.map H)
    let Q := P.withDensity (d∘H)
    IsProbabilityMeasure Q ∧ Q.map H=ν ∧ Q≪P := by
  intro d Q
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hQ : Q.map H=ν := by
    rw [map_withDensity_read hH hd]
    exact Measure.withDensity_rnDeriv_eq _ _ hν
  have hprob : IsProbabilityMeasure (Q.map H) := hQ.symm ▸ inferInstance
  exact ⟨(Measure.isProbabilityMeasure_map_iff hH.aemeasurable).1 hprob,hQ,
    withDensity_absolutelyContinuous _ _⟩

end IGBlueprint.Lib.N22_1
end
