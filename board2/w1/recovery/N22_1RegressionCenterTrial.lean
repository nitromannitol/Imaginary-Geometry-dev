import IGBlueprint.Lib.N22_1ConditionalProjection
import IGBlueprint.Lib.N21_2ConditionalGaussian
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import IGBlueprint.Lib.N22_1AmbientResidual
import IGBlueprint.Lib.N22_1CollarTransport
import IGBlueprint.Lib.N22_1CenterVariance
import IGBlueprint.Lib.N21_3CenterReal
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.Lib.N22_1CenterIntensity

noncomputable section
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace Complex
open scoped ENNReal RealInnerProductSpace Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2ZeroBoundaryIso N30_2MultiplierRiesz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Opens ℂ} {h : Ω→DistOn U}

/-- Conditioning a centered Dirichlet Gaussian on a family of actual
field tests is Hilbert-space regression: the orthogonal component is
independent Gaussian noise, and the projection is observed. -/
theorem gaussian_regression_char (hh : IsZeroBoundaryGFF U h P) (hU : ZBAdmissible U)
    {J : Type*} (φ : J→TestOn U) (v : gradClosure U (zeroSpace U)) :
    let G := MeasurableSpace.comap (fun ω j=>h ω (φ j)) MeasurableSpace.pi
    letI : MeasurableSpace Ω := mΩ
    let S := (Submodule.span ℝ (Set.range fun j=>testVector (φ j))).topologicalClosure
    letI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let w := S.starProjection v
    condExp G P (fun ω=>cis (zbIso hh hU v ω))=ᵐ[P]
      fun ω=>charGaussian (zbIso hh hU w ω) ‖v-w‖^2 := by
  intro G S w
  letI : MeasurableSpace Ω := mΩ
  letI : CompleteSpace ↥S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let X := zbIso hh hU
  let H (ω : Ω) := fun j=>h ω (φ j)
  have hH : Measurable H := measurable_pi_iff.2 fun j=>(measurable_distOn_apply (φ j)).comp hh.measurable
  have hG : G ≤ mΩ := hH.comap_le
  have hw : w∈S := S.starProjection_apply_mem v
  have hres : v-w∈Sᗮ := S.sub_starProjection_mem_orthogonal v
  have hind : IndepFun (fun ω=>X (v-w) ω) H P := by
    have h := zbIso_indep_tests hh hU (fun _ : Unit=>v-w) φ (fun _ j=>
      (Submodule.mem_orthogonal' _ _).1 hres _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j,rfl⟩)))
    exact h.comp (measurable_pi_apply ()) measurable_id
  have hPred : AEStronglyMeasurable[G] (fun ω=>X w ω) P := obs_projection_measurable hh hU φ hw
  have hC := isCGauss_of_mem_gaussSpace hh.process.gaussian hh.process.centered (memLp_eval hh)
    (zbIso_mem_gaussSpace hh hU (v-w))
  let Y := fun ω=>X (v-w) ω
  have hYm : AEMeasurable Y P := (Lp.aestronglyMeasurable _).aemeasurable
  let Y' := hYm.mk Y
  have hY'm : Measurable Y' := hYm.measurable_mk
  have hind' : IndepFun Y' H P := hind.congr hYm.ae_eq_mk EventuallyEq.rfl
  have hYi : (∫ ω,cis (Y ω)∂P)=charGaussian 0 ‖v-w‖^2 := by
    have hCov : cov[Y,Y;P]=‖v-w‖^2 := by
      have he := covariance_eq_inner (X (v-w)) (Lp.memLp (X (v-w))) hC.2
      rw [Lp.toLp_coeFn,real_inner_self_eq_norm_sq,X.norm_map] at he
      exact he
    have hi := integral_exp_I_mul_of_hasGaussianLaw hC.1 hC.2
    rw [←covariance_self hC.1.aemeasurable,hCov] at hi
    change (∫ ω,cis (Y ω)∂P)=_
    simp only [cis,charGaussian,Complex.ofReal_zero,mul_zero,zero_sub,Complex.ofReal_exp]
    simpa [mul_comm Complex.I] using hi
  have hYobs : Measurable[observed Y'] (fun ω=>cis (Y' ω)) :=
    continuous_cis.measurable.comp (Measurable.of_comap_le le_rfl)
  have hCE := condExp_indep_eq hY'm.comap_le hG hYobs.stronglyMeasurable (show Indep (observed Y') G P from hind')
  have hCeq : condExp G P (fun ω=>cis (Y ω))=ᵐ[P] fun _=>charGaussian 0 ‖v-w‖^2 := by
    have he : (fun ω=>cis (Y ω))=ᵐ[P] fun ω=>cis (Y' ω) := hYm.ae_eq_mk.mono fun _ h=>congrArg cis h
    rw [←integral_congr_ae he,hYi] at hCE
    exact (condExp_congr_ae he).trans hCE
  have hPred' : AEStronglyMeasurable[G] (fun ω=>cis (X w ω)) P := continuous_cis.comp_aestronglyMeasurable hPred
  have hres' : AEStronglyMeasurable (fun ω=>cis (Y ω)) P := continuous_cis.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hPred'' := hPred'.mono hG le_rfl
  have hInt : Integrable (fun ω=>cis (X w ω)*cis (Y ω)) P :=
    Integrable.of_bound (hPred''.mul hres') 1 (ae_of_all _ fun ω=>by simp [norm_mul,norm_cis])
  have hYi' : Integrable (fun ω=>cis (Y ω)) P := Integrable.of_bound hres' 1 (ae_of_all _ fun _=>by simp [norm_cis])
  have hsum : (fun ω=>cis (X v ω))=ᵐ[P] fun ω=>cis (X w ω)*cis (Y ω) := by
    have he : X v=X w+X (v-w) := by rw [←map_add,add_sub_cancel_comm]
    rw [he]
    filter_upwards [Lp.coeFn_add (X w) (X (v-w))] with ω hω
    rw [hω,cis_add]
    rfl
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hPred' hInt hYi'
  refine (condExp_congr_ae hsum).trans (hpull.trans ?_)
  filter_upwards [hCeq] with ω hω
  simp only [ContinuousLinearMap.mul_apply',hω]
  unfold cis charGaussian
  rw [←Complex.exp_add]
  congr 1
  ring

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open N30_2CompletedMultiplier N30_2MultiplierRiesz N30_2AmbientCov N30_2EnergyDistribution

/-- Moving a smooth compact multiplier to the ambient test in an energy
pairing is valid even when the test crosses the removed trace. -/
theorem inner_ambientVector_mulGrad {U V : Opens ℂ} (hU : ZBAdmissible U)
    (hVU : V≤U) (hVne : (V:Set ℂ).Nonempty) {χ : ℂ→ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχK : HasCompactSupport (fderiv ℝ χ))
    {P : ℝ} (hP : 0≤P) (hval : ∀ z,|χ z|≤P) (φ : TestOn U)
    (v : gradClosure V (zeroSpace V)) :
    ⟪ambientVector V φ,mulGrad V χ hχ v⟫=⟪ambientVector V (cutoffTest χ hχ φ),v⟫ := by
  refine (denseRange_gradLin V).induction_on v ?_ (fun f=>?_)
  · exact isClosed_eq (continuous_const.inner (mulGrad V χ hχ).continuous) (continuous_const.inner continuous_id)
  · rw [actual_mulGrad_test hVne (zbAdmissible_mono hVU hU) hχ hχK hP hval]
    change ⟪ambientRiesz V φ,gradFeat V (testMul V χ hχ f)⟫=⟪ambientRiesz V (cutoffTest χ hχ φ),gradFeat V f⟫
    have hp := exists_pos_energy_zeroSpace_m7d V.isOpen hVne
    rw [inner_ambientRiesz_gradFeat hU hVU hp φ (testMul V χ hχ f).2,
      inner_ambientRiesz_gradFeat hU hVU hp _ f.2]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by change χ z*f.1 z*φ z=f.1 z*(χ z*φ z);ring

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 LQGMetric

/-- The real center is exactly the evaluation of the full prescribed
mean on a fixed exterior unit test, with its absolute integer retained. -/
theorem center_mean_absolute {e : PlaneRay} {s R δ : ℝ} (p : Seed)
    (hR : 0<R) (hδ : δ<R⁻¹) (hK : e.trace s⊆closedBall (0:ℂ) R)
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (ψ : TestOn puncPlane) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0)
    (hrad : ∀ (c : Circle) (z : ℂ),ψ (c*z)=ψ z)
    {M : PlaneField} (hM : Represents M (e.outside s) (e.mean p s)) :
    M (planeTest ψ)=centerValue e p s := by
  have hB := (closedBall_subset_ball hδ).trans (recipBall_of_trace_subset hR hK hf)
  have h := apply_fixed hf p hB ψ hsupp hrad (n:=0) (by simpa using hM)
  simpa [centerValue,hψ1] using h

/-- The actual real center process stopped on a continuous absolute ray
has a continuous real version, without a circle-valued lift. -/
theorem continuous_absolute_center (p : Seed) {e : PlaneRay} (he : e∈N20_0.planeCont) :
    Continuous (centerValue e p) := by
  have hV : Continuous e.V := he.1.1.add he.2
  rw [show centerValue e p=(fun u=>p.C+cc p*e.U u+uu p*e.V u+p.b*u-π*p.σ) from
    funext (centerValue_explicit p e)]
  exact (((continuous_const.add (he.1.1.const_mul _)).add (hV.const_mul _)).add (continuous_id.const_mul _)).sub continuous_const

/-- The exterior unit-test conditional law is exactly the real center
with its deterministic variance constant minus observed capacity. -/
theorem given_absolute_center {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {R : Ω→PlaneRay} {F : Ω→PlaneField} {A : Ω→H} {t : Ω→ℝ}
    {K : Kernel H PlaneField} [IsMarkovKernel K] {M : Ω→PlaneField}
    (p : Seed) {B r δ : ℝ} (hB : 0<B) (hr : 0<r) (hrB : r≤B⁻¹)
    (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) (z : ℂ),ψ (c*z)=ψ z)
    (hGeom : ∀ᵐ x∂P,(R x).trace (t x)⊆closedBall (0:ℂ) B ∧
      IsClosed ((R x).trace (t x)) ∧ reciprocalDisk ((R x).trace (t x)) (t x) ((R x).inv (t x)))
    (hGiven : Given P A F K)
    (hG : ∀ᵐ x∂P,(K (A x)).map (fun T=>T (planeTest ψ))=
      gaussianReal (M x (planeTest ψ)) (greenCov ((R x).outside (t x)) (planeTest ψ) (planeTest ψ)).toNNReal)
    (hM : ∀ᵐ x∂P,Represents (M x) ((R x).outside (t x)) ((R x).mean p (t x))) :
    let L := K.map (fun T=>T (planeTest ψ))
    Given P A (fun x=>F x (planeTest ψ)) L ∧
      ∀ᵐ x∂P,L (A x)=gaussianReal (centerValue (R x) p (t x))
        (greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-t x).toNNReal := by
  intro L
  have hm : Measurable (fun T : PlaneField=>T (planeTest ψ)) := measurable_distOn_apply _
  have hg : Given P A (fun x=>F x (planeTest ψ)) (fun x=>(K x).map (fun T=>T (planeTest ψ))) := N29_2.given_comp_output hGiven hm
  refine ⟨N20_0.given_kernel_congr hg (ae_of_all _ fun z=>(Kernel.map_apply _ hm z).symm),?_⟩
  filter_upwards [hGeom,hG,hM] with x hx hG' hM'
  rw [show L (A x)=(K (A x)).map (fun T=>T (planeTest ψ)) from Kernel.map_apply _ hm _,hG',
    center_mean_absolute p hB (hδr.trans_le hrB) hx.1 hx.2.2 ψ hψ1 hsupp hrad hM',
    center_variance hB hr hrB hδ hδr hx.1 hx.2.1 hx.2.2 ψ hψ0 hψ1 hsupp hrad]

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- On a sigma-finite entrance intensity, forgetting a stopped history
while retaining its conditional Gaussian center preserves that
Gaussian kernel. No finite disintegration hypothesis is needed. -/
theorem center_given_coarsen {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {A : Ω→H} {F N : Ω→ℝ}
    (K : Kernel H ℝ) [IsMarkovKernel K] (hG : Given P A F K)
    {T : H→ℝ} (hT : Measurable T) (hN : N=ᵐ[P] T∘A) {v : ℝ≥0}
    (hK : ∀ᵐ x∂P,K (A x)=gaussianReal (N x) v) :
    Given P N F (fun n=>gaussianReal n v) := by
  have hNm : AEMeasurable N P := (hT.comp_aemeasurable hG.1).congr hN.symm
  have hφ : Measurable (fun n : ℝ=>gaussianReal n v) := by
    exact measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
  refine ⟨hNm,hG.2.1,hφ.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro B C hB hC
  have hRect := hG.2.2.2.2 (T⁻¹' B) C (hT hB) hC
  have he : {x|N x∈B ∧ F x∈C}=ᵐ[P] {x|A x∈T⁻¹' B ∧ F x∈C} := by
    filter_upwards [hN] with x hx
    apply propext
    change N x=T (A x) at hx
    change (N x∈B ∧ F x∈C)↔(T (A x)∈B ∧ F x∈C)
    rw [hx]
  rw [measure_congr he,hRect]
  have hr : N⁻¹' B=ᵐ[P] A⁻¹' (T⁻¹' B) := hN.mono fun x hx=>by apply propext;change N x=T (A x) at hx;change N x∈B↔T (A x)∈B;rw [hx]
  rw [Measure.restrict_congr_set hr]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hK] with x hx
  rw [hx]

end IGBlueprint.Lib.N22_1
end
