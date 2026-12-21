import IGBlueprint.Lib.N22_1ConditionalProjection
import IGBlueprint.Lib.N21_2ConditionalGaussian
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

set_option autoImplicit false
noncomputable section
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
