import IGBlueprint.Lib.N22_1CommonGaussian
import IGBlueprint.Lib.N22_1GaussianRegressionGiven

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
open LQGMetric LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- An orthogonal Gaussian residual is independent of the actual
distribution-valued observation, with any deterministic mean retained. -/
theorem gaussian_residual_indep_field {Ω I : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : I→Ω→ℝ}
    (hX : IsGaussianProcess X P) (hc : ∀ i,P[X i]=0)
    (hX2 : ∀ i,MemLp (X i) 2 P) {Y : Window} {H : Ω→Fld Y}
    (j : Test Y→I) (m : Test Y→ℝ)
    (hH : ∀ ω φ,H ω φ=X (j φ) ω+m φ)
    {u : Lp ℝ 2 P} (hu : u∈gaussSpace X hX2)
    (ho : ∀ φ,⟪u,(hX2 (j φ)).toLp (X (j φ))⟫=0) :
    ∃ E : Ω→ℝ,Measurable E ∧ (E=ᵐ[P] fun ω=>u ω) ∧
      IndepFun H E P ∧ P.map E=gaussianReal 0 (‖u‖^2).toNNReal := by
  have hInd := indepFun_of_inner_eq_zero hX hc hX2 (fun _ : Unit=>u) (fun _=>hu) j (fun _ l=>ho l)
  let A (f : Test Y→ℝ) (φ : Test Y) := f φ+m φ
  have hA : Measurable A := measurable_pi_iff.2 fun φ=>(measurable_pi_apply φ).add_const _
  have hI := hInd.comp (measurable_pi_apply ()) hA
  have he : A∘(fun ω φ=>X (j φ) ω)=fun ω φ=>H ω φ := by
    funext ω φ
    exact (hH ω φ).symm
  rw [he] at hI
  have hI' : IndepFun (fun ω=>u ω) H P := by
    rw [IndepFun_iff_Indep] at hI ⊢
    simp only [DistOn.measurableSpace,MeasurableSpace.comap_comp]
    change Indep (MeasurableSpace.comap (fun ω=>u ω) inferInstance)
      (MeasurableSpace.comap (fun ω φ=>H ω φ) MeasurableSpace.pi) P at hI
    exact hI
  have hU := isCGauss_of_mem_gaussSpace hX hc hX2 hu
  have hLaw : P.map (fun ω=>u ω)=gaussianReal 0 (‖u‖^2).toNNReal := by
    have hCov := covariance_eq_inner u (Lp.memLp u) hU.2
    rw [Lp.toLp_coeFn,real_inner_self_eq_norm_sq] at hCov
    rw [hU.1.map_eq_gaussianReal,hU.2,←covariance_self hU.1.aemeasurable,hCov]
  have hm : AEMeasurable (fun ω=>u ω) P := (Lp.aestronglyMeasurable _).aemeasurable
  let E := hm.mk (fun ω=>u ω)
  exact ⟨E,hm.measurable_mk,hm.ae_eq_mk.symm,
    (hI'.congr hm.ae_eq_mk EventuallyEq.rfl).symm,
    (Measure.map_congr hm.ae_eq_mk.symm).trans hLaw⟩

end IGBlueprint.Lib.N22_1
