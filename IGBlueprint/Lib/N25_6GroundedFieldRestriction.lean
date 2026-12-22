import IGBlueprint.Lib.N25_6GroundedKernel
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N22_1MarkovCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib LQGMetric N22_1 N25_2 InteractingSLE.GFF

/-- The literal characteristic function of a proper Gaussian field on
any Greenian window, including a centered surviving domain. -/
theorem proper_gff_char {A : Window} (hA : ZBAdmissible A)
    {m : ℂ→ℝ} (hm : LocallyIntegrableOn m (points A)) (φ : Test A) :
    (∫ f,cis (f φ)∂gffLaw A m)=
      charGaussian (∫ z,m z*φ z) (greenCov (points A) φ φ) := by
  let P:=gffLaw A m
  letI : IsProbabilityMeasure P:=isProbabilityMeasure_gffLaw hA hm
  let X (f:Fld A):=f-regular A m
  have hX : IsZeroBoundaryGFF A X P:=isZeroBoundaryGFF_gffLaw hA hm
  have hchar : (∫ f,cis (X f φ)∂P)=charGaussian 0 (greenCov (points A) φ φ) := by
    have hGauss := hX.process.gaussian.hasGaussianLaw_eval φ
    have hi := InteractingSLE.GFF.integral_exp_I_mul_of_hasGaussianLaw hGauss (hX.process.centered φ)
    rw [←covariance_self hGauss.aemeasurable,hX.process.covariance_eq φ φ] at hi
    have he : (fun f:Fld A=>cis (X f φ))=fun f=>Complex.exp (Complex.I*(X f φ:ℂ)) := by
      funext f
      unfold cis
      rw [mul_comm]
    rw [he,hi]
    unfold charGaussian
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    dsimp [points]
    ring
  have he (f:Fld A) : cis (f φ)=cis (∫ z,m z*φ z)*cis (X f φ) := by
    rw [←N21_2.cis_add]
    congr 1
    change f φ=(∫ z,m z*φ z)+(f φ-regular A m φ)
    rw [regular_apply hm];ring
  rw [integral_congr_ae (ae_of_all _ he),integral_const_mul,hchar]
  unfold cis charGaussian
  rw [←Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_zero]
  ring

/-- Restrict the full ambient conditional character to the actual
surviving window and identify its law with the grounded harmonic
representative. No selection of a measurable representative as the
past varies is needed for this pointwise fiber identity. -/
theorem grounded_character_restriction {U A : Window} (hU : ZBAdmissible U) (hAU : A≤U)
    {M : Fld U} {g : ℂ→ℝ} (hg : Harmonic (points A) g)
    (hRep : Represents M (points A) g) {ν : Measure (Fld U)} [IsProbabilityMeasure ν]
    (hchar : ∀ φ : Test U,(∫ f,cis (f φ)∂ν)=
      charGaussian (M φ) (greenCov (points A) φ φ)) :
    ν.map (restrictField A)=gffLaw A g := by
  have hA := zbAdmissible_mono hAU hU
  have hgm : LocallyIntegrableOn g (points A) :=
    (continuousOn_of_harmonic hg).locallyIntegrableOn A.isOpen.measurableSet
  letI : IsProbabilityMeasure (gffLaw A g):=isProbabilityMeasure_gffLaw hA hgm
  letI : IsProbabilityMeasure (ν.map (restrictField A)) :=
    (Measure.isProbabilityMeasure_map_iff (N25_2.measurable_restrictField hAU).aemeasurable).2 inferInstance
  apply fld_measure_eq_of_char
  intro φ
  rw [proper_gff_char hA hgm φ,integral_map (N25_2.measurable_restrictField hAU).aemeasurable
    (show Measurable (fun T : Fld A=>cis (T φ)) from
      (show Measurable cis from by unfold cis;fun_prop).comp (measurable_distOn_apply φ)).aestronglyMeasurable]
  simp_rw [N2_3R.restrictField_apply hAU]
  rw [hchar (asTest U φ)]
  have he : (asTest U φ:ℂ→ℝ)=φ := by
    funext z
    have hex : ∃ ψ : Test U,∀ z,ψ z=(φ:ℂ→ℝ) z :=
      ⟨⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans hAU⟩,fun _=>rfl⟩
    exact Classical.epsilon_spec hex z
  have hsupport : tsupport (asTest U φ)⊆points A := by rw [he];exact φ.tsupport_subset
  rw [hRep _ hsupport,he]

end IGBlueprint.Lib.N25_6
