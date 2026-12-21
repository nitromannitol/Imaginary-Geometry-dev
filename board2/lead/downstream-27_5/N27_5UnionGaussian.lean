import IGBlueprint.Lib.N27_5IndividualSplit
import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N30_2RecordedMean
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N22_1ProperFieldMarginal
import IGBlueprint.Lib.N25_5BankMoments

/-! Restore the actual union mean in its smaller observed law.
Conditionalization determines an entire ambient Gaussian
distribution, which restricts to the genuine Dirichlet field on the
actual union survivor with its harmonic mean. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N27_5UnionGaussian
open N22_1

/-- The absolute split's recorded mean restores the conditional
character of the original field on the same observation sigma
algebra. -/
theorem absolute_split_green {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G≤mΩ)
    {b : Background} (hAbs : b.gauge=.absolute)
    {h M : Ω→Fld b.U} {A : Ω→Window} (hh : AEMeasurable h P)
    (hS : SplitMean b P G h A M) : GreenGiven P G h M (points∘A) := by
  obtain ⟨hA,hM,hKnown,_,hNoise⟩ := hS
  have hRecorded : Recorded P G M := by simpa [hAbs,Gauge.pin] using hKnown
  obtain ⟨M',hM',hEq⟩ := N30_2RecordedMean.exists_measurable_of_recorded hRecorded
  refine ⟨hM,hRecorded.2,?_⟩
  intro φ
  let f (x : Ω) := cis ((h x-M x) φ)
  let q (x : Ω) := cis (M x φ)
  have hc : Continuous cis := by unfold cis;fun_prop
  have hf : AEStronglyMeasurable f P :=
    (hc.measurable.comp_aemeasurable ((measurable_distOn_apply φ).comp_aemeasurable
      (N25_5BankMoments.aemeasurable_sub_field hh hM))).aestronglyMeasurable
  have hq : AEStronglyMeasurable[G] q P := by
    have hqM : Measurable[G] (fun x=>cis (M' x φ)) :=
      hc.measurable.comp ((measurable_distOn_apply φ).comp hM')
    exact hqM.aestronglyMeasurable.congr (hEq.mono fun x hx=>by simp [q,hx])
  have hfI : Integrable f P := Integrable.of_bound hf 1 (ae_of_all _ fun _=>(IGBlueprint.Lib.norm_cis _).le)
  have hF : Integrable (fun x=>(ContinuousLinearMap.mul ℝ ℂ) (f x) (q x)) P := by
    apply Integrable.of_bound _ 1 (ae_of_all _ fun x=>by
      simp [ContinuousLinearMap.mul_apply',f,q,IGBlueprint.Lib.norm_cis,norm_mul])
    simpa only [ContinuousLinearMap.mul_apply'] using hf.mul (hq.mono hG)
  have hFun : (fun x=>cis (h x φ))=fun x=>(ContinuousLinearMap.mul ℝ ℂ) (f x) (q x) := by
    funext x
    simp only [ContinuousLinearMap.mul_apply',f,q,ContinuousLinearMap.sub_apply,←N21_2.cis_add,sub_add_cancel]
  rw [hFun]
  have hp := condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ) hq hF hfI
  filter_upwards [hp,hNoise.2.2 φ] with x h₁ h₂
  rw [h₁]
  change (condExp G P f x)*q x=_
  change condExp G P f x=charGaussian 0 (greenCov (points (A x)) φ φ) at h₂
  rw [h₂]
  unfold q cis charGaussian
  rw [←Complex.exp_add]
  congr 1
  simp <;> ring

/-- Restrict the actual ambient conditional Gaussian distribution to
the surviving window. Its shifted zero-boundary law is exactly the
GFF with the genuine harmonic representative of the same mean. -/
theorem restricted_ambient_gff {U B : Window} (hU : ZBAdmissible U) (hBU : B≤U)
    {ν : Measure (Fld U)} [IsProbabilityMeasure ν]
    (hν : IsZBGFFExtOn B U id ν) {M : Fld U} {m : ℂ→ℝ}
    (hm : Harmonic (points B) m) (hRep : Represents M (points B) m) :
    (ν.map (fun T=>T+M)).map (restrictDist B)=gffLaw B m := by
  have hml := (continuousOn_of_harmonic hm).locallyIntegrableOn B.isOpen.measurableSet
  have hZ := hν.isZeroBoundaryGFF_restrictDist hBU
  have hMean : restrictDist B M=regular B m := by
    apply fld_ext
    intro φ
    change M (testIncl B U φ)=regular B m φ
    rw [hRep _ (by rw [coe_testIncl hBU];exact φ.tsupport_subset),regular_apply hml,coe_testIncl hBU]
  let F (T : Fld U) := restrictDist B (T+M)
  have hF : Measurable F := (measurable_restrictDist B).comp (N25_2.measurable_add_fld M)
  have hC : (fun T=>F T-regular B m)=restrictDist B := by
    funext T
    rw [show F T=restrictDist B T+restrictDist B M from by
      apply fld_ext
      intro φ
      rfl,hMean,add_sub_cancel_right]
  have hG : GFF ν F m := (gff_iff hml).2 ⟨inferInstance,hF,hC.symm ▸ hZ⟩
  have hB : ZBAdmissible B := zbAdmissible_mono hBU hU
  rw [Measure.map_map (measurable_restrictDist B) (N25_2.measurable_add_fld M)]
  exact proper_field_marginal hml hB hG

end IGBlueprint.Lib.N27_5UnionGaussian

#print axioms IGBlueprint.Lib.N27_5UnionGaussian.absolute_split_green
#print axioms IGBlueprint.Lib.N27_5UnionGaussian.restricted_ambient_gff
