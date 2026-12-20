import IGBlueprint.Lib.N4_1ConditionalTerminalMean

/-! The scalar terminal conditional mean of an arbitrary ordered
reference word, as read from its stopped driver record. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N2_2Ito InteractingSLE InteractingSLE.Coupling LQGMetric
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

theorem ambient_reference_condExp_cexp (hq : 0 < q) {w : Word} (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ)
    {G : MeasurableSpace Ω} (hG : G ≤ hσ.measurableSpace) (φ : HTest)
    (hI : @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; ilimF hC (isStoppingTime_filt hC r hσ) φ) P)
    (hV : @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; vcov P X σ φ φ) P) :
    letI := mΩ
    P[fun ω => cexp (I*(h ω φ:ℂ)) | G] =ᵐ[P]
      kexp P X (meanD w q φ) σ (ilimF hC (isStoppingTime_filt hC r hσ) φ) φ := by
  letI := mΩ
  have hGm := hG.trans (stop_le hσ)
  obtain ⟨I',hI'm,hII'⟩ := hI
  obtain ⟨v',hv'm,hvv'⟩ := hV
  let g : Ω → ℂ := fun ω => charGaussian (meanD w q φ-I' ω) (v' ω)
  have hgm : StronglyMeasurable[G] g :=
    (show Continuous (fun p : ℝ × ℝ => charGaussian (meanD w q φ-p.1) p.2) by
      unfold charGaussian; fun_prop).comp_stronglyMeasurable (hI'm.prodMk hv'm)
  have hkg : kexp P X (meanD w q φ) σ (ilimF hC (isStoppingTime_filt hC r hσ) φ) φ =ᵐ[P] g := by
    filter_upwards [hII',hvv'] with ω h1 h2
    simp only [kexp,g,h1,h2]
  have hk := (hgm.mono hGm).aestronglyMeasurable.congr hkg.symm
  have hf := ((measurable_cexp_apply φ).comp hC.2.1.2.1).aestronglyMeasurable (μ := P)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hGm ?_ ?_ ?_ ⟨g,hgm,hkg⟩
  · exact Integrable.of_bound hf 1 (ae_of_all _ fun ω => by rw [N2_2Mix.norm_cexp_I_mul])
  · intro s _ _
    exact (Integrable.of_bound hk 1 (ae_of_all _ fun ω => norm_kexp_le hC _ _ _ _ ω)).integrableOn
  · intro s hs _
    exact (setIntegral_cexp_field_eq hC hq hw r hσ (hG _ hs) φ).symm

theorem ambient_reference_cond_mean (hq : 0<q) {w : Word} (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ)
    {G : MeasurableSpace Ω} (hG : G ≤ hσ.measurableSpace) (φ : HTest)
    (hI : ∀ t : ℝ, @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; ilimF hC (isStoppingTime_filt hC r hσ) (t • φ)) P)
    (hV : ∀ t : ℝ, @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; vcov P X σ (t • φ) (t • φ)) P) :
    letI := mΩ
    P[fun ω => (h ω-meanD w q) φ | G] =ᵐ[P] fun ω => -ilimF hC (isStoppingTime_filt hC r hσ) φ ω := by
  letI := mΩ
  have hχ (t : ℝ) := ambient_reference_condExp_cexp hq hw hC r hσ hG (t • φ) (hI t) (hV t)
  have hχ₀ (t : ℝ) :
      P[fun ω => cexp (I*((t*(h ω-meanD w q) φ:ℝ):ℂ)) | G] =ᵐ[P]
      fun ω => cexp (I*((t*(-ilimF hC (isStoppingTime_filt hC r hσ) φ ω):ℝ):ℂ)-
        (((1/2)*(t^2*vcov P X σ φ φ ω):ℝ):ℂ)) := by
    let c := cexp (-(I*(meanD w q (t • φ):ℂ)))
    have he : (fun ω => cexp (I*((t*(h ω-meanD w q) φ:ℝ):ℂ))) =
        c • fun ω => cexp (I*(h ω (t • φ):ℂ)) := by
      funext ω
      simp only [Pi.smul_apply,smul_eq_mul,c,← Complex.exp_add,sub_apply,map_smul]
      congr 1
      push_cast
      ring
    rw [he]
    filter_upwards [condExp_smul c (fun ω => cexp (I*(h ω (t • φ):ℂ))) G,hχ t,
      ilimF_smul hC (isStoppingTime_filt hC r hσ) t φ] with ω h1 h2 h3
    rw [h1,Pi.smul_apply,h2,kexp,charGaussian,h3,vcov_smul_left,vcov_smul_right,show c = cexp (-(I*(meanD w q (t • φ):ℂ))) from rfl,smul_eq_mul,
      ← Complex.exp_add,map_smul]
    congr 1
    push_cast
    ring
  exact MartMeans.condExp_ae_eq_of_condCharFun
    (((gff_centred hC).process.gaussian.hasGaussianLaw_eval φ).memLp_two.integrable one_le_two) hχ₀

end IGBlueprint.Lib.N4_1
