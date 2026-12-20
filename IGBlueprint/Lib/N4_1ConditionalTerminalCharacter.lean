import IGBlueprint.Lib.N4_1ConditionalActual
import IGBlueprint.Lib.N4_1ConditionalTerminalCovRead

/-! The underlying transfer identity for the signed coupling holds at
every recorded stopping time. Actual terminal innovation readers allow
it to be used at the lifetime as well as before it. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

/-- Conditional characteristic function at a closed stopped record,
using the exact terminal stochastic integral and Green-energy reads. -/
theorem terminal_record_character (hq : 0 < q) (hA : A.valid N)
    (hC : SignedCoupling q A.word P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive A.word X) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P A.word X r) σ)
    {G : MeasurableSpace Ω} (hG : G ≤ hσ.measurableSpace)
    {Z : Ω → Curve} (hZ : Measurable[G] Z)
    (φ : HTest) {m v : Curve → ℝ} (hm : Measurable m) (hv : Measurable v)
    (hmread : letI := mΩ; (fun ω => meanD A.word q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω) =ᵐ[P] m ∘ Z)
    (hvread : letI := mΩ; vcov P X σ φ φ =ᵐ[P] v ∘ Z) :
    letI := mΩ
    P[fun ω => cis (h ω φ) | G] =ᵐ[P] fun ω => charGaussian (m (Z ω)) (v (Z ω)) := by
  letI := mΩ
  have hGm := hG.trans (stop_le hσ)
  let f := fun ω => charGaussian (m (Z ω)) (v (Z ω))
  have hfm : StronglyMeasurable[G] f := by
    have hCG : Continuous (fun p : ℝ × ℝ => charGaussian p.1 p.2) := by unfold charGaussian; fun_prop
    exact hCG.comp_stronglyMeasurable ((hm.comp hZ).prodMk (hv.comp hZ)).stronglyMeasurable
  have hk : kexp P X (meanD A.word q φ) σ (ilimF hC (isStoppingTime_filt hC r hσ) φ) φ =ᵐ[P] f := by
    filter_upwards [hmread,hvread] with ω h1 h2
    exact congrArg₂ charGaussian h1 h2
  have hintk : Integrable (kexp P X (meanD A.word q φ) σ
      (ilimF hC (isStoppingTime_filt hC r hσ) φ) φ) P :=
    Integrable.of_bound ((hfm.mono hGm).aestronglyMeasurable.congr hk.symm) 1
      (Eventually.of_forall fun ω => norm_kexp_le hC _ _ _ _ ω)
  have hf := (hintk.congr hk)
  have hχm : Measurable fun ω => cis (h ω φ) := Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp ((LQGMetric.measurable_distOn_apply φ).comp hC.2.1.2.1)).mul_const I)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hGm
    (Integrable.of_bound hχm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]))
    (fun s _ _ => hf.integrableOn) (fun s hs _ => ?_) hfm.aestronglyMeasurable
  rw [setIntegral_congr_ae (hGm _ hs) (hk.symm.mono fun _ he _ => he)]
  have he := setIntegral_cexp_field_eq hC hq hA.1.1 r hσ (hG _ hs) φ
  simpa only [cis,mul_comm I] using he.symm

end IGBlueprint.Lib.N4_1
