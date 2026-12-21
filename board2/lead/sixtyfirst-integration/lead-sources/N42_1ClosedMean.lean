import IGBlueprint.Lib.N4_1AmbientReferenceCondMean

/-! The actual stopped conditional mean is a distribution. The scalar
reference character and mean theorem applies to an arbitrary ordered
word and to any recorded sigma field that reads the terminal integral
and bracket. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedMean

open N2_2Integrand N2_2Ito InteractingSLE InteractingSLE.Coupling N4_1

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The scalar closed character and covariance readers determine a
measurable distributional mean for the same actual stopped field. -/
theorem exists_closed_mean (hq : 0 < q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ)
    {G : MeasurableSpace Ω} (hG : G ≤ hσ.measurableSpace)
    (hI : ∀ φ : HTest, @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; ilimF hC (isStoppingTime_filt hC r hσ) φ) P)
    (hV : ∀ φ : HTest, @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; vcov P X σ φ φ) P) :
    letI := mΩ
    ∃ M : Ω → HField, Measurable[G] M ∧
      (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
        fun ω => meanD w q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω) ∧
      (∀ φ : HTest, P[fun ω => cexp (I*(h ω φ:ℂ)) | G] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (vcov P X σ φ φ ω)) := by
  letI := mΩ
  have hGm := hG.trans (stop_le hσ)
  have hχ (φ : HTest) := ambient_reference_condExp_cexp hq hw hC r hσ hG φ (hI φ) (hV φ)
  have hmean₀ (ψ : HTest) := ambient_reference_cond_mean hq hw hC r hσ hG ψ
    (fun t => hI (t • ψ)) (fun t => hV (t • ψ))
  have hcf (ψ : HTest) (t : ℝ) :
      P[fun ω => cexp (I*((t*(h ω-meanD w q) ψ:ℝ):ℂ)) | G] =ᵐ[P]
      fun ω => cexp (I*((t*(P[fun ω => (h ω-meanD w q) ψ | G]) ω:ℝ):ℂ)) *
        ((Real.exp (-(1/2)*(t^2*vcov P X σ ψ ψ ω)) : ℝ):ℂ) := by
    let c := cexp (-(I*(meanD w q (t • ψ):ℂ)))
    have he : (fun ω => cexp (I*((t*(h ω-meanD w q) ψ:ℝ):ℂ))) =
        c • fun ω => cexp (I*(h ω (t • ψ):ℂ)) := by
      funext ω
      simp only [Pi.smul_apply,smul_eq_mul,c,← Complex.exp_add,sub_apply,map_smul]
      congr 1
      push_cast
      ring
    rw [he]
    filter_upwards [condExp_smul c (fun ω => cexp (I*(h ω (t • ψ):ℂ))) G,hχ (t • ψ),
      ilimF_smul hC (isStoppingTime_filt hC r hσ) t ψ,hmean₀ ψ] with ω h1 h2 h3 h4
    rw [h1,Pi.smul_apply,h2,kexp,charGaussian,h3,vcov_smul_left,vcov_smul_right,
      show c = cexp (-(I*(meanD w q (t • ψ):ℂ))) from rfl,smul_eq_mul,
      h4,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,map_smul]
    congr 1
    push_cast
    ring
  obtain ⟨M₀,hM₀,hMread⟩ := WholeField.exists_condMean_version (gff_centred hC) hGm (q := fun ψ => vcov P X σ ψ ψ) hcf
  have hm (φ : HTest) : (fun ω => (M₀ ω+meanD w q) φ) =ᵐ[P]
      fun ω => meanD w q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω := by
    filter_upwards [hMread φ,hmean₀ φ] with ω h1 h2
    simp only [add_apply]
    rw [h1,h2]
    ring
  refine ⟨fun ω => M₀ ω+meanD w q,(measurable_add_distOnConst _).comp hM₀,hm,fun φ => ?_⟩
  filter_upwards [hχ φ,hm φ] with ω h1 h2
  rw [h1,kexp,h2]

/-- The increasing pre-lifetime records supply both actual readers.
The identity launch is used only to specialize the existing word theorem. -/
theorem exists_announced_mean (hq : 0 < q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hmono : Monotone τ) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) :
    let G := ⨆ n, (hτ n).measurableSpace
    letI := mΩ
    ∃ M : Ω → HField, Measurable[G] M ∧
      (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
        fun ω => meanD w q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω) ∧
      (∀ φ : HTest, P[fun ω => cexp (I*(h ω φ:ℂ)) | G] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (vcov P X σ φ φ ω)) := by
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hG : G ≤ hσ.measurableSpace := iSup_le fun n => (hτ n).measurableSpace_mono hσ (hle n)
  have ha (φ : HTest) := aesm_terminal_record (A := ⟨w,id,fun _ => 0⟩) hq hC r hτ hτζ hmono hσ hle hlim φ φ
  exact exists_closed_mean hq hw hC r hσ hG (fun φ => (ha φ).1) (fun φ => (ha φ).2)

end IGBlueprint.Lib.N42_1ClosedMean

#print axioms IGBlueprint.Lib.N42_1ClosedMean.exists_closed_mean
#print axioms IGBlueprint.Lib.N42_1ClosedMean.exists_announced_mean
