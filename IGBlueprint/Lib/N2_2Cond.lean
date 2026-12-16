import IGBlueprint.Lib.N2_2Meas
import IGBlueprint.Lib.N2_2Lin
import InteractingSLE.Spec.Coupling.WholeField9Version
import InteractingSLE.Spec.Coupling.MartMeansCond

/-!
# Node 2.2, item 7: the field given the drive at a stop

For a stop `τ < ζ` of the driving filtration, with `G` the stopped σ-algebra:

* `E[e^{i h(φ)} | G] = exp(i (m(φ) − I_τ(φ)) − G_τ(φ, φ)/2)` (`condExp_cexp`), from the transfer identity
  `setIntegral_cexp_field_eq` and the measurability of `I_τ` and `G_τ` at the stop;
* hence the centred field has conditional mean `−I_τ` (`condExp_centred`, Leo's
  `condExp_ae_eq_of_condCharFun`), and Leo's `exists_condMean_version` gives a field `M`, measurable for `G`,
  with `M(φ) = m(φ) − I_τ(φ)` almost surely for each test (`exists_master`);
* the remaining Green form is the Green form of the complement of the trace (`vcov_eq_greenCov`), so `M` is the
  conditional mean of `GreenGiven` (`greenGiven_master`) and the predictable sums converge to `m(φ) − M(φ)`
  (`fieldMartAt_master`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito LQGMetric

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

theorem stop_le {𝓓 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓓 τ) :
    hτ.measurableSpace ≤ mΩ := fun s hs =>
  (iSup_le fun t => 𝓓.le t) s ((hτ.measurableSet s).1 hs).1

/-! ### The conditional characteristic function at the stop -/

section Stop

variable (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered) (r : RecordedDrive w X)
  {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life)

include hC hq hw hτζ

theorem condExp_cexp (φ : HTest) :
    P[fun ω => cexp (I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[P]
      kexp P X (meanD w q φ) τ (ilimF hC (isStoppingTime_filt hC r hτ) φ) φ := by
  have : IsProbabilityMeasure P := hC.1
  have hle := stop_le hτ
  obtain ⟨I', hI'm, hII'⟩ := aesm_ilimF hC hq r hτ hτζ φ
  obtain ⟨v', hv'm, hvv'⟩ := aesm_vcov hC r hτ hτζ φ φ
  set g : Ω → ℂ := fun ω => charGaussian (meanD w q φ - I' ω) (v' ω) with hg
  have hgm : StronglyMeasurable[hτ.measurableSpace] g := by
    have hc : Continuous fun p : ℝ × ℝ => charGaussian (meanD w q φ - p.1) p.2 := by
      unfold charGaussian; fun_prop
    exact hc.comp_stronglyMeasurable (hI'm.prodMk hv'm)
  have hkg : kexp P X (meanD w q φ) τ (ilimF hC (isStoppingTime_filt hC r hτ) φ) φ =ᵐ[P] g := by
    filter_upwards [hII', hvv'] with ω h1 h2
    simp only [kexp, hg, h1, h2]
  have hk : AEStronglyMeasurable (kexp P X (meanD w q φ) τ (ilimF hC (isStoppingTime_filt hC r hτ) φ) φ) P :=
    ⟨g, hgm.mono hle, hkg⟩
  have hf : AEStronglyMeasurable (fun ω => cexp (I * (h ω φ : ℂ))) P :=
    ((measurable_cexp_apply φ).comp hC.2.1.2.1).aestronglyMeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle ?_ ?_ ?_ ⟨g, hgm, hkg⟩
  · refine Integrable.of_bound hf 1 (Eventually.of_forall fun ω => ?_)
    rw [N2_2Mix.norm_cexp_I_mul]
  · intro s _ _
    exact (Integrable.of_bound hk 1 (Eventually.of_forall fun ω => norm_kexp_le hC _ _ _ _ ω)).integrableOn
  · intro s hs _
    exact (setIntegral_cexp_field_eq hC hq hw r hτ hs φ).symm

theorem condExp_cexp_centred (ψ : HTest) (t : ℝ) :
    P[fun ω => cexp (I * ((t * (h ω - meanD w q) ψ : ℝ) : ℂ)) | hτ.measurableSpace] =ᵐ[P]
      fun ω => cexp (I * ((t * (-ilimF hC (isStoppingTime_filt hC r hτ) ψ ω) : ℝ) : ℂ) -
        (((1 / 2) * (t ^ 2 * vcov P X τ ψ ψ ω) : ℝ) : ℂ)) := by
  set c : ℂ := cexp (-(I * (meanD w q (t • ψ) : ℂ))) with hc
  have e1 : (fun ω => cexp (I * ((t * (h ω - meanD w q) ψ : ℝ) : ℂ))) =
      c • fun ω => cexp (I * (h ω (t • ψ) : ℂ)) := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul, hc, ← Complex.exp_add, sub_apply, map_smul]
    congr 1
    push_cast
    ring
  rw [e1]
  filter_upwards [condExp_smul c (fun ω => cexp (I * (h ω (t • ψ) : ℂ))) hτ.measurableSpace,
    condExp_cexp hC hq hw r hτ hτζ (t • ψ), ilimF_smul hC (isStoppingTime_filt hC r hτ) t ψ]
    with ω h1 h2 h3
  rw [h1, Pi.smul_apply, h2, kexp, charGaussian, h3, vcov_smul_left, vcov_smul_right, hc, smul_eq_mul,
    ← Complex.exp_add, map_smul]
  congr 1
  push_cast
  ring

omit hq hw hτζ in
theorem gff_centred :
    IsZeroBoundaryGFF upperHalfPlaneOpens (fun ω => h ω - meanD w q) P := by
  have hu₀ := mean_ext w q
  have hu₀c : ContinuousOn (w.mean q) H := fun z hz => (hu₀.1 z hz).1.continuousAt.continuousWithinAt
  exact isZeroBoundaryGFF_sub_smoothDist hC.2.1.2.1 hu₀c (hC.2.1.2.2.1 _ hu₀)

theorem condExp_centred (ψ : HTest) :
    P[fun ω => (h ω - meanD w q) ψ | hτ.measurableSpace] =ᵐ[P]
      fun ω => -ilimF hC (isStoppingTime_filt hC r hτ) ψ ω := by
  have : IsProbabilityMeasure P := hC.1
  have hint : Integrable (fun ω => (h ω - meanD w q) ψ) P :=
    ((gff_centred hC).process.gaussian.hasGaussianLaw_eval ψ).memLp_two.integrable one_le_two
  exact MartMeans.condExp_ae_eq_of_condCharFun hint fun c => condExp_cexp_centred hC hq hw r hτ hτζ ψ c

/-- **The master field**: a version of the conditional mean, measurable at the stop. -/
theorem exists_master :
    ∃ M : Ω → HField, Measurable[hτ.measurableSpace] M ∧
      (∀ ψ : HTest, (fun ω => M ω ψ) =ᵐ[P]
        fun ω => meanD w q ψ - ilimF hC (isStoppingTime_filt hC r hτ) ψ ω) ∧
      ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (vcov P X τ φ φ ω) := by
  have : IsProbabilityMeasure P := hC.1
  have hcf : ∀ (ψ : HTest) (t : ℝ),
      P[fun ω => cexp (I * ((t * (h ω - meanD w q) ψ : ℝ) : ℂ)) | hτ.measurableSpace] =ᵐ[P]
        fun ω => cexp (I * ((t * (P[fun ω => (h ω - meanD w q) ψ | hτ.measurableSpace]) ω : ℝ) : ℂ)) *
          ((Real.exp (-(1 / 2) * (t ^ 2 * vcov P X τ ψ ψ ω)) : ℝ) : ℂ) := fun ψ t => by
    filter_upwards [condExp_cexp_centred hC hq hw r hτ hτζ ψ t, condExp_centred hC hq hw r hτ hτζ ψ]
      with ω h1 h2
    rw [h1, h2, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨h₁, hm, hh⟩ := WholeField.exists_condMean_version (𝒜 := hτ.measurableSpace)
    (gff_centred hC) (stop_le hτ) (q := fun ψ ω => vcov P X τ ψ ψ ω) hcf
  have hmean : ∀ ψ : HTest, (fun ω => (h₁ ω + meanD w q) ψ) =ᵐ[P]
      fun ω => meanD w q ψ - ilimF hC (isStoppingTime_filt hC r hτ) ψ ω := fun ψ => by
    filter_upwards [hh ψ, condExp_centred hC hq hw r hτ hτζ ψ] with ω h1 h2
    simp only [add_apply]
    rw [h1, h2]
    ring
  refine ⟨fun ω => h₁ ω + meanD w q, (measurable_add_distOnConst _).comp hm, hmean, fun φ => ?_⟩
  filter_upwards [condExp_cexp hC hq hw r hτ hτζ φ, hmean φ] with ω h1 h2
  rw [h1, kexp, h2]

omit hq hw in
/-- **The remaining Green form is the Green form off the trace.** -/
theorem vcov_eq_greenCov (φ ψ : HTest) :
    ∀ᵐ ω ∂P, vcov P X τ φ ψ ω =
      greenCov (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal)) φ ψ := by
  filter_upwards [N2_2FieldB.fieldMartAt_bracket hC hτζ φ ψ, hτζ,
    measure_eq_zero_iff_ae_notMem.1 (goodSet_spec hC).2.1] with ω h1 h2 hg
  have hg' : ω ∈ goodSet P X := by simpa using hg
  have hne : τ ω ≠ ⊤ := ne_top_of_lt h2
  have e : below τ ω ∩ Ioi 0 = Ioo 0 (τ ω).toReal := by
    ext u
    simp only [below, mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le hne).1 h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le hne).2 h2, h1⟩
  have hI : ∫ u in below τ ω ∩ Ioi 0, integrand P X φ ω u * integrand P X ψ ω u =
      ∫ t in (0 : ℝ)..(τ ω).toReal, against (chordPoisson (X ω).toDrive t.toNNReal) φ *
        against (chordPoisson (X ω).toDrive t.toNNReal) ψ := by
    rw [e, ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp only [integrand]
    rw [← against_chordPoisson_eq X _ hg' hu.1.le φ, ← against_chordPoisson_eq X _ hg' hu.1.le ψ]
  rw [vcov, hI, h1]
  ring

omit hq hw in
/-- **`GreenGiven` for a field known at the stop with the Gaussian conditional law.** -/
theorem greenGiven_of {M : Ω → HField} (hM : Measurable[hτ.measurableSpace] M)
    (hcf : ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[P]
      fun ω => charGaussian (M ω φ) (vcov P X τ φ φ ω)) :
    GreenGiven P hτ.measurableSpace h M
      (fun ω => IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal)) := by
  refine ⟨(hM.mono (stop_le hτ) le_rfl).aemeasurable, fun C hC' => ⟨M ⁻¹' C, hM hC', Eventually.of_forall fun _ => Iff.rfl⟩,
    fun φ => ?_⟩
  have e : (fun ω => cis (h ω φ)) = fun ω => cexp (I * (h ω φ : ℂ)) := funext fun ω => by
    rw [cis, mul_comm]
  rw [e]
  filter_upwards [hcf φ, vcov_eq_greenCov hC hτζ φ φ] with ω h1 h2
  rw [h1, h2]

omit hq hw in
/-- **The predictable sums converge to `m(φ) − M(φ)`** for the master field. -/
theorem fieldMartAt_of {M : Ω → HField}
    (hmean : ∀ ψ : HTest, (fun ω => M ω ψ) =ᵐ[P]
      fun ω => meanD w q ψ - ilimF hC (isStoppingTime_filt hC r hτ) ψ ω) :
    FieldMartAt P B τ (fun ω => chordPoisson (X ω).toDrive) (w.mean q)
      (fun ω => IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal)) M := by
  refine ⟨fun φ => ?_, N2_2FieldB.fieldMartAt_bracket hC hτζ⟩
  have hτF := isStoppingTime_filt hC r hτ
  have hl := (ilim_spec hC r hτ φ).2.2
  refine hl.congr_right ?_
  have hII : ilim hC r hτ φ =ᵐ[P] ilimF hC hτF φ :=
    ae_eq_of_tendsto_eLpNorm (ilim_spec hC r hτ φ).1 (ilimF_spec hC hτF φ).1 (memLp_predSum hC hτF φ)
      (ilim_spec hC r hτ φ).2.1 (ilimF_spec hC hτF φ).2.1
  filter_upwards [hII, hmean φ] with ω h1 h2
  rw [h1, h2, against, ← meanD_apply]
  ring

end Stop

end IGBlueprint.Lib.N2_2Integrand
