import LQGMetric.Papers.CONF.S3D112M2
import MoT.S06P3A
import MoT.Anc3Def
import MoT.S03S2A

/-!
# 6.P3, part B: the mixed field as a function of the zero boundary field of the unit disk, and its splitting in a small disk

`mixed Z = ((Z + Z ∘ conj)/√2) ∘ e^{-z}` has the law of the mixed field (`law_mixed`). For an open `b` in the half-strip
`exists_cut` gives "split off the independent Dirichlet field": the Markov property in `e^{-b} ∪ conj e^{-b}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P3

open Anc6 Anc S03S2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Gaussian fields in a chart -/

/-- The covariance in a chart. -/
theorem pair_chart {U V : Window} {K K' : ℂ → ℂ → ℝ} {f : ℂ → ℂ} (hf : Conf f V U)
    (hk : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K (f z) (f w) = K' z w) {φ : Test V} {ψ : Test U}
    (hψ : Lib.N21_2Fin.IsPush f V φ ψ) : S03F1.pair K ψ ψ = S03F1.pair K' φ φ := by
  have hpush := fun u : ℂ → ℝ => hψ.integral hf.diff hf.inj hf.maps u
  unfold S03F1.pair
  have h1 : ∀ y, ∫ y', K y y' * ψ y * ψ y' = (∫ w, K y (f w) * φ w) * ψ y := by
    intro y
    rw [hpush fun y' => K y y' * ψ y, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  simp_rw [h1]
  rw [hpush fun y => ∫ w, K y (f w) * φ w]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((countable_singleton z).measure_zero volume)] with w hw
  by_cases hz : z ∈ points V
  · by_cases hwV : w ∈ points V
    · rw [hk z hz w hwV fun h => hw h.symm]; ring
    · rw [S03F1.test_off φ hwV]; ring
  · rw [S03F1.test_off φ hz]; ring

theorem comp_eval {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {φ : Test V} {ψ : Test U} (hψ : Lib.N21_2Fin.IsPush f V φ ψ) (h : Fld U) :
    S03F1.comp V f h φ = h ψ := by
  unfold S03F1.comp
  rw [hψ.apply hf.diff hf.inj hf.maps continuousOn_const]
  simp

theorem gauss_chart {U V : Window} {K K' : ℂ → ℂ → ℝ} {f : ℂ → ℂ} (hf : Conf f V U)
    (hk : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K (f z) (f w) = K' z w) {h : Ω → Fld U} (hh : S03F1.IsGauss U K P h) :
    S03F1.IsGauss V K' P fun ω => S03F1.comp V f (h ω) := by
  refine ⟨hh.prob, (S03F1.measurable_comp hf).comp_aemeasurable hh.meas, fun φ => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  simp only [comp_eval hf hψ]
  rw [hh.char ψ, pair_chart hf hk hψ]

theorem comp_lin {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (a b : Fld U) :
    S03F1.comp V f (a + b) = S03F1.comp V f a + S03F1.comp V f b := by
  refine fext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  rw [add_app, comp_eval hf hψ, comp_eval hf hψ, comp_eval hf hψ, add_app]

theorem comp_reg {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    S03F1.comp V f (regular U u) = regular V fun z => u (f z) := by
  have h0 : S03F1.comp V f (0 : Fld U) = 0 := by
    have := comp_lin hf (0 : Fld U) 0
    rwa [add_zero, left_eq_add] at this
  have := comp_add hf 0 hu
  rwa [zero_add, h0, zero_add] at this

/-! ## The unit disk -/

/-- The unit disk. -/
abbrev uW : Window := ballW 0 1

theorem mem_uW {z : ℂ} : z ∈ points uW ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem uW_star : MapsTo star (points uW) (points uW) := fun z hz => by rw [mem_uW] at hz ⊢; rwa [norm_star]

theorem ker_gD : S03F1.Ker uW gD := by
  refine ⟨fun z w => ?_, fun φ ψ => ?_⟩
  · rw [gD_eq, gD_eq, norm_sub_rev w z]
    congr 2
    rw [← norm_star (1 - w * star z)]
    simp [mul_comm]
  · refine (SupercriticalConformalCovariance.TV.integrable_discG_test_mul one_pos φ ψ).congr (Eventually.of_forall fun p => ?_)
    show φ p.1 * ψ p.2 * gD p.1 p.2 = gD p.1 p.2 * φ p.1 * ψ p.2
    ring

theorem gD_star (z w : ℂ) : gD (star z) (star w) = gD z w := QuantumZipper.K3.discG_conj_conj_m7d 0 1 z w

/-- The characters of a zero boundary field. -/
theorem zb_char {U : Window} [IsProbabilityMeasure P] {Z : Ω → Fld U} (hZ : LQGMetric.IsZeroBoundaryGFF U Z P) (φ : Test U) :
    ∫ ω, cis (Z ω φ) ∂P = charGaussian 0 (QuantumZipper.zeroGFFTestCov U φ φ) := by
  have h1 := hZ.process.gaussian.hasGaussianLaw_eval φ
  have h2 := InteractingSLE.GFF.integral_exp_I_mul_of_hasGaussianLaw h1 (hZ.process.centered φ)
  rw [← covariance_self h1.aemeasurable] at h2
  have h3 : cov[fun ω => Z ω φ, fun ω => Z ω φ; P] = QuantumZipper.zeroGFFTestCov U φ φ := hZ.process.covariance_eq φ φ
  rw [h3] at h2
  rw [S03F1.charGaussian_zero]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) (h2.trans ?_)
  · show cis (Z ω φ) = Complex.exp (Complex.I * (Z ω φ : ℂ))
    rw [S03F1.cis_eq, mul_comm]
  · rw [Complex.ofReal_exp]; congr 1; push_cast; ring

theorem zcov_disk (φ : Test uW) : QuantumZipper.zeroGFFTestCov (uW : Set ℂ) φ φ = S03F1.pair gD φ φ := by
  rw [S03F1.pair_prod ker_gD]
  refine (SupercriticalConformalCovariance.TV.zeroGFFTestCov_disk_eq_discG one_pos φ φ).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show φ p.1 * φ p.2 * gD p.1 p.2 = gD p.1 p.2 * φ p.1 * φ p.2
  ring

theorem gauss_disk [IsProbabilityMeasure P] {Z : Ω → Fld uW} (hZ : LQGMetric.IsZeroBoundaryGFF uW Z P) : S03F1.IsGauss uW gD P Z :=
  ⟨inferInstance, hZ.measurable.aemeasurable, fun φ => by rw [zb_char hZ φ, zcov_disk]⟩

theorem exists_disk : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld uW), IsProbabilityMeasure P ∧
    LQGMetric.IsZeroBoundaryGFF uW Z P := by
  obtain ⟨Ω₀, _, P₀, w, hP₀, hh⟩ := LQGMetric.GFFExist.exists_wholePlaneGFF
  obtain ⟨hzD, hzU, G, hzDm, hzDae, -, -⟩ := InteractingSLE.GFF.exists_markovMap_of_wholePlane hh (le_refl uW)
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball)
  exact ⟨Ω₀, _, P₀, _, hP₀, SupercriticalConformalCovariance.Markov.isZeroBoundaryGFF_restrict_of_version hh
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hzDm hzDae⟩

/-! ## The chart `e^{-z}` -/

/-- `e^{-z}`. -/
def Ex (z : ℂ) : ℂ := Complex.exp (-z)

theorem conf_Ex : Conf Ex rightStrip uW := by
  refine ⟨(Complex.differentiable_exp.comp differentiable_neg).differentiableOn, fun z hz w hw h => ?_, fun z hz => ?_⟩
  · obtain ⟨⟨a1, a2⟩, -⟩ := mem_right.1 hz
    obtain ⟨⟨b1, b2⟩, -⟩ := mem_right.1 hw
    have := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := -z) (y := -w) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) h
    exact neg_injective this
  · rw [mem_uW]
    show ‖Complex.exp (-z)‖ < 1
    rw [norm_exp_neg]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [(mem_right.1 hz).2])

theorem Ex_im {z : ℂ} (hz : z ∈ points rightStrip) : (Ex z).im < 0 := by
  have h := mem_right.1 hz
  show (Complex.exp (-z)).im < 0
  rw [im_exp_neg]
  have := Real.sin_pos_of_pos_of_lt_pi h.1.1 h.1.2
  have := Real.exp_pos (-z.re)
  nlinarith

/-- The mixed field made from a field on the unit disk. -/
def mixed (Z : Fld uW) : Fld rightStrip := S03F1.comp rightStrip Ex (S03F1.evenFld uW Z)

theorem measurable_mixed : Measurable mixed := (S03F1.measurable_comp conf_Ex).comp (S03F1.measurable_evenFld uW_star le_rfl)

theorem gauss_mixed [IsProbabilityMeasure P] {Z : Ω → Fld uW} (hZ : LQGMetric.IsZeroBoundaryGFF uW Z P) :
    S03F1.IsGauss rightStrip mixKer P fun ω => mixed (Z ω) :=
  gauss_chart conf_Ex (fun z _ w _ _ => (mix_eq z w).symm) ((gauss_disk hZ).even uW_star le_rfl ker_gD gD_star)

theorem law_mixed [IsProbabilityMeasure P] {Z : Ω → Fld uW} (hZ : LQGMetric.IsZeroBoundaryGFF uW Z P) :
    P.map (fun ω => mixed (Z ω)) = mixField := (gauss_mixed hZ).map_eq

end MoT.S06P3
