import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D127A1
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S06P3C
import MoT.S03F5D
import MoT.S03S2AB

/-!
# 6.P3, part E: exponential moments of the harmonic remainder

`harm_exp`: `E e^{-γ H(y)} ≤ e^{7γ²} δ^{-γ²}` for `y` in `B_δ(c)`: "the harmonic remainder `H` has variance at most `2 log (1/σ) + C`". No supremum is
needed (see part F). The value `H(y)` is the average of `H` against a radial test, so its exponential moment is the quotient of those
of the field and of the Dirichlet field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P3

open Anc6 Anc S03S2 S03S2A
open Sk03 (simil)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem pair_smul (K : ℂ → ℂ → ℝ) {U : Window} (t : ℝ) (φ : Test U) : S03F1.pair K (t • φ : Test U) (t • φ : Test U) = t ^ 2 * S03F1.pair K φ φ := by
  unfold S03F1.pair
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show K z w * (t * φ z) * (t * φ w) = t ^ 2 * (K z w * φ z * φ w)
  ring

/-- The exponential moment of a Gaussian pairing. -/
theorem gauss_exp {U : Window} {K : ℂ → ℂ → ℝ} {h : Ω → Fld U} (H : S03F1.IsGauss U K P h) (φ : Test U) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * h ω φ)) ∂P = ENNReal.ofReal (Real.exp (t ^ 2 * S03F1.pair K φ φ / 2)) := by
  have := H.prob
  have hm : AEMeasurable (fun ω => h ω φ) P := (S03F1.measurable_eval φ).comp_aemeasurable H.meas
  obtain ⟨h0, hl⟩ := S03F1.law_of_char hm (V := S03F1.pair K φ φ) fun t => by
    have := H.char (t • φ)
    rw [pair_smul] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [map_smul, smul_eq_mul])
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (t * x)) := by fun_prop
  rw [← lintegral_map' hf.aemeasurable hm, hl,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t) (Eventually.of_forall fun x => (Real.exp_pos _).le)]
  have := mgf_gaussianReal (p := gaussianReal 0 (S03F1.pair K φ φ).toNNReal) (X := id) ⟨aemeasurable_id, Measure.map_id⟩ t
  unfold mgf at this
  simp only [id] at this
  rw [this, Real.coe_toNNReal _ h0]
  congr 2; ring

/-! ## The covariance of the Dirichlet field of `B_ρ(c)` -/

/-- The Green function of `B_ρ(c)`. -/
def gB (c : ℂ) (ρ : ℝ) (z w : ℂ) : ℝ := gD ((z - c) / ρ) ((w - c) / ρ)

/-- The similarity of `B_ρ(c)` onto the unit disk. -/
def back (c : ℂ) (ρ : ℝ) (z : ℂ) : ℂ := simil (ρ : ℂ)⁻¹ (-(c / ρ)) z

theorem back_eq {c : ℂ} {ρ : ℝ} (z : ℂ) : back c ρ z = (z - c) / ρ := by unfold back simil; ring

theorem back_mem {c z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : back c ρ z ∈ Metric.ball (0 : ℂ) 1 ↔ z ∈ Metric.ball c ρ := by
  rw [back_eq, mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_one hρ, mem_ball_iff_norm]

theorem conf_back {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : Conf (back c ρ) (ballW c ρ) uW :=
  simil_conf (inv_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne')) _ fun _ hz => (back_mem hρ).2 hz

theorem back_onto {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : back c ρ '' points (ballW c ρ) = points uW := by
  refine Subset.antisymm (mapsTo_iff_image_subset.1 (conf_back hρ).maps) fun w hw => ?_
  have h0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have e : back c ρ (ρ * w + c) = w := by rw [back_eq]; field_simp; ring
  exact ⟨ρ * w + c, (back_mem hρ).1 (by rw [e]; exact hw), e⟩

/-- A zero boundary field of `B_ρ(c)` is the Gaussian field with the covariance `gB c ρ`. -/
theorem gauss_ball {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) [IsProbabilityMeasure P] {Z : Ω → Fld (ballW c ρ)}
    (hZ : LQGMetric.IsZeroBoundaryGFF (ballW c ρ) Z P) : S03F1.IsGauss (ballW c ρ) (gB c ρ) P Z := by
  obtain ⟨Ω₀, _, P₀, Z₀, hP₀, hZ₀⟩ := exists_disk
  have hc := conf_back (c := c) hρ
  have h1 := (gff_iff_zb.1 (comp_zb hc (back_onto hρ) (gff_iff_zb.2 ⟨hP₀, hZ₀⟩))).2
  have h2 : S03F1.IsGauss (ballW c ρ) (gB c ρ) P₀ fun ω => S03F1.comp (ballW c ρ) (back c ρ) (Z₀ ω) :=
    gauss_chart hc (fun z _ w _ _ => by rw [back_eq, back_eq]; rfl) (gauss_disk hZ₀)
  refine ⟨inferInstance, hZ.measurable.aemeasurable, fun φ => ?_⟩
  rw [← h2.char φ, zb_char hZ φ, zb_char h1 φ]

theorem gB_int {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (φ : Test (ballW c ρ)) :
    Integrable (fun p : ℂ × ℂ => gB c ρ p.1 p.2 * φ p.1 * φ p.2) (volume.prod volume) := by
  have hc := conf_back (c := c) hρ
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps φ
  have h1 := ker_gD.int ψ ψ
  have h2 := ((h1.comp_smul (inv_ne_zero hρ.ne')).comp_sub_right ((c, c) : ℂ × ℂ)).const_mul ((ρ⁻¹ ^ 2) ^ 2)
  refine h2.congr (Eventually.of_forall fun p => ?_)
  have hb : ∀ z : ℂ, ρ⁻¹ • (z - c) = back c ρ z := fun z => by
    rw [back_eq, Complex.real_smul, Complex.ofReal_inv]; ring
  have hv : ∀ z : ℂ, φ z = ψ (back c ρ z) * ρ⁻¹ ^ 2 := fun z => by
    by_cases hz : z ∈ points (ballW c ρ)
    · rw [← hψ.val z hz]
      congr 2
      have : deriv (back c ρ) z = (ρ : ℂ)⁻¹ := (simil_deriv (ρ : ℂ)⁻¹ (-(c / ρ)) z).deriv
      rw [this, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    · rw [S03F1.test_off φ hz, S03F1.test_off ψ fun h => hz ((back_mem hρ).1 h), zero_mul]
  show (ρ⁻¹ ^ 2) ^ 2 * (gD (ρ⁻¹ • (p.1 - c)) (ρ⁻¹ • (p.2 - c)) * ψ (ρ⁻¹ • (p.1 - c)) * ψ (ρ⁻¹ • (p.2 - c))) = gB c ρ p.1 p.2 * φ p.1 * φ p.2
  rw [hb, hb, hv p.1, hv p.2]
  unfold gB
  rw [← back_eq, ← back_eq]
  ring

/-- **The variance of the remainder**, in the form of tests `φ ≥ 0` near `c`. -/
theorem pair_diff {c : ℂ} {δ : ℝ} (h : Mid c δ) (φ : Test (ballW c (2 * δ))) (φ' : Test rightStrip) (he : ∀ z, φ' z = φ z) (h0 : ∀ z, 0 ≤ φ z)
    (hs : ∀ z, φ z ≠ 0 → ‖z - c‖ ≤ 3 / 2 * δ) :
    S03F1.pair mixKer φ' φ' ≤ S03F1.pair (gB c (2 * δ)) φ φ + (14 - 2 * Real.log δ) * (∫ z, φ z) ^ 2 := by
  have hp := h.pos
  have i1 := (S03F5.mix_series φ').1
  have i2 := gB_int (c := c) (ρ := 2 * δ) (by linarith) φ
  have i3 : Integrable (fun p : ℂ × ℂ => φ p.1 * φ p.2) (volume.prod volume) := (S03F1.integrable_test φ).mul_prod (S03F1.integrable_test φ)
  have e1 : S03F1.pair mixKer φ' φ' = ∫ p : ℂ × ℂ, mixKer p.1 p.2 * φ' p.1 * φ' p.2 ∂(volume.prod volume) := (integral_prod _ i1).symm
  have e2 : S03F1.pair (gB c (2 * δ)) φ φ = ∫ p : ℂ × ℂ, gB c (2 * δ) p.1 p.2 * φ p.1 * φ p.2 ∂(volume.prod volume) := (integral_prod _ i2).symm
  have e3 : (∫ z, φ z) ^ 2 = ∫ p : ℂ × ℂ, φ p.1 * φ p.2 ∂(volume.prod volume) := by rw [integral_prod_mul (fun z => φ z) fun z => φ z, sq]
  rw [e1, e2, e3, ← integral_const_mul, ← integral_add i2 (i3.const_mul _)]
  refine integral_mono_ae i1 (i2.add (i3.const_mul _)) ?_
  filter_upwards [LQGMetric.ae_ne_diag] with p hne
  simp only [he]
  rcases eq_or_ne (φ p.1) 0 with a | a
  · simp [a]
  rcases eq_or_ne (φ p.2) 0 with b | b
  · simp [b]
  have := ker_diff h (hs _ a) (hs _ b) hne
  have hpos := mul_nonneg (h0 p.1) (h0 p.2)
  calc mixKer p.1 p.2 * φ p.1 * φ p.2 = mixKer p.1 p.2 * (φ p.1 * φ p.2) := by ring
    _ ≤ (gB c (2 * δ) p.1 p.2 + (14 - 2 * Real.log δ)) * (φ p.1 * φ p.2) := mul_le_mul_of_nonneg_right this hpos
    _ = _ := by ring

/-- **The exponential moment of the remainder at a point.** -/
theorem harm_exp [IsProbabilityMeasure P] {G : Ω → Fld rightStrip} (hG : S03F1.IsGauss rightStrip mixKer P G) {c : ℂ} {δ : ℝ} (h : Mid c δ)
    (hle : ballW c (2 * δ) ≤ rightStrip) {Z S : Ω → Fld (ballW c (2 * δ))} (H : Cut P G (ballW c (2 * δ)) Z S) {f : Ω → ℝ} {y : ℂ} (hy : ‖y - c‖ ≤ δ)
    (hf : ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points (ballW c (2 * δ))) ∧ S ω = regular (ballW c (2 * δ)) g ∧ f ω = g y)
    (t : ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * f ω)) ∂P ≤ ENNReal.ofReal (Real.exp (t ^ 2 * (14 - 2 * Real.log δ) / 2)) := by
  have hp := h.pos
  have hε : 0 < δ / 2 := by linarith
  have hcl : Metric.closedBall y (δ / 2) ⊆ points (ballW c (2 * δ)) := fun z hz => by
    refine mem_ball_iff_norm.2 ?_
    have := norm_sub_le_norm_sub_add_norm_sub z y c
    have := mem_closedBall_iff_norm.1 hz
    linarith
  let φ : Test (ballW c (2 * δ)) := InteractingSLE.GFF.bumpTest y hε hcl
  let m : ℝ := (δ / 2) ^ 2 * InteractingSLE.GFF.bumpMass
  have hm : 0 < m := mul_pos (by positivity) InteractingSLE.GFF.bumpMass_pos
  have hφ : ∫ z, φ z = m := InteractingSLE.GFF.integral_bumpFun hε
  have hφs : ∀ z, φ z ≠ 0 → ‖z - c‖ ≤ 3 / 2 * δ := fun z hz => by
    by_contra hc
    push Not at hc
    refine hz (InteractingSLE.GFF.bumpFun_eq_zero hε ?_)
    rw [dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub z y c
    linarith
  have hS : ∀ᵐ ω ∂P, S ω φ = f ω * m := by
    filter_upwards [hf] with ω ⟨g, hg, h1, h2⟩
    rw [h1, h2, reg_apply (loc_cont fun z hz => (hg z hz).1.continuousAt.continuousWithinAt)]
    exact InteractingSLE.GFF.integral_mul_bumpFun_of_harmonic (ballW c (2 * δ)).isOpen hg hε hcl
  set s := t / m
  have e0 : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * f ω)) ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp (s * S ω φ)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hS] with ω h1
    rw [h1]; congr 2; simp only [s]; field_simp
  have eZ := gauss_exp (gauss_ball (by linarith : 0 < 2 * δ) H.zb) φ s
  have eG := gauss_exp hG (asTest rightStrip φ) s
  have mE : Measurable fun T : Fld (ballW c (2 * δ)) => ENNReal.ofReal (Real.exp (s * T φ)) :=
    ((S03F1.measurable_eval φ).const_mul s).exp.ennreal_ofReal
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (mE.comp H.zb.measurable) (mE.comp H.mS) (H.ind.comp mE mE)
  have e1 : ∫⁻ ω, ((fun T : Fld (ballW c (2 * δ)) => ENNReal.ofReal (Real.exp (s * T φ))) ∘ Z * (fun T : Fld (ballW c (2 * δ)) =>
      ENNReal.ofReal (Real.exp (s * T φ))) ∘ S) ω ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp (s * G ω (asTest rightStrip φ))) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [H.sum] with ω h1
    rw [← S03F1.restrict_eval hle, h1, add_app, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  have hv := pair_diff h φ (asTest rightStrip φ) (S03F1.asTest_apply hle φ) (fun z => InteractingSLE.GFF.bumpFun_nonneg _ _ _) hφs
  rw [hφ] at hv
  rw [e1, eG] at hprod
  simp only [Function.comp_def] at hprod
  rw [eZ] at hprod
  rw [e0]
  set A := S03F1.pair (gB c (2 * δ)) φ φ
  have hA0 : ENNReal.ofReal (Real.exp (s ^ 2 * A / 2)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine (ENNReal.mul_le_mul_iff_right hA0 ENNReal.ofReal_ne_top).1 ?_
  rw [← hprod, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have e3 : t ^ 2 * (14 - 2 * Real.log δ) = s ^ 2 * ((14 - 2 * Real.log δ) * m ^ 2) := by simp only [s]; field_simp
  rw [e3]
  nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg s)]

end MoT.S06P3
