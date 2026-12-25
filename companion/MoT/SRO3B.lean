import MoT.SRO3A
import MoT.S03F1E
import MoT.S03F3G

/-!
# SRO3, lemmas: the bead measure is `σ`-finite

A bead of maximum `m` is `Y + m + (excursion ≤ 0) - Q log |z|`. So its pairing with a test `φ ≥ 0` of
mass one is at most `m + Y(φ) + K`, and `{h | -n < h φ}` has measure at most
`E exp (c (n + K + Y(φ)))`, which is finite since `Y(φ)` is Gaussian.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.SRO3

open MoT.S06O2 MoT.S03F1

/-- A nonnegative test on `ℍ` of mass one. -/
theorem exists_unit_test : ∃ φ : Test hWin, (∀ z, 0 ≤ φ z) ∧ ∫ z, φ z = 1 := by
  let β : ContDiffBump (Complex.I : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, ?_⟩,
    fun z => β.nonneg_normed z, β.integral_normed⟩
  rw [β.tsupport_normed_eq]
  intro z hz
  refine S03F1.mem_half.2 ?_
  have h1 : ‖z - Complex.I‖ ≤ 1 / 2 := by rw [← dist_eq_norm]; exact hz
  have h2 := (abs_le.1 ((Complex.abs_im_le_norm (z - Complex.I)).trans h1)).1
  simp only [Complex.sub_im, Complex.I_im] at h2
  linarith

/-- `n(H ≥ r) = exp (-2cr/v)`, text (4.6). -/
theorem maxInt_Ici {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (r : ℝ) :
    maxInt v c (Ici r) = ENNReal.ofReal (Real.exp (-(2 * c / v) * r)) := by
  have hk : 0 < 2 * c / v := by positivity
  have hint : IntegrableOn (fun m => Real.exp (-(2 * c / v) * m)) (Ioi r) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.2 hk) r
  rw [maxInt, withDensity_apply _ measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (ae_of_all _ fun m => by positivity),
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hk)]
  congr 1
  field_simp

/-- Exponential moments of the pairings of a Gaussian field. -/
theorem lintegral_exp_pair {U : Window} {K : ℂ → ℂ → ℝ} {P : Measure (Fld U)}
    (H : IsGaussField U K P) (φ : Test U) (a : ℝ) :
    ∫⁻ h, ENNReal.ofReal (Real.exp (a * h φ)) ∂P < ⊤ := by
  have := H.1
  have hm : Measurable fun h : Fld U => h φ := LQGMetric.measurable_distOn_apply φ
  have h1 := (law_of_char (P := P) (X := fun h => h φ) hm.aemeasurable
    (V := ∫ z, ∫ w, K z w * φ z * φ w) fun t => by
      have h2 := H.2 (t • φ)
      have e : ∫ z, ∫ w, K z w * (t • φ) z * (t • φ) w = t ^ 2 * ∫ z, ∫ w, K z w * φ z * φ w := by
        simp_rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun w => ?_))
        show K z w * (t * φ z) * (t * φ w) = _
        ring
      rw [e] at h2
      rw [← h2]
      refine integral_congr_ae (ae_of_all _ fun h => ?_)
      simp only [map_smul, smul_eq_mul]).2
  have h3 : ∫⁻ x, ENNReal.ofReal (Real.exp (a * x)) ∂(P.map fun h => h φ) < ⊤ := by
    rw [h1]
    exact (integrable_exp_mul_gaussianReal a).lintegral_lt_top
  rwa [lintegral_map (by fun_prop) hm] at h3

/-- The pairing of a bead is at most its maximum plus the lateral part plus a constant. -/
theorem beadOf_le (γ c : ℝ) {φ : Test hWin} (h0 : ∀ z, 0 ≤ φ z) (h1 : ∫ z, φ z = 1)
    {p : (TwoSided × HField) × ℝ} (hp : GoodTwo p.1.1) :
    beadOf γ c 2 p φ ≤ p.1.2 φ + (p.2 + ∫ z, rad γ (fun _ => 0) z * φ z) := by
  have hg : GoodPath fun x => p.2 + hat 2 c p.1.1 x := GoodPath.add_const (hat_good (by norm_num) c hp) _
  have hz : GoodPath fun _ : ℝ => (0 : ℝ) := ⟨continuous_const, 0, le_rfl, fun x => by simp⟩
  have e : beadOf γ c 2 p φ = p.1.2 φ + ∫ z, rad γ (fun x => p.2 + hat 2 c p.1.1 x) z * φ z :=
    radField_eval γ hg _ _
  have i1 : Integrable fun z => p.2 * φ z := (integrable_test φ).const_mul _
  have e2 : p.2 + ∫ z, rad γ (fun _ => 0) z * φ z =
      ∫ z, (p.2 * φ z + rad γ (fun _ => 0) z * φ z) := by
    rw [integral_add i1 (integrable_rad γ hz φ), integral_const_mul, h1, mul_one]
  rw [e, e2]
  refine add_le_add_right (integral_mono (integrable_rad γ hg φ) (i1.add (integrable_rad γ hz φ))
    fun z => ?_) _
  show rad γ (fun x => p.2 + hat 2 c p.1.1 x) z * φ z ≤ p.2 * φ z + rad γ (fun _ => 0) z * φ z
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h0 z)
  unfold rad
  linarith [hat_nonpos 2 c p.1.1 (Real.log ‖z‖)]

theorem beadMeasure_lt_top (γ : ℝ) {c : ℝ} (hc : 0 < c) {φ : Test hWin} (h0 : ∀ z, 0 ≤ φ z)
    (h1 : ∫ z, φ z = 1) (r : ℝ) : beadMeasure γ c {h | r < h φ} < ⊤ := by
  have hm : Measurable fun h : HField => h φ := LQGMetric.measurable_distOn_apply φ
  set K := ∫ z, rad γ (fun _ => 0) z * φ z with hK
  let S : Set ((TwoSided × HField) × ℝ) := {p | r - K - p.1.2 φ ≤ p.2}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_const.sub (hm.comp measurable_fst.snd)) measurable_snd
  have hG : IsGaussField hWin latH (gaussField hWin latH) := by
    have H := S03F3.latH_exists
    unfold gaussField; rw [dite_eq_left H]; exact H.choose_spec
  unfold beadMeasure
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_beadOf latH γ (by norm_num) c)
    (measurableSet_lt measurable_const hm)]
  refine (measure_mono_ae (t := S) ?_).trans_lt ?_
  · filter_upwards [ae_good_bead (U := hWin) latH 2 c] with p hp h
    have h2 : r < beadOf γ c 2 p φ := h
    have h3 := beadOf_le γ c h0 h1 hp
    show r - K - p.1.2 φ ≤ p.2
    linarith
  · rw [Measure.prod_apply hS]
    have e : ∀ p : TwoSided × HField, maxInt 2 c (Prod.mk p ⁻¹' S) =
        ENNReal.ofReal (Real.exp (c * (K - r))) * ENNReal.ofReal (Real.exp (c * p.2 φ)) := fun p => by
      have : Prod.mk p ⁻¹' S = Ici (r - K - p.2 φ) := rfl
      rw [this, maxInt_Ici two_pos hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    simp_rw [e]
    have hm2 : Measurable fun h : HField => ENNReal.ofReal (Real.exp (c * h φ)) :=
      ((hm.const_mul c).exp).ennreal_ofReal
    have hm3 : Measurable fun p : TwoSided × HField => ENNReal.ofReal (Real.exp (c * p.2 φ)) :=
      hm2.comp measurable_snd
    rw [lintegral_const_mul _ hm3]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    unfold fieldSample
    rw [lintegral_prod _ hm3.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    exact lintegral_exp_pair hG φ c

theorem sigmaFinite_bead (γ : ℝ) {c : ℝ} (hc : 0 < c) : SigmaFinite (beadMeasure γ c) := by
  obtain ⟨φ, h0, h1⟩ := exists_unit_test
  refine ⟨⟨⟨fun n : ℕ => {h : HField | -(n : ℝ) < h φ}, fun _ => trivial,
    fun n => beadMeasure_lt_top γ hc h0 h1 _, ?_⟩⟩⟩
  refine eq_univ_of_forall fun h => mem_iUnion.2 ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (-(h φ))
  exact ⟨n, by show -(n : ℝ) < h φ; linarith⟩

end MoT.SRO3
