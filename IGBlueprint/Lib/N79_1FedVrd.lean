import IGBlueprint.Lib.N79_1FedVrdVar
import IGBlueprint.Lib.N79_1FedPsdPts
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N25_5BankDyadic
import IGBlueprint.Lib.N2_3Restrict

/-!
# `ValueRead` of node 79.1

In the half disc about `-c` of radius `ε` there are tests of integral 1 whose variance, for the zero-boundary field of the half plane, is at most `2⁻ⁿ` (`N79_1FedVrdVar`). The mean of the field with constant data `v` is
`v` on the half plane, so its value at these tests tends almost surely to `v`. The reader is the upper limit of the values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Distributions

namespace IGBlueprint.Lib.N79_1FedVrd

open IGBlueprint IGBlueprint.Lib.N31_4
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1FedPsd (flat Reader ValueRead)

theorem half_pts (c ε : ℝ) : points (halfDisc c ε) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} := by
  refine IsOpen.interior_eq ?_
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)

theorem half_le (c ε : ℝ) : halfDisc c ε ≤ hWin := by
  intro z hz
  have h : z ∈ points (halfDisc c ε) := hz
  rw [half_pts] at h
  exact h.1

/-- **Flat tests.** Integral 1, support in the half disc, small dual norm for the half plane. -/
theorem exists_test (c : ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ φ : Test (halfDisc c ε), ∫ z, φ z = 1 ∧ ∀ χ : HTest, (∫ z, χ z * φ z) ^ 2 ≤ η * ip χ χ := by
  let f : ContDiffBump (-c) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  set a : ℝ → ℝ := f.normed volume with ha'
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := f.contDiff_normed
  have hc : HasCompactSupport a := f.hasCompactSupport_normed
  set A := ∫ x, a x ^ 2 with hA'
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 2 ∧ 2 * π * (A * δ) ≤ η := by
    refine ⟨min (ε / 2) (η / (2 * π * (A + 1))), lt_min (by linarith) (by positivity), min_le_left _ _, ?_⟩
    have h1 : min (ε / 2) (η / (2 * π * (A + 1))) * (2 * π * (A + 1)) ≤ η :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : 0 < min (ε / 2) (η / (2 * π * (A + 1))) := lt_min (by linarith) (by positivity)
    nlinarith [mul_pos Real.pi_pos h2]
  let g : ℂ → ℝ := fun z => -(a z.re * deriv (pro δ) z.im)
  let C : Set ℂ := Icc (-c - ε / 2) (-c + ε / 2) ×ℂ Icc (δ / 3) (2 * δ / 3)
  have hC : IsCompact C := isCompact_Icc.reProdIm isCompact_Icc
  have hg0 : ∀ z, z ∉ C → g z = 0 := by
    intro z hz
    by_contra h
    have h0 : a z.re * deriv (pro δ) z.im ≠ 0 := fun h' => h (by simp only [g, h', neg_zero])
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
    have h3 : z.re ∈ Function.support a := h1
    rw [ha', f.support_normed_eq] at h3
    have h4 : |z.re - -c| < ε / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.1 h3
    have h5 := abs_lt.1 h4
    exact hz (Complex.mem_reProdIm.2 ⟨⟨by linarith [h5.1], by linarith [h5.2]⟩, dpro_supp hδ h2⟩)
  have hts : tsupport g ⊆ C := closure_minimal (fun z hz => by
    by_contra h
    exact hz (hg0 z h)) hC.isClosed
  have hCU : C ⊆ points (halfDisc c ε) := by
    intro z hz
    obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 hz
    rw [half_pts]
    refine ⟨by linarith [h2.1], ?_⟩
    have h3 := Complex.norm_le_abs_re_add_abs_im (z + c)
    have h4 : |(z + c).re| ≤ ε / 2 := by
      rw [abs_le]; constructor <;> simp <;> linarith [h1.1, h1.2]
    have h5 : |(z + c).im| ≤ 2 * δ / 3 := by
      rw [abs_le]; constructor <;> simp <;> linarith [h2.1, h2.2]
    linarith
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g :=
    ((ha.comp Complex.reCLM.contDiff).mul (dpro_smooth.comp Complex.imCLM.contDiff)).neg
  let φ : Test (halfDisc c ε) := ⟨g, hgs, HasCompactSupport.intro hC hg0, hts.trans hCU⟩
  refine ⟨φ, ?_, fun χ => ?_⟩
  · show ∫ z : ℂ, -(a z.re * deriv (pro δ) z.im) = 1
    rw [integral_neg, int_prod a, dpro_int hδ, ha', f.integral_normed]
    norm_num
  · have e : ∫ z, χ z * φ z = -∫ z, χ z * (a z.re * deriv (pro δ) z.im) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show χ z * -(a z.re * deriv (pro δ) z.im) = _
      ring
    rw [e, neg_sq]
    exact (flat_sq_le ha hc hδ χ).trans (mul_le_mul_of_nonneg_right hδ2 (ip_self_nonneg χ))

/-- The chosen tests. -/
def tst (c ε : ℝ) (hε : 0 < ε) (n : ℕ) : Test (halfDisc c ε) :=
  (exists_test c hε (η := (1/2 : ℝ) ^ n) (by positivity)).choose

/-- The reader: the upper limit of the values at the flat tests. -/
def rdr (c ε : ℚ) (g : Fld (halfDisc c ε)) : ℝ :=
  if h : (0 : ℝ) < ε then limsup (fun n => g (tst c ε h n)) atTop else 0

theorem mean_flat (v : ℝ) : EqOn (flat v).mean (fun _ => v) QuantumZipper.H := by
  have hv : (flat v).valid := fun _ _ => Eventually.of_forall fun _ => rfl
  refine InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension (flat v).changes.finite_toSet ?_ (N25_6Fin.mean_spec hv)
  exact ⟨fun z _ => InnerProductSpace.harmonicAt_const v, ⟨|v|, fun _ _ => le_rfl⟩, fun _ _ => tendsto_const_nhds⟩

/-- The value at a flat test is near `v` in mean square. -/
theorem second_moment (v : ℝ) (φ : HTest) (h1 : ∫ z, φ z = 1) {η : ℝ} (hη : 0 ≤ η)
    (h2 : ∀ χ : HTest, (∫ z, χ z * φ z) ^ 2 ≤ η * ip χ χ) :
    ∫⁻ h, ENNReal.ofReal ((h φ - v) ^ 2) ∂(flat v).law ≤ ENNReal.ofReal η := by
  have hv : (flat v).valid := fun _ _ => Eventually.of_forall fun _ => rfl
  have hb := N25_6Fin.mean_spec hv
  obtain ⟨hP, hG⟩ := N47_2Fin.gff_of_law hv
  have hX := hG.2 _ hb
  have e : ∫ z, (flat v).mean z * φ z = v := by
    rw [N7_1F.integral_congr_H (mean_flat v) φ, integral_const_mul, h1, mul_one]
  have hX' : LQGMetric.IsZBGFFProcess hWin (fun (ψ : HTest) (h : HField) => h ψ - ∫ z, (flat v).mean z * ψ z) (flat v).law := hX
  have hm := hX'.measurable φ
  have hL := (hX'.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hc := hX'.covariance_eq φ φ
  rw [covariance_self hm.aemeasurable, variance_of_integral_eq_zero hm.aemeasurable (hX'.centered φ)] at hc
  have hcov := cov_le φ (N7_1F.hWin_adm φ).1.2.2.ne (N7_1F.hWin_adm φ).2.2.2.ne η hη h2
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun _ => sq_nonneg _)]
  · refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hc.le.trans hcov))
    simp only [e]
  · have := hL.integrable_sq
    simpa only [e] using this

theorem rdr_reader : Reader rdr := by
  intro c ε hε
  have h0 : (0 : ℝ) < ε := by exact_mod_cast hε
  constructor
  · have : rdr c ε = fun g => limsup (fun n => g (tst c ε h0 n)) atTop := by
      funext g
      simp only [rdr, dite_eq_left h0]
    rw [this]
    exact Measurable.limsup fun n => LQGMetric.measurable_distOn_apply _
  · intro v
    have hc : ∀ n, ⇑(asTest hWin (tst c ε h0 n)) = tst c ε h0 n := fun n =>
      N2_3.coe_asTest _ ((tst c ε h0 n).tsupport_subset.trans (half_le c ε))
    have hs := fun n => (exists_test (c : ℝ) h0 (η := (1/2 : ℝ) ^ n) (by positivity)).choose_spec
    have h1 : ∀ᵐ h ∂(flat v).law, Tendsto (fun n => h (asTest hWin (tst c ε h0 n)) - v) atTop (𝓝 0) := by
      refine N25_5BankDyadic.ae_tendsto_zero_of_geometric_sq
        (fun n => ((LQGMetric.measurable_distOn_apply _).sub_const v).aemeasurable) (C := 1) ENNReal.one_ne_top
        (Eventually.of_forall fun n => ?_)
      refine (second_moment v _ ?_ (η := (1/2 : ℝ) ^ n) (by positivity) ?_).trans (le_of_eq ?_)
      · rw [hc n]; exact (hs n).1
      · rw [hc n]; exact (hs n).2
      · rw [one_mul, ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos]
        norm_num
    filter_upwards [h1] with h hh
    have h2 : Tendsto (fun n => h (asTest hWin (tst c ε h0 n))) atTop (𝓝 v) := by
      simpa using hh.add_const v
    simp only [rdr, dite_eq_left h0]
    simp_rw [N2_3R.restrictField_apply (half_le c ε)]
    exact h2.limsup_eq

/-- **`ValueRead`.** -/
theorem valueRead : ValueRead := ⟨rdr, rdr_reader⟩

end IGBlueprint.Lib.N79_1FedVrd
