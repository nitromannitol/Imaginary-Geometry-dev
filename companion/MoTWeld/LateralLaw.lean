import MoTWeld.Defs
import MoT.S03F3

/-!
# The lateral fields of the strip and of the cylinder

`lateralLaw`: the Gaussian field on the strip (on the cylinder) with the lateral covariance of Section 76 is the lateral field of the half-plane (of the
plane), read in the chart of the strip (of the cylinder).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.StripLaw

open MoT.S03F3 MoT.S03F1

/-- Conjugation. -/
theorem norm_cis_neg (r u : ℝ) : ‖1 - (r : ℂ) * cis (-u)‖ = ‖1 - (r : ℂ) * cis u‖ := by
  rw [← Complex.norm_conj]
  congr 1
  simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, cis, ← Complex.exp_conj, Complex.conj_I]
  congr 3; push_cast; ring

/-- `log |e^p - e^q| = max (Re p) (Re q) + log |1 - r cis (Im p - Im q)|`, `r = e^{-|Re p - Re q|}`. -/
theorem log_exp_sub {p q : ℂ} (h : Complex.exp p ≠ Complex.exp q) :
    Real.log ‖Complex.exp p - Complex.exp q‖ =
      max p.re q.re + Real.log ‖1 - ((Real.exp (-|p.re - q.re|) : ℝ) : ℂ) * cis (p.im - q.im)‖ := by
  wlog hle : q.re ≤ p.re generalizing p q
  · have h1 := this h.symm (not_le.1 hle).le
    rw [norm_sub_rev, h1, max_comm, abs_sub_comm]
    rw [← neg_sub q.im p.im, norm_cis_neg]
  · have e : Complex.exp p - Complex.exp q =
        Complex.exp p * (1 - ((Real.exp (-|p.re - q.re|) : ℝ) : ℂ) * cis (-(p.im - q.im))) := by
      rw [abs_of_nonneg (sub_nonneg.2 hle), mul_sub, mul_one, cis, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      apply Complex.ext <;> simp
    have e2 : ‖1 - ((Real.exp (-|p.re - q.re|) : ℝ) : ℂ) * cis (-(p.im - q.im))‖ =
        ‖1 - ((Real.exp (-|p.re - q.re|) : ℝ) : ℂ) * cis (p.im - q.im)‖ := norm_cis_neg _ _
    have h0 : Complex.exp p - Complex.exp q ≠ 0 := sub_ne_zero.2 h
    have h1 : ‖1 - ((Real.exp (-|p.re - q.re|) : ℝ) : ℂ) * cis (-(p.im - q.im))‖ ≠ 0 := by
      intro h2
      rw [norm_eq_zero] at h2
      rw [e, h2, mul_zero] at h0
      exact h0 rfl
    rw [e, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)) h1, e2, Complex.norm_exp, Real.log_exp,
      max_eq_left hle]

theorem log_max_exp (a b : ℝ) : Real.log (max (Real.exp a) (Real.exp b)) = max a b := by
  rw [← Real.exp_monotone.map_max, Real.log_exp]

/-- The kernel of the strip. -/
theorem ker_strip {z w : ℂ} (hz : z ∈ points quantumStrip) (hw : w ∈ points quantumStrip) (h : z ≠ w) :
    latH (Complex.exp z) (Complex.exp w) = lateralKernel π false z w := by
  have h1 : Complex.exp z ≠ Complex.exp w := fun e => h (exp_inj_strip hz hw e)
  have e2 : star (Complex.exp w) = Complex.exp (star w) := (Complex.exp_conj w).symm
  have h2 : Complex.exp z ≠ Complex.exp (star w) := by
    rw [← e2]; exact (half_ne (conf_exp.maps hz) (conf_exp.maps hw)).2
  have hre : (star w).re = w.re := Complex.conj_re w
  have him : (star w).im = -w.im := Complex.conj_im w
  unfold latH lateralKernel
  rw [e2, log_exp_sub h1, log_exp_sub h2, Complex.norm_exp, Complex.norm_exp, log_max_exp, hre, him, sub_neg_eq_add]
  simp only [Bool.false_eq_true, ite_false, div_self Real.pi_ne_zero, one_mul, neg_mul]
  ring

theorem mem_cyl {z : ℂ} : z ∈ points cylinderWindow ↔ 0 < z.im ∧ z.im < fullTurn := by
  have h : IsOpen {z : ℂ | z.im ∈ Ioo 0 fullTurn} := isOpen_Ioo.preimage Complex.continuous_im
  have : points cylinderWindow = {z : ℂ | z.im ∈ Ioo 0 fullTurn} := h.interior_eq
  rw [this]; rfl

/-- The chart of the cylinder. -/
theorem conf_cylinder : Conf cylinderChart cylinderWindow ⊤ where
  diff := by unfold cylinderChart; fun_prop
  inj z hz w hw h := by
    rw [mem_cyl] at hz hw
    unfold fullTurn at hz hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have h1 := congrArg Complex.im hn
    simp only [Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at h1
    have h2 : w.im - z.im = n * (2 * π) := by linarith
    have hpi := Real.pi_pos
    have h3 : (n : ℝ) < 1 := by
      by_contra h4; nlinarith [not_lt.1 h4]
    have h4 : (-1 : ℝ) < n := by
      by_contra h5; nlinarith [not_lt.1 h5]
    have h5 : n = 0 := by
      have a : n < 1 := by exact_mod_cast h3
      have b : -1 < n := by exact_mod_cast h4
      omega
    rw [h5] at hn
    simpa using hn
  maps _ _ := trivial

/-- The kernel of the cylinder. -/
theorem ker_cylinder {z w : ℂ} (hz : z ∈ points cylinderWindow) (hw : w ∈ points cylinderWindow) (h : z ≠ w) :
    latC (cylinderChart z) (cylinderChart w) = lateralKernel fullTurn true z w := by
  have h1 : Complex.exp (-z) ≠ Complex.exp (-w) := fun e => h (conf_cylinder.inj hz hw e)
  have e3 : ‖1 - ((Real.exp (-|z.re - w.re|) : ℝ) : ℂ) * cis (-z.im - -w.im)‖ =
      ‖1 - ((Real.exp (-|z.re - w.re|) : ℝ) : ℂ) * cis (z.im - w.im)‖ := by
    rw [← norm_cis_neg, neg_sub, neg_sub_neg]
  have e4 : |-z.re - -w.re| = |z.re - w.re| := by rw [← abs_neg]; congr 1; ring
  unfold latC lateralKernel cylinderChart
  rw [log_exp_sub h1, Complex.norm_exp, Complex.norm_exp, log_max_exp]
  simp only [Complex.neg_re, Complex.neg_im, e4, e3, ite_true, one_mul, neg_mul, sub_zero]
  ring

theorem lateral_iff {U : Window} {K K' : ℂ → ℂ → ℝ} {V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (hex : ∃ P, IsGaussField U K P)
    (hk : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K (f z) (f w) = K' z w) (G : Measure (Fld V)) :
    IsGaussField V K' G ↔ G = (gaussField U K).map (pullAdd V f fun _ => 0) := by
  have h1 : IsGauss V K' (gaussField U K) (S03F1.comp V f) :=
    comp_gauss hf (fun z hz w hw _ _ h => hk z hz w hw h) (gauss_self hex)
  have h2 : (gaussField U K).map (pullAdd V f fun _ => 0) = gaussField V K' := h1.map_eq
  rw [h2]
  constructor
  · intro hG
    have := (isGauss_id.2 hG).map_eq
    rwa [Measure.map_id] at this
  · rintro rfl
    exact isGaussField_of_exists h1

/-- **The lateral laws** of the strip and of the cylinder are the lateral fields of `MoT` in these charts. -/
theorem lateralLaw :
    (∀ G : Measure (Fld quantumStrip), LateralLaw quantumStrip π false G ↔
      G = (gaussField hWin latH).map (pullAdd quantumStrip Complex.exp fun _ => 0)) ∧
    ∀ G : Measure (Fld cylinderWindow), LateralLaw cylinderWindow fullTurn true G ↔
      G = (gaussField ⊤ latC).map (pullAdd cylinderWindow cylinderChart fun _ => 0) :=
  ⟨fun G => lateral_iff conf_exp exists_latH (fun _ hz _ hw h => ker_strip hz hw h) G,
    fun G => lateral_iff conf_cylinder exists_latC (fun _ hz _ hw h => ker_cylinder hz hw h) G⟩

end MoT.Weld.StripLaw
