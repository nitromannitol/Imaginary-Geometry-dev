import IGBlueprint.Lib.ExtMillerWuTwoPt
import IGBlueprint.Lib.ExtBeffaraMoment

/-!
# Miller–Wu, interior dimension: two points of the reverse flow before the first one turns

Two points `z` and `z + D` of the same height are followed by the reverse flow, as long as `z` stays
on the right side and both heights are small compared with the distance. Then the derivative at the
right point is at most the distance ratio, up to a small power (`Sep.deriv_le`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS InteractingSLE IGBlueprint.Lib.ExtBeffara

namespace IGBlueprint.Lib.ExtMillerWu

variable {W : ℝ → ℝ} {z w : ℂ} {T : ℝ}

theorem normSq_re_im (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- Time derivative of the height. -/
theorem hasDeriv_im (hW : Continuous W) (hz : z ∈ H) (hT : 0 ≤ T) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => (revMap W s z).im)
      (2 * (revMap W r z).im / ‖revMap W r z‖ ^ 2) (Icc 0 T) r := by
  have h1 := SLE8.hasDerivWithinAt_revFlow hW hz hT hr
  have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt r h1)
  have e : (⇑Complex.imCLM ∘ fun r => SLE8.revFlow W r z) = fun s => (revMap W s z).im := by
    funext q; simp [SLE8.im_revFlow]
  rw [e] at h2
  refine h2.congr_deriv ?_
  rw [← SLE8.revMap_eq_revFlow_sub]
  simp only [Complex.imCLM_apply]
  rw [Complex.div_im, ← Complex.sq_norm]
  simp [neg_div]

/-- Time derivative of a primitive along the flow. -/
theorem hasDeriv_prim (hW : Continuous W) (hz : z ∈ H) (hw : w ∈ H) (hT : 0 ≤ T) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => (∫ q in (0 : ℝ)..s, 2 / (revMap W q w * revMap W q z)).re)
      (2 / (revMap W r w * revMap W r z)).re (Icc 0 T) r := by
  have hc : ContinuousOn (fun q => (2 : ℂ) / (revMap W q w * revMap W q z)) (Icc 0 T) :=
    continuousOn_const.div ((continuousOn_revMap_time W hW hw hT).mul
      (continuousOn_revMap_time W hW hz hT)) fun s hs =>
      mul_ne_zero (revMap_ne_zero_of_im hW hw hs.1) (revMap_ne_zero_of_im hW hz hs.1)
  have hi : IntervalIntegrable (fun q => (2 : ℂ) / (revMap W q w * revMap W q z)) volume 0 r :=
    intervalIntegrable_revMap_prod W hW hz hw hr.1
  have h1 : HasDerivWithinAt (fun s => ∫ q in (0 : ℝ)..s, 2 / (revMap W q w * revMap W q z))
      (2 / (revMap W r w * revMap W r z)) (Icc 0 T) r := by
    have : Fact (r ∈ Icc (0 : ℝ) T) := ⟨hr⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hi
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hc r hr)
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r h1)

/-- The logarithm of the derivative. -/
def ld (W : ℝ → ℝ) (z : ℂ) (s : ℝ) : ℝ := (∫ q in (0 : ℝ)..s, 2 / (revMap W q z) ^ 2).re

theorem norm_deriv_eq (hW : Continuous W) (hz : z ∈ H) {s : ℝ} (hs : 0 ≤ s) :
    ‖deriv (revMap W s) z‖ = Real.exp (ld W z s) := by
  rw [ld, ← log_norm_deriv_revMap W hW hs hz,
    Real.exp_log (norm_pos_iff.2 (deriv_revMap_ne_zero W hW hs hz))]

theorem hasDeriv_ld (hW : Continuous W) (hz : z ∈ H) (hT : 0 ≤ T) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (ld W z) (2 / (revMap W r z) ^ 2).re (Icc 0 T) r := by
  have := hasDeriv_prim hW hz hz hT hr
  simp only [← sq] at this
  exact this

/-- The distance of two points of the flow. -/
def ddl (W : ℝ → ℝ) (z w : ℂ) (s : ℝ) : ℝ := ‖revMap W s w - revMap W s z‖

theorem dl_eq (hW : Continuous W) (hz : z ∈ H) (hw : w ∈ H) {s : ℝ} (hs : 0 ≤ s) :
    ddl W z w s = ‖w - z‖ * Real.exp ((∫ q in (0 : ℝ)..s, 2 / (revMap W q w * revMap W q z)).re) := by
  rw [ddl, revMap_sub_revMap_eq W hW hz hw hs, norm_mul, Complex.norm_exp]

theorem revMap_zero' (hW : Continuous W) (hW0 : W 0 = 0) (hz : z ∈ H) : revMap W 0 z = z := by
  obtain ⟨u, hu⟩ := exists_isReverseSol W hW z hz 0 le_rfl
  rw [revMap_eq W hW z le_rfl le_rfl hu, (hu.2 0 ⟨le_rfl, le_rfl⟩).2]
  simp [hW0]

theorem im_pos' (hW : Continuous W) (hz : z ∈ H) {s : ℝ} (hs : 0 ≤ s) : 0 < (revMap W s z).im :=
  (show (0 : ℝ) < z.im from hz).trans_le (im_le_im_revMap W hW z hz hs)

/-- The two points are separated on `[0, T]`: the first one stays on the right, and the heights are
at most `c` times the distance. -/
structure Sep (W : ℝ → ℝ) (z : ℂ) (D c T : ℝ) : Prop where
  hW : Continuous W
  hW0 : W 0 = 0
  hz : z ∈ H
  hD : 0 < D
  hc : 0 < c
  hc4 : c ≤ 1 / 4
  hT : 0 ≤ T
  h1 : ∀ s ∈ Icc (0 : ℝ) T, (revMap W s z).im ≤ c * ddl W z (z + D) s
  h2 : ∀ s ∈ Icc (0 : ℝ) T, (revMap W s (z + D)).im ≤ c * ddl W z (z + D) s
  h3 : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ (revMap W s z).re

variable {D c : ℝ}

theorem Sep.hw (h : Sep W z D c T) : z + D ∈ H := by
  have e : (z + (D : ℂ)).im = z.im := by simp
  show 0 < (z + D).im
  rw [e]; exact h.hz

theorem Sep.dl_pos (h : Sep W z D c T) {s : ℝ} (hs : 0 ≤ s) : 0 < ddl W z (z + D) s := by
  have hD : (D : ℂ) ≠ 0 := by exact_mod_cast h.hD.ne'
  rw [dl_eq h.hW h.hz h.hw hs, add_sub_cancel_left]
  exact mul_pos (norm_pos_iff.2 hD) (Real.exp_pos _)

theorem Sep.dl_sq (_h : Sep W z D c T) (s : ℝ) : ddl W z (z + D) s ^ 2 =
    ((revMap W s (z + D)).re - (revMap W s z).re) ^ 2 +
      ((revMap W s (z + D)).im - (revMap W s z).im) ^ 2 := by
  rw [ddl, normSq_re_im, Complex.sub_re, Complex.sub_im]

/-- The horizontal gap carries most of the distance. -/
theorem Sep.gap_sq (h : Sep W z D c T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    15 / 16 * ddl W z (z + D) s ^ 2 ≤ ((revMap W s (z + D)).re - (revMap W s z).re) ^ 2 := by
  have h1 := h.h1 s hs
  have h2 := h.h2 s hs
  have p1 := im_pos' h.hW h.hz hs.1
  have p2 := im_pos' h.hW h.hw hs.1
  have hd := h.dl_pos hs.1
  have e := h.dl_sq s
  have hc := h.hc4
  set d := ddl W z (z + D) s
  have h3 : ((revMap W s (z + D)).im - (revMap W s z).im) ^ 2 ≤ (d / 4) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> nlinarith
  nlinarith

/-- The right point stays to the right. -/
theorem Sep.gap_pos (h : Sep W z D c T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    0 < (revMap W s (z + D)).re - (revMap W s z).re := by
  have hcont : ContinuousOn (fun s => (revMap W s (z + D)).re - (revMap W s z).re) (Icc 0 T) :=
    (Complex.continuous_re.comp_continuousOn (continuousOn_revMap_time W h.hW h.hw h.hT)).sub
      (Complex.continuous_re.comp_continuousOn (continuousOn_revMap_time W h.hW h.hz h.hT))
  by_contra hn
  push Not at hn
  have h0 : 0 < (revMap W 0 (z + D)).re - (revMap W 0 z).re := by
    rw [revMap_zero' h.hW h.hW0 h.hw, revMap_zero' h.hW h.hW0 h.hz]
    simpa using h.hD
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.1 (hcont.mono (Icc_subset_Icc_right hs.2))
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hn, h0.le⟩)
  have h1 := h.gap_sq ⟨hr.1, hr.2.trans hs.2⟩
  have h2 := h.dl_pos hr.1
  simp only at hr0
  rw [hr0] at h1
  nlinarith

/-- The two norms and the distance. -/
theorem Sep.norm_sq_ge (h : Sep W z D c T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    15 / 16 * ddl W z (z + D) s ^ 2 ≤ ‖revMap W s (z + D)‖ ^ 2 ∧
      ‖revMap W s z‖ ^ 2 ≤ ‖revMap W s (z + D)‖ ^ 2 := by
  have h1 := h.gap_sq hs
  have h2 := h.gap_pos hs
  have h3 := h.h3 s hs
  have h4 := h.h1 s hs
  have h6 := h.hc4
  have p1 := im_pos' h.hW h.hz hs.1
  have hd := h.dl_pos hs.1
  rw [normSq_re_im, normSq_re_im]
  set X := (revMap W s z).re
  set U := (revMap W s (z + D)).re
  set d := ddl W z (z + D) s
  have h5 : (revMap W s z).im ^ 2 ≤ (d / 4) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> nlinarith
  constructor
  · nlinarith [sq_nonneg (revMap W s (z + D)).im]
  · nlinarith [sq_nonneg (revMap W s (z + D)).im]

/-- The left point rises faster. -/
theorem Sep.im_le (h : Sep W z D c T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    (revMap W s (z + D)).im ≤ (revMap W s z).im := by
  have hd := fun r (hr : r ∈ Icc (0 : ℝ) T) =>
    ((hasDeriv_im h.hW h.hw h.hT hr).log (im_pos' h.hW h.hw hr.1).ne').fun_sub
      ((hasDeriv_im h.hW h.hz h.hT hr).log (im_pos' h.hW h.hz hr.1).ne')
  have hanti := FwdClock.antitoneOn_Icc_of_hasDerivWithinAt hd fun r hr => by
    have hr' : r ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hr
    have p1 := im_pos' h.hW h.hz hr'.1
    have p2 := im_pos' h.hW h.hw hr'.1
    have n1 : 0 < ‖revMap W r z‖ ^ 2 := by
      have := p1.trans_le (Complex.im_le_norm _); positivity
    have n2 := (h.norm_sq_ge hr').2
    have e1 : 2 * (revMap W r (z + D)).im / ‖revMap W r (z + D)‖ ^ 2 / (revMap W r (z + D)).im =
        2 / ‖revMap W r (z + D)‖ ^ 2 := by field_simp
    have e2 : 2 * (revMap W r z).im / ‖revMap W r z‖ ^ 2 / (revMap W r z).im =
        2 / ‖revMap W r z‖ ^ 2 := by field_simp
    rw [e1, e2, sub_nonpos]
    exact div_le_div_of_nonneg_left zero_le_two n1 n2
  have h0 := hanti ⟨le_rfl, h.hT⟩ hs hs.1
  simp only [revMap_zero' h.hW h.hW0 h.hw, revMap_zero' h.hW h.hW0 h.hz] at h0
  have e : (z + (D : ℂ)).im = z.im := by simp
  rw [e, sub_self] at h0
  exact (Real.log_le_log_iff (im_pos' h.hW h.hw hs.1) (im_pos' h.hW h.hz hs.1)).1 (by linarith)

theorem re_two_div_mul (a b : ℂ) : (2 / (a * b)).re =
    2 * (a.re * b.re - a.im * b.im) / (‖a‖ ^ 2 * ‖b‖ ^ 2) := by
  have h1 : ‖a‖ ^ 2 * ‖b‖ ^ 2 = Complex.normSq (a * b) := by
    rw [← mul_pow, ← norm_mul, Complex.sq_norm]
  rw [h1, Complex.div_re, Complex.mul_re, Complex.mul_im]
  simp

/-- **The distance does not shrink much.** -/
theorem Sep.dist_ge (h : Sep W z D c T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    D ^ 2 ≤ 2 * ddl W z (z + D) s ^ 2 := by
  have hdE : ∀ r ∈ Icc (0 : ℝ) T, ddl W z (z + D) r ^ 2 = D ^ 2 *
      Real.exp (2 * (∫ q in (0 : ℝ)..r, 2 / (revMap W q (z + D) * revMap W q z)).re) := fun r hr => by
    rw [dl_eq h.hW h.hz h.hw hr.1, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, ← Real.exp_nat_mul]
    norm_num
  have hd := fun r (hr : r ∈ Icc (0 : ℝ) T) =>
    ((((hasDeriv_prim h.hW h.hz h.hw h.hT hr).const_mul 2).exp.const_mul (D ^ 2)).fun_add
      (((hasDeriv_im h.hW h.hz h.hT hr).fun_pow 2).const_mul 4)).fun_neg
  have hanti := FwdClock.antitoneOn_Icc_of_hasDerivWithinAt hd fun r hr => by
    have hr' : r ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hr
    have p1 := im_pos' h.hW h.hz hr'.1
    have p2 := im_pos' h.hW h.hw hr'.1
    have n1 : 0 < ‖revMap W r z‖ ^ 2 := by
      have := p1.trans_le (Complex.im_le_norm _); positivity
    have n2 : 0 < ‖revMap W r (z + D)‖ ^ 2 := by
      have := p2.trans_le (Complex.im_le_norm _); positivity
    have hne1 := revMap_ne_zero_of_im h.hW h.hz hr'.1
    have hne2 := revMap_ne_zero_of_im h.hW h.hw hr'.1
    have g1 := (h.norm_sq_ge hr').1
    have g2 := h.im_le hr'
    have g3 := h.gap_pos hr'
    have g4 := h.h3 r hr'
    have hE := hdE r hr'
    rw [re_two_div_mul]
    set E := Real.exp (2 * (∫ q in (0 : ℝ)..r, 2 / (revMap W q (z + D) * revMap W q z)).re)
    have hS : D ^ 2 * E ≤ 2 * ‖revMap W r (z + D)‖ ^ 2 := by
      rw [← hE]; nlinarith [sq_nonneg (ddl W z (z + D) r)]
    have hS0 : 0 ≤ D ^ 2 * E := by positivity
    set X := (revMap W r z).re
    set Y := (revMap W r z).im
    set U := (revMap W r (z + D)).re
    set V := (revMap W r (z + D)).im
    set N := ‖revMap W r z‖ ^ 2
    set N' := ‖revMap W r (z + D)‖ ^ 2
    have hXU : 0 ≤ U * X := mul_nonneg (by linarith) g4
    have key : -(4 * Y ^ 2 / N * 2) ≤ D ^ 2 * E * (2 * (2 * (U * X - V * Y) / (N' * N))) := by
      have e1 : D ^ 2 * E * (2 * (2 * (U * X - V * Y) / (N' * N))) =
          (D ^ 2 * E) * (4 * (U * X - V * Y)) / (N' * N) := by ring
      have e2 : -(4 * Y ^ 2 / N * 2) = -(8 * Y ^ 2 * N') / (N' * N) := by field_simp; ring
      rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)]
      have e3 : -(Y ^ 2) ≤ U * X - V * Y := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left e3 hS0, mul_le_mul_of_nonneg_right hS (sq_nonneg Y)]
    have e4 : 4 * (((2 : ℕ) : ℝ) * Y ^ (2 - 1) * (2 * Y / N)) = 4 * Y ^ 2 / N * 4 := by
      push_cast; ring
    have h8 : 0 ≤ 4 * Y ^ 2 / N := by positivity
    have goal : 0 ≤ D ^ 2 * (E * (2 * (2 * (U * X - V * Y) / (N' * N)))) +
        4 * (((2 : ℕ) : ℝ) * Y ^ (2 - 1) * (2 * Y / N)) := by
      rw [e4, ← mul_assoc]; linarith
    linarith
  have h0 := hanti ⟨le_rfl, h.hT⟩ hs hs.1
  simp only [← hdE s hs, revMap_zero' h.hW h.hW0 h.hz, intervalIntegral.integral_same,
    Complex.zero_re, mul_zero, Real.exp_zero, mul_one] at h0
  have h1 := h.h1 s hs
  have h2 := h.hc4
  have p1 := im_pos' h.hW h.hz hs.1
  have hd := h.dl_pos hs.1
  have h5 : (revMap W s z).im ^ 2 ≤ (ddl W z (z + D) s / 4) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> nlinarith
  nlinarith [sq_nonneg z.im]

/-- **The derivative at the right point is at most the distance ratio**, up to a small power. -/
theorem Sep.ld_le (h : Sep W z D c T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    ld W (z + D) s ≤ (∫ q in (0 : ℝ)..s, 2 / (revMap W q (z + D) * revMap W q z)).re +
      8 * c ^ 2 * Real.log (1 + 2 * (revMap W s z).im ^ 2 / (c ^ 2 * D ^ 2)) := by
  have hc := h.hc
  have hD := h.hD
  set G : ℝ → ℝ := fun r => D ^ 2 / 2 + (revMap W r z).im ^ 2 / c ^ 2 with hG
  have hG0 : ∀ r, 0 < G r := fun r => by simp only [hG]; positivity
  have hd := fun r (hr : r ∈ Icc (0 : ℝ) T) =>
    ((hasDeriv_ld h.hW h.hw h.hT hr).fun_sub (hasDeriv_prim h.hW h.hz h.hw h.hT hr)).fun_sub
      (((((hasDeriv_im h.hW h.hz h.hT hr).fun_pow 2).div_const (c ^ 2)).const_add
        (D ^ 2 / 2)).log (hG0 r).ne' |>.const_mul (8 * c ^ 2))
  have hanti := FwdClock.antitoneOn_Icc_of_hasDerivWithinAt hd fun r hr => by
    have hr' : r ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hr
    have p1 := im_pos' h.hW h.hz hr'.1
    have p2 := im_pos' h.hW h.hw hr'.1
    have n1 : 0 < ‖revMap W r z‖ ^ 2 := by
      have := p1.trans_le (Complex.im_le_norm _); positivity
    have n2 : 0 < ‖revMap W r (z + D)‖ ^ 2 := by
      have := p2.trans_le (Complex.im_le_norm _); positivity
    have hne1 := revMap_ne_zero_of_im h.hW h.hz hr'.1
    have hne2 := revMap_ne_zero_of_im h.hW h.hw hr'.1
    have g1 := (h.norm_sq_ge hr').1
    have g2 := h.im_le hr'
    have g3 := h.gap_pos hr'
    have g4 := h.h3 r hr'
    have g5 := h.dist_ge hr'
    have g6 := h.h1 r hr'
    have hdp := h.dl_pos hr'.1
    have hG8 : G r ≤ 8 * ‖revMap W r (z + D)‖ ^ 2 := by
      have a1 : (revMap W r z).im ^ 2 / c ^ 2 ≤ ddl W z (z + D) r ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (revMap W r z).im ^ 2 ≤ (c * ddl W z (z + D) r) ^ 2 := by gcongr
        nlinarith
      simp only [hG]
      nlinarith [sq_nonneg (ddl W z (z + D) r)]
    have hGr := hG0 r
    rw [sq (revMap W r (z + D)), re_two_div_mul, re_two_div_mul]
    change _ - _ - 8 * c ^ 2 * (_ / G r) ≤ 0
    have eN' := normSq_re_im (revMap W r (z + D))
    have eN := normSq_re_im (revMap W r z)
    set X := (revMap W r z).re
    set Y := (revMap W r z).im
    set U := (revMap W r (z + D)).re
    set V := (revMap W r (z + D)).im
    set N := ‖revMap W r z‖ ^ 2
    set N' := ‖revMap W r (z + D)‖ ^ 2
    have k1 : 2 * (U * U - V * V) / (N' * N') - 2 * (U * X - V * Y) / (N' * N) ≤
        4 * Y ^ 2 / (N * N') := by
      have a1 : 2 * (U * U - V * V) / (N' * N') ≤ 2 / N' := by
        rw [div_le_div_iff₀ (by positivity) n2]
        have : U * U - V * V ≤ N' := by rw [eN']; nlinarith [sq_nonneg V]
        nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg n2.le zero_le_two)]
      have a2 : 2 / N' - 2 * (U * X - V * Y) / (N' * N) = 2 * (N - (U * X - V * Y)) / (N * N') := by
        field_simp
      have a3 : 2 * (N - (U * X - V * Y)) / (N * N') ≤ 4 * Y ^ 2 / (N * N') := by
        rw [div_le_div_iff_of_pos_right (by positivity), eN]
        nlinarith [mul_nonneg g3.le g4, mul_le_mul_of_nonneg_right g2 p1.le]
      linarith
    have k2 : 4 * Y ^ 2 / (N * N') ≤ 8 * c ^ 2 * (((2 : ℕ) : ℝ) * Y ^ (2 - 1) * (2 * Y / N) / c ^ 2 / G r) := by
      have e1 : 8 * c ^ 2 * (((2 : ℕ) : ℝ) * Y ^ (2 - 1) * (2 * Y / N) / c ^ 2 / G r) =
          32 * Y ^ 2 / (N * G r) := by
        push_cast; field_simp; ring
      rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hG8 (show 0 ≤ 4 * Y ^ 2 * N by positivity)]
    linarith
  have h0 := hanti ⟨le_rfl, h.hT⟩ hs hs.1
  have hl : ld W (z + D) 0 = 0 := by simp [ld]
  simp only [hl, intervalIntegral.integral_same, Complex.zero_re, sub_zero, zero_sub] at h0
  have h1 : Real.log (D ^ 2 / 2 + (revMap W s z).im ^ 2 / c ^ 2) -
      Real.log (D ^ 2 / 2 + (revMap W 0 z).im ^ 2 / c ^ 2) ≤
      Real.log (1 + 2 * (revMap W s z).im ^ 2 / (c ^ 2 * D ^ 2)) := by
    have e : D ^ 2 / 2 + (revMap W s z).im ^ 2 / c ^ 2 =
        D ^ 2 / 2 * (1 + 2 * (revMap W s z).im ^ 2 / (c ^ 2 * D ^ 2)) := by field_simp
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have : Real.log (D ^ 2 / 2) ≤ Real.log (D ^ 2 / 2 + (revMap W 0 z).im ^ 2 / c ^ 2) :=
      Real.log_le_log (by positivity) (le_add_of_nonneg_right (by positivity))
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8 * c ^ 2 by positivity)
  rw [mul_sub] at h2
  linarith

end IGBlueprint.Lib.ExtMillerWu
