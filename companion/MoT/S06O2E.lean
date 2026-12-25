import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N76_1FinRefl
import MoT.S06O2K
import MoT.S06O1A

/-!
# O2, part E: the kernels of the models in the strip chart are rough
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

/-- `-log u`. -/
def lu (p : ℝ × ℝ) : ℝ := -Real.log (uu p.1 p.2)

theorem uu_le_one {p : ℝ × ℝ} (hp : p ∈ Sq) : uu p.1 p.2 ≤ 1 := (uu_le_dep hp.1 hp.2).trans (dep_le_one _)

theorem lu_nonneg {p : ℝ × ℝ} (hp : p ∈ Sq) : 0 ≤ lu p :=
  neg_nonneg.2 (Real.log_nonpos (uu_nonneg hp.1 hp.2) (uu_le_one hp))

theorem uu_rpow {p : ℝ × ℝ} (hp : p ∈ Sq) (hne : p.1 ≠ p.2) (s : ℝ) : uu p.1 p.2 ^ (-s) = Real.exp (s * lu p) := by
  rw [Real.rpow_def_of_pos (uu_pos hp.1 hp.2 hne), lu]; congr 1; ring

theorem uu_symm (y y' : ℝ) : uu y y' = uu y' y := by unfold uu; rw [abs_sub_comm]; ring

theorem uu_le_min {y y' : ℝ} (hy : y ∈ Ioo 0 π) (hy' : y' ∈ Ioo 0 π) : uu y y' ≤ min 1 |y - y'| := by
  have h1 := dep_pos hy
  have h2 := dep_pos hy'
  unfold uu
  refine mul_le_of_le_one_left (le_min zero_le_one (abs_nonneg _)) ?_
  nlinarith [dep_le_one y, dep_le_one y']

/-- Logarithmic size, and Lipschitz in the first horizontal variable. -/
structure LogKer (K : ℂ → ℂ → ℝ) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  size : ∀ R : ℝ, 1 ≤ R → ∀ t t' : ℝ, |t| ≤ R → |t'| ≤ R → ∀ p ∈ Sq, p.1 ≠ p.2 →
    |K (pt2 t p.1) (pt2 t' p.2)| ≤ c * (R + lu p)
  lip : ∀ R : ℝ, 1 ≤ R → ∀ a a' b : ℝ, |a| ≤ R → |a'| ≤ R → |b| ≤ R → ∀ p ∈ Sq, p.1 ≠ p.2 →
    |K (pt2 a p.1) (pt2 b p.2) - K (pt2 a' p.1) (pt2 b p.2)| ≤ |a - a'| * Real.exp (c * (R + lu p))

theorem LogKer.rough {K : ℂ → ℂ → ℝ} {c : ℝ} (h : LogKer K c) (hm : Measurable (Function.uncurry K)) :
    ∃ C θ, Rough K C θ := by
  have hc := h.one_le
  have hc0 : 0 < c := by linarith
  refine ⟨160 * c, 1 / (16 * c), hm, by linarith, by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · intro R hR t t' ht ht' p hp hne
    refine (h.size R hR t t' ht ht' p hp hne).trans ?_
    have hL := lu_nonneg hp
    rw [uu_rpow hp hne]
    have h1 := Real.add_one_le_exp (1 / 8 * lu p)
    have h2 : R + lu p ≤ 160 * R * Real.exp (1 / 8 * lu p) := by nlinarith [Real.exp_pos (1 / 8 * lu p)]
    calc c * (R + lu p) ≤ c * (160 * R * Real.exp (1 / 8 * lu p)) := by gcongr
      _ = _ := by ring
  · intro R hR a a' b b' ha ha' hb hb' τ hτ hτ1 h1 h2 p hp hne
    have hL := lu_nonneg hp
    set D := |K (pt2 a p.1) (pt2 b p.2) - K (pt2 a' p.1) (pt2 b p.2) - (K (pt2 a p.1) (pt2 b' p.2) - K (pt2 a' p.1) (pt2 b' p.2))|
    set S := R + lu p
    have hS : 1 ≤ S := by simp only [S]; linarith
    have hD : 0 ≤ D := abs_nonneg _
    have hA : D ≤ 4 * (c * S) := by
      have e1 := h.size R hR a b ha hb p hp hne
      have e2 := h.size R hR a' b ha' hb p hp hne
      have e3 := h.size R hR a b' ha hb' p hp hne
      have e4 := h.size R hR a' b' ha' hb' p hp hne
      rw [abs_le] at e1 e2 e3 e4
      rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
    have hB : D ≤ 2 * (τ * Real.exp (c * S)) := by
      have e1 := h.lip R hR a a' b ha ha' hb p hp hne
      have e2 := h.lip R hR a a' b' ha ha' hb' p hp hne
      have e3 : |a - a'| * Real.exp (c * S) ≤ τ * Real.exp (c * S) := by gcongr
      exact (abs_sub _ _).trans (by linarith)
    set B := 2 * (τ * Real.exp (c * S))
    have hB0 : 0 < B := by positivity
    set θ := 1 / (16 * c)
    have hθ : 0 < θ := by positivity
    have hθ1 : θ ≤ 1 := by simp only [θ]; rw [div_le_one (by positivity)]; linarith
    have hAB : D ≤ (4 * (c * S) + 1) * B ^ θ := by
      have hBθ : 0 < B ^ θ := Real.rpow_pos_of_pos hB0 _
      rcases le_total 1 B with h1 | h1
      · have := Real.one_le_rpow h1 hθ.le
        nlinarith [mul_pos hc0 (show (0 : ℝ) < S by linarith)]
      · have h3 : B ≤ B ^ θ := by
          conv_lhs => rw [← Real.rpow_one B]
          exact Real.rpow_le_rpow_of_exponent_ge hB0 h1 hθ1
        nlinarith [mul_pos hc0 (show (0 : ℝ) < S by linarith)]
    have hBe : B ^ θ ≤ 2 * (τ ^ θ * Real.exp (S / 16)) := by
      simp only [B]
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hτ.le (Real.exp_pos _).le, ← Real.exp_mul]
      have e1 : c * S * θ = S / 16 := by simp only [θ]; field_simp
      rw [e1]
      gcongr
      calc (2 : ℝ) ^ θ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
        _ = 2 := Real.rpow_one _
    have hSe : S ≤ 16 * Real.exp (S / 16) := by linarith [Real.add_one_le_exp (S / 16)]
    have hE : Real.exp (S / 16) * Real.exp (S / 16) ≤ Real.exp (160 * c * R) * uu p.1 p.2 ^ (-(1 / 8) : ℝ) := by
      rw [uu_rpow hp hne, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      simp only [S]
      nlinarith
    have hτθ : 0 < τ ^ θ := Real.rpow_pos_of_pos hτ _
    calc D ≤ (4 * (c * S) + 1) * B ^ θ := hAB
      _ ≤ (5 * c * S) * (2 * (τ ^ θ * Real.exp (S / 16))) := by
          gcongr; nlinarith
      _ ≤ (5 * c * (16 * Real.exp (S / 16))) * (2 * (τ ^ θ * Real.exp (S / 16))) := by gcongr
      _ = 160 * c * τ ^ θ * (Real.exp (S / 16) * Real.exp (S / 16)) := by ring
      _ ≤ 160 * c * τ ^ θ * (Real.exp (160 * c * R) * uu p.1 p.2 ^ (-(1 / 8) : ℝ)) := by gcongr
      _ = _ := by ring

theorem LogKer.add {K K' : ℂ → ℂ → ℝ} {c c' : ℝ} (h : LogKer K c) (h' : LogKer K' c') :
    LogKer (fun z w => K z w + K' z w) (c + c' + 1) := by
  have hc := h.one_le
  have hc' := h'.one_le
  refine ⟨by linarith, fun R hR t t' ht ht' p hp hne => ?_, fun R hR a a' b ha ha' hb p hp hne => ?_⟩
  · have hL := lu_nonneg hp
    refine (abs_add_le _ _).trans ((add_le_add (h.size R hR t t' ht ht' p hp hne) (h'.size R hR t t' ht ht' p hp hne)).trans ?_)
    nlinarith
  · have hL := lu_nonneg hp
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (h.lip R hR a a' b ha ha' hb p hp hne) (h'.lip R hR a a' b ha ha' hb p hp hne)).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    set S := R + lu p
    have hS : 1 ≤ S := by simp only [S]; linarith
    have e1 : Real.exp (c * S) ≤ Real.exp ((c + c') * S) := Real.exp_le_exp.2 (by nlinarith)
    have e2 : Real.exp (c' * S) ≤ Real.exp ((c + c') * S) := Real.exp_le_exp.2 (by nlinarith)
    have e3 : (2 : ℝ) ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
    calc Real.exp (c * S) + Real.exp (c' * S) ≤ 2 * Real.exp ((c + c') * S) := by linarith
      _ ≤ Real.exp S * Real.exp ((c + c') * S) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem LogKer.congr {K K' : ℂ → ℂ → ℝ} {c : ℝ} (h : LogKer K c)
    (e : ∀ t t', ∀ p ∈ Sq, K' (pt2 t p.1) (pt2 t' p.2) = K (pt2 t p.1) (pt2 t' p.2)) : LogKer K' c := by
  refine ⟨h.one_le, fun R hR t t' ht ht' p hp hne => ?_, fun R hR a a' b ha ha' hb p hp hne => ?_⟩
  · rw [e _ _ p hp]; exact h.size R hR t t' ht ht' p hp hne
  · rw [e _ _ p hp, e _ _ p hp]; exact h.lip R hR a a' b ha ha' hb p hp hne

/-- Bounds which make `-log |g|` a logarithmic kernel. -/
structure LogG (g : ℂ → ℂ → ℂ) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  lower : ∀ R : ℝ, 1 ≤ R → ∀ t t' : ℝ, |t| ≤ R → |t'| ≤ R → ∀ p ∈ Sq, p.1 ≠ p.2 →
    Real.exp (-(c * (R + lu p))) ≤ ‖g (pt2 t p.1) (pt2 t' p.2)‖
  upper : ∀ R : ℝ, 1 ≤ R → ∀ t t' : ℝ, |t| ≤ R → |t'| ≤ R → ∀ p ∈ Sq, p.1 ≠ p.2 →
    ‖g (pt2 t p.1) (pt2 t' p.2)‖ ≤ Real.exp (c * (R + lu p))
  lip : ∀ R : ℝ, 1 ≤ R → ∀ a a' b : ℝ, |a| ≤ R → |a'| ≤ R → |b| ≤ R → ∀ p ∈ Sq, p.1 ≠ p.2 →
    ‖g (pt2 a p.1) (pt2 b p.2) - g (pt2 a' p.1) (pt2 b p.2)‖ ≤ |a - a'| * Real.exp (c * (R + lu p))

theorem log_sub_le {u v m : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) : Real.log u - Real.log v ≤ |u - v| / m := by
  have hu0 := hm.trans_le hu
  have hv0 := hm.trans_le hv
  rw [← Real.log_div hu0.ne' hv0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hu0 hv0)).trans ?_
  have : u / v - 1 = (u - v) / v := by field_simp
  rw [this]
  calc (u - v) / v ≤ |u - v| / v := by gcongr; exact le_abs_self _
    _ ≤ _ := by gcongr

theorem LogG.logKer {g : ℂ → ℂ → ℂ} {c : ℝ} (h : LogG g c) : LogKer (fun z w => -Real.log ‖g z w‖) (2 * c) := by
  have hc := h.one_le
  refine ⟨by linarith, fun R hR t t' ht ht' p hp hne => ?_, fun R hR a a' b ha ha' hb p hp hne => ?_⟩
  · have hL := lu_nonneg hp
    have h1 := h.lower R hR t t' ht ht' p hp hne
    have h2 := h.upper R hR t t' ht ht' p hp hne
    have h3 := Real.log_le_log (Real.exp_pos _) h1
    have h4 := Real.log_le_log ((Real.exp_pos _).trans_le h1) h2
    rw [Real.log_exp] at h3 h4
    have : 0 ≤ c * (R + lu p) := by positivity
    rw [abs_neg, abs_le]; constructor <;> linarith
  · have h1 := h.lower R hR a b ha hb p hp hne
    have h2 := h.lower R hR a' b ha' hb p hp hne
    have h3 := h.lip R hR a a' b ha ha' hb p hp hne
    have h4 := (abs_norm_sub_norm_le _ _).trans h3
    have hpos := Real.exp_pos (-(c * (R + lu p)))
    have e : |a - a'| * Real.exp (2 * c * (R + lu p)) = |a - a'| * Real.exp (c * (R + lu p)) / Real.exp (-(c * (R + lu p))) := by
      rw [Real.exp_neg, div_inv_eq_mul, mul_assoc |a - a'|, ← Real.exp_add]; congr 2; ring
    rw [e]
    have h5 := (log_sub_le hpos h1 h2).trans (div_le_div_of_nonneg_right h4 hpos.le)
    have h6 := log_sub_le hpos h2 h1
    rw [abs_sub_comm] at h6
    have h7 := h6.trans (div_le_div_of_nonneg_right h4 hpos.le)
    rw [abs_le]; constructor <;> linarith

/-! ## A conformal map of the strip -/

theorem pt2_strip {t y : ℝ} (hy : y ∈ Ioo 0 π) : pt2 t y ∈ stripArea := points_strip ▸ pt2_mem hy

section
variable {F : ℂ → ℂ} {k : ℝ}

theorem size_depth_le (hk : 1 ≤ k) {R t : ℝ} (hR : 1 ≤ R) (ht : |t| ≤ R) {p : ℝ × ℝ} (hp : p ∈ Sq) (hne : p.1 ≠ p.2) {y : ℝ}
    (hy : y ∈ Ioo 0 π) (huy : uu p.1 p.2 ≤ dep y) :
    k * (S06O1.size (pt2 t y) + |Real.log (S06O1.depth (pt2 t y))|) ≤ 2 * k * (R + lu p) := by
  have hL := lu_nonneg hp
  have h1 : S06O1.size (pt2 t y) = 1 + |t| := rfl
  have h2 : S06O1.depth (pt2 t y) = dep y := rfl
  rw [h1, h2, abs_of_nonpos (Real.log_nonpos (dep_pos hy).le (dep_le_one y))]
  have h3 := Real.log_le_log (uu_pos hp.1 hp.2 hne) huy
  have h4 : -Real.log (dep y) ≤ lu p := by unfold lu; linarith
  nlinarith

theorem low_le (hk : 1 ≤ k) {R t : ℝ} (hR : 1 ≤ R) (ht : |t| ≤ R) {p : ℝ × ℝ} (hp : p ∈ Sq) (hne : p.1 ≠ p.2) {y : ℝ}
    (hy : y ∈ Ioo 0 π) (huy : uu p.1 p.2 ≤ dep y) :
    Real.exp (-(2 * k * (R + lu p))) ≤ Real.exp (-(k * S06O1.size (pt2 t y))) * S06O1.depth (pt2 t y) ^ k := by
  have h := size_depth_le hk hR ht hp hne hy huy
  have h2 : S06O1.depth (pt2 t y) = dep y := rfl
  rw [abs_of_nonpos (Real.log_nonpos (by rw [h2]; exact (dep_pos hy).le) (by rw [h2]; exact dep_le_one y))] at h
  rw [Real.rpow_def_of_pos (by rw [h2]; exact dep_pos hy), ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

variable (hD : S06O1.Distorts F k)
include hD

theorem F_norm_le {R t : ℝ} (hR : 1 ≤ R) (ht : |t| ≤ R) {p : ℝ × ℝ} (hp : p ∈ Sq) (hne : p.1 ≠ p.2) {y : ℝ}
    (hy : y ∈ Ioo 0 π) (huy : uu p.1 p.2 ≤ dep y) : ‖F (pt2 t y)‖ ≤ Real.exp (2 * k * (R + lu p)) := by
  have h1 := (hD.log_norm _ (pt2_strip hy)).trans (size_depth_le hD.one_le hR ht hp hne hy huy)
  rcases (norm_nonneg (F (pt2 t y))).eq_or_lt with h0 | h0
  · rw [← h0]; exact (Real.exp_pos _).le
  · rw [← Real.log_le_iff_le_exp h0]
    exact (le_max_right _ _).trans h1

theorem F_lip (hd : DifferentiableOn ℂ F stripArea) {R a a' : ℝ} (hR : 1 ≤ R) (ha : |a| ≤ R) (ha' : |a'| ≤ R) {p : ℝ × ℝ}
    (hp : p ∈ Sq) (hne : p.1 ≠ p.2) {y : ℝ} (hy : y ∈ Ioo 0 π) (huy : uu p.1 p.2 ≤ dep y) :
    ‖F (pt2 a y) - F (pt2 a' y)‖ ≤ |a - a'| * Real.exp (2 * k * (R + lu p)) := by
  have hconv : Convex ℝ {z : ℂ | z.im = y ∧ |z.re| ≤ R} := by
    have h1 : Convex ℝ {z : ℂ | z.im = y} := (convex_singleton y).is_linear_preimage Complex.imLm.isLinear
    have h2 : Convex ℝ {z : ℂ | z.re ∈ Icc (-R) R} := (convex_Icc (-R) R).is_linear_preimage Complex.reLm.isLinear
    convert h1.inter h2 using 1
    ext z; simp [abs_le]
  have hz : ∀ z : ℂ, z.im = y ∧ |z.re| ≤ R → z = pt2 z.re y := fun z hz => Complex.ext rfl hz.1
  have h := hconv.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := F) (C := Real.exp (2 * k * (R + lu p)))
    (x := pt2 a' y) (y := pt2 a y) (fun z hz' => ?_) (fun z hz' => ?_) ⟨rfl, ha'⟩ ⟨rfl, ha⟩
  · have e : ‖pt2 a y - pt2 a' y‖ = |a - a'| := by
      have : pt2 a y - pt2 a' y = ((a - a' : ℝ) : ℂ) := Complex.ext (by simp [pt2]) (by simp [pt2])
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [e, mul_comm] at h; exact h
  · have hs : z ∈ stripArea := by rw [hz z hz']; exact pt2_strip hy
    exact hd.differentiableAt (S06O1.isOpen_strip.mem_nhds hs)
  · have hs : z ∈ stripArea := by rw [hz z hz']; exact pt2_strip hy
    have h1 := hD.log_deriv z hs
    have h2 := size_depth_le hD.one_le hR hz'.2 hp hne hy huy
    rw [← hz z hz'] at h2
    rw [← Real.log_le_iff_le_exp (norm_pos_iff.2 (hD.deriv_ne z hs))]
    exact (le_abs_self _).trans (h1.trans h2)

omit hD in
theorem uu_le_dep' {p : ℝ × ℝ} (hp : p ∈ Sq) : uu p.1 p.2 ≤ dep p.2 := by
  rw [uu_symm]; exact uu_le_dep hp.2 hp.1

omit hD in
theorem exp_two {c R : ℝ} {p : ℝ × ℝ} (hR : 1 ≤ R) (hp : p ∈ Sq) :
    2 * Real.exp (c * (R + lu p)) ≤ Real.exp ((c + 1) * (R + lu p)) := by
  have hL := lu_nonneg hp
  rw [show (c + 1) * (R + lu p) = (R + lu p) + c * (R + lu p) by ring, Real.exp_add]
  gcongr
  linarith [Real.add_one_le_exp (R + lu p)]

omit hD in
theorem exp_mono {c R : ℝ} {p : ℝ × ℝ} (hR : 1 ≤ R) (hp : p ∈ Sq) :
    Real.exp (c * (R + lu p)) ≤ Real.exp ((c + 1) * (R + lu p)) := by
  have := exp_two (c := c) hR hp
  linarith [Real.exp_pos (c * (R + lu p))]

theorem logG_sub (hd : DifferentiableOn ℂ F stripArea) : LogG (fun z w => F z - F w) (2 * k + 1) := by
  have hk := hD.one_le
  refine ⟨by linarith, fun R hR t t' ht ht' p hp hne => ?_, fun R hR t t' ht ht' p hp hne => ?_,
    fun R hR a a' b ha ha' hb p hp hne => ?_⟩
  · refine le_trans ?_ (hD.sep _ (pt2_strip hp.1) _ (pt2_strip hp.2))
    have hu := uu_pos hp.1 hp.2 hne
    have h1 := low_le hk hR ht hp hne hp.1 (uu_le_dep hp.1 hp.2)
    have h2 : uu p.1 p.2 ≤ min 1 ‖pt2 t p.1 - pt2 t' p.2‖ :=
      (uu_le_min hp.1 hp.2).trans (min_le_min_left _ (Complex.abs_im_le_norm (pt2 t p.1 - pt2 t' p.2)))
    refine le_trans ?_ (mul_le_mul h1 h2 hu.le ((Real.exp_pos _).le.trans h1))
    have h3 : uu p.1 p.2 = Real.exp (-lu p) := by rw [lu, neg_neg, Real.exp_log hu]
    rw [h3, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · have h1 := F_norm_le hD hR ht hp hne hp.1 (uu_le_dep hp.1 hp.2)
    have h2 := F_norm_le hD hR ht' hp hne hp.2 (uu_le_dep' hp)
    exact (norm_sub_le _ _).trans ((by linarith : _ ≤ 2 * Real.exp (2 * k * (R + lu p))).trans (exp_two hR hp))
  · rw [sub_sub_sub_cancel_right]
    exact (F_lip hD hd hR ha ha' hp hne hp.1 (uu_le_dep hp.1 hp.2)).trans
      (mul_le_mul_of_nonneg_left (exp_mono hR hp) (abs_nonneg _))

theorem logG_conj (hd : DifferentiableOn ℂ F stripArea) (hF : ∀ z ∈ stripArea, 0 < (F z).im) :
    LogG (fun z w => F z - star (F w)) (2 * k + 1) := by
  have hk := hD.one_le
  refine ⟨by linarith, fun R hR t t' ht ht' p hp hne => ?_, fun R hR t t' ht ht' p hp hne => ?_,
    fun R hR a a' b ha ha' hb p hp hne => ?_⟩
  · have hout : star (F (pt2 t' p.2)) ∉ F '' stripArea := by
      rintro ⟨u, hu, e⟩
      have h1 := hF u hu
      have h2 := hF _ (pt2_strip (t := t') hp.2)
      rw [e] at h1
      have h3 : (star (F (pt2 t' p.2))).im = -(F (pt2 t' p.2)).im := Complex.conj_im _
      linarith
    refine le_trans ?_ (hD.sep_out _ (pt2_strip hp.1) _ hout)
    refine le_trans ?_ (low_le hk hR ht hp hne hp.1 (uu_le_dep hp.1 hp.2))
    exact Real.exp_le_exp.2 (by nlinarith [lu_nonneg hp])
  · have h1 := F_norm_le hD hR ht hp hne hp.1 (uu_le_dep hp.1 hp.2)
    have h2 := F_norm_le hD hR ht' hp hne hp.2 (uu_le_dep' hp)
    refine (norm_sub_le _ _).trans (le_trans ?_ (exp_two hR hp))
    rw [norm_star]; linarith
  · rw [sub_sub_sub_cancel_right]
    exact (F_lip hD hd hR ha ha' hp hne hp.1 (uu_le_dep hp.1 hp.2)).trans
      (mul_le_mul_of_nonneg_left (exp_mono hR hp) (abs_nonneg _))

theorem logG_disk (hd : DifferentiableOn ℂ F stripArea) (hF : ∀ z ∈ stripArea, ‖F z‖ < 1) :
    LogG (fun z w => 1 - F z * star (F w)) (2 * k + 1) := by
  have hk := hD.one_le
  refine ⟨by linarith, fun R hR t t' ht ht' p hp hne => ?_, fun R hR t t' ht ht' p hp hne => ?_,
    fun R hR a a' b ha ha' hb p hp hne => ?_⟩
  · set z := F (pt2 t p.1)
    set w := F (pt2 t' p.2)
    have hz : ‖z‖ < 1 := hF _ (pt2_strip hp.1)
    have hw : ‖w‖ < 1 := hF _ (pt2_strip hp.2)
    have h1 : 1 - ‖z‖ ≤ ‖1 - z * star w‖ := by
      have h2 : ‖z * star w‖ ≤ ‖z‖ := by rw [norm_mul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg _) hw.le
      have h3 := norm_sub_norm_le (1 : ℂ) (z * star w)
      rw [norm_one] at h3; linarith
    refine le_trans ?_ h1
    have hout : ∃ q : ℂ, q ∉ F '' stripArea ∧ ‖z - q‖ = 1 - ‖z‖ := by
      by_cases h0 : z = 0
      · refine ⟨1, ?_, by rw [h0]; simp⟩
        rintro ⟨u, hu, e⟩
        have := hF u hu
        rw [e, norm_one] at this; exact lt_irrefl _ this
      · have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using h0
        have hn' : 0 < ‖z‖ := norm_pos_iff.2 h0
        refine ⟨z / ‖z‖, ?_, ?_⟩
        · rintro ⟨u, hu, e⟩
          have := hF u hu
          rw [e, norm_div, Complex.norm_real, norm_norm, div_self hn'.ne'] at this
          exact lt_irrefl _ this
        · have : z - z / ‖z‖ = -(z / ‖z‖) * ((1 - ‖z‖ : ℝ) : ℂ) := by push_cast; field_simp; ring
          rw [this, norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, div_self hn'.ne', one_mul,
            Real.norm_of_nonneg (by linarith)]
    obtain ⟨q, hq, e⟩ := hout
    rw [← e]
    refine le_trans ?_ (hD.sep_out _ (pt2_strip hp.1) _ hq)
    refine le_trans ?_ (low_le hk hR ht hp hne hp.1 (uu_le_dep hp.1 hp.2))
    exact Real.exp_le_exp.2 (by nlinarith [lu_nonneg hp])
  · have hz : ‖F (pt2 t p.1)‖ < 1 := hF _ (pt2_strip hp.1)
    have hw : ‖F (pt2 t' p.2)‖ < 1 := hF _ (pt2_strip hp.2)
    refine le_trans ?_ (exp_two hR hp)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_star]
    have h1 : ‖F (pt2 t p.1)‖ * ‖F (pt2 t' p.2)‖ ≤ 1 := by nlinarith [norm_nonneg (F (pt2 t p.1)), norm_nonneg (F (pt2 t' p.2))]
    have h2 : 1 ≤ Real.exp (2 * k * (R + lu p)) := Real.one_le_exp (by have := lu_nonneg hp; positivity)
    linarith
  · have hw : ‖F (pt2 b p.2)‖ < 1 := hF _ (pt2_strip hp.2)
    have e : 1 - F (pt2 a p.1) * star (F (pt2 b p.2)) - (1 - F (pt2 a' p.1) * star (F (pt2 b p.2))) =
      -((F (pt2 a p.1) - F (pt2 a' p.1)) * star (F (pt2 b p.2))) := by ring
    rw [e, norm_neg, norm_mul, norm_star]
    refine (mul_le_of_le_one_right (norm_nonneg _) hw.le).trans ?_
    exact (F_lip hD hd hR ha ha' hp hne hp.1 (uu_le_dep hp.1 hp.2)).trans
      (mul_le_mul_of_nonneg_left (exp_mono hR hp) (abs_nonneg _))

end

end MoT.S06O2
