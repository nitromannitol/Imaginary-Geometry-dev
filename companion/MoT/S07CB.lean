import MoT.S07CA

/-!
# 7.3, part B: one time step at a point `z`

On a cell `[a,b]` the driver is `W_s - W_a = γ (β_s - β_a) - r ∫_a^s ζ`. The step of `log ‖fl‖` is its Itô
expansion up to `C · err`, `err = w · min(1, w + o) + |Δβ|³`, with the weight `w = (b-a) + ∫_a^b |ζ|` and the
oscillation `o` of `β`. The constant does not depend on `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper QuantumZipper.TwoPoint

namespace MoT.S07C

/-- The weight of a cell. -/
def wt (ζ : ℝ → ℝ) (a b : ℝ) : ℝ := (b - a) + ∫ x in a..b, |ζ x|

/-- The small factor of a cell. -/
def mm (ζ : ℝ → ℝ) (a b o : ℝ) : ℝ := min 1 (wt ζ a b + o)

/-- The error of a cell. -/
def err (β ζ : ℝ → ℝ) (a b o : ℝ) : ℝ := wt ζ a b * mm ζ a b o + |β b - β a| ^ 3

/-- One cell of the time grid. -/
structure Cell (γ r : ℝ) (W β ζ : ℝ → ℝ) (a b o M : ℝ) : Prop where
  a0 : 0 ≤ a
  ab : a ≤ b
  contW : Continuous W
  drive : ∀ s ∈ Icc a b, W s - W a = γ * (β s - β a) - r * ∫ x in a..s, ζ x
  int : IntervalIntegrable ζ volume a b
  osc : ∀ s ∈ Icc a b, |β s - β a| ≤ o
  mass : wt ζ a b ≤ M

namespace Cell

variable {γ r : ℝ} {W β ζ : ℝ → ℝ} {a b o M δ : ℝ}

theorem absint (c : Cell γ r W β ζ a b o M) : 0 ≤ ∫ x in a..b, |ζ x| :=
  intervalIntegral.integral_nonneg c.ab fun _ _ => abs_nonneg _

theorem w0 (c : Cell γ r W β ζ a b o M) : 0 ≤ wt ζ a b := add_nonneg (sub_nonneg.2 c.ab) c.absint

theorem len_le (c : Cell γ r W β ζ a b o M) : b - a ≤ wt ζ a b := le_add_of_nonneg_right c.absint

theorem o0 (c : Cell γ r W β ζ a b o M) : 0 ≤ o := (abs_nonneg _).trans (c.osc a ⟨le_rfl, c.ab⟩)

theorem q_le (c : Cell γ r W β ζ a b o M) : |β b - β a| ≤ o := c.osc b ⟨c.ab, le_rfl⟩

theorem M0 (c : Cell γ r W β ζ a b o M) : 0 ≤ M := c.w0.trans c.mass

theorem m0 (c : Cell γ r W β ζ a b o M) : 0 ≤ mm ζ a b o := le_min zero_le_one (add_nonneg c.w0 c.o0)

theorem wm0 (c : Cell γ r W β ζ a b o M) : 0 ≤ wt ζ a b * mm ζ a b o := mul_nonneg c.w0 c.m0

theorem wm_le (c : Cell γ r W β ζ a b o M) : wt ζ a b * mm ζ a b o ≤ err β ζ a b o :=
  le_add_of_nonneg_right (by positivity)

theorem q3_le (c : Cell γ r W β ζ a b o M) : |β b - β a| ^ 3 ≤ err β ζ a b o :=
  le_add_of_nonneg_left c.wm0

theorem err0 (c : Cell γ r W β ζ a b o M) : 0 ≤ err β ζ a b o := c.wm0.trans c.wm_le

theorem w_le_m (c : Cell γ r W β ζ a b o M) : wt ζ a b ≤ (1 + M) * mm ζ a b o := by
  have h1 := c.w0; have h2 := c.mass; have h3 := c.o0; have h4 := c.M0
  rw [mm]
  rcases min_cases (1 : ℝ) (wt ζ a b + o) with h | h
  · rw [h.1]; linarith
  · rw [h.1]; nlinarith

theorem w_sq (c : Cell γ r W β ζ a b o M) : wt ζ a b ^ 2 ≤ (1 + M) * err β ζ a b o := by
  have h1 := mul_le_mul_of_nonneg_left c.w_le_m c.w0
  have h2 := mul_le_mul_of_nonneg_left c.wm_le (by linarith [c.M0] : 0 ≤ 1 + M)
  nlinarith

theorem w_cu (c : Cell γ r W β ζ a b o M) : wt ζ a b ^ 3 ≤ M * (1 + M) * err β ζ a b o := by
  have h1 := mul_le_mul c.mass c.w_sq (sq_nonneg _) c.M0
  nlinarith

theorem w_q (c : Cell γ r W β ζ a b o M) : wt ζ a b * |β b - β a| ≤ (1 + M) * err β ζ a b o := by
  have h0 := c.w0; have hM := c.M0
  have hq := abs_nonneg (β b - β a)
  have h3 : wt ζ a b * |β b - β a| ≤ wt ζ a b * mm ζ a b o + M * |β b - β a| ^ 3 := by
    rcases le_total (|β b - β a|) 1 with h | h
    · have : |β b - β a| ≤ mm ζ a b o := le_min h (by linarith [c.q_le])
      have := mul_le_mul_of_nonneg_left this h0
      have : 0 ≤ M * |β b - β a| ^ 3 := by positivity
      linarith
    · have h1 : |β b - β a| ≤ |β b - β a| ^ 3 := by nlinarith [mul_nonneg hq hq]
      have := mul_le_mul c.mass h1 hq hM
      linarith [c.wm0]
  have := c.wm_le; have := c.q3_le; have := c.err0
  nlinarith

/-- The absolutely continuous part of the step. -/
def ee (γ : ℝ) (W β : ℝ → ℝ) (δ a s : ℝ) (z : ℂ) : ℂ :=
  fl W δ s z - fl W δ a z + ((γ * (β s - β a) : ℝ) : ℂ)

theorem invc (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (z : ℂ) : Continuous fun x => (fl W δ x z)⁻¹ :=
  (fl_cont_time c.contW hδ z).inv₀ fun s => fl_ne c.contW hδ s z

theorem ee_eq (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (z : ℂ) {s : ℝ} (hs : s ∈ Icc a b) :
    ee γ W β δ a s z = ((r * ∫ x in a..s, ζ x : ℝ) : ℂ) - ∫ x in a..s, 2 * (fl W δ x z)⁻¹ := by
  rw [ee, fl_sub c.contW hδ z c.a0 (c.a0.trans hs.1), c.drive s hs]
  push_cast; ring

theorem ints (c : Cell γ r W β ζ a b o M) {s : ℝ} (hs : s ∈ Icc a b) : IntervalIntegrable ζ volume a s :=
  c.int.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le c.ab]; exact Icc_subset_Icc_right hs.2)

theorem abs_int_le (c : Cell γ r W β ζ a b o M) {s : ℝ} (hs : s ∈ Icc a b) :
    |∫ x in a..s, ζ x| ≤ ∫ x in a..b, |ζ x| := by
  refine (intervalIntegral.abs_integral_le_integral_abs hs.1).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Eventually.of_forall fun _ => abs_nonneg _) c.int.abs

theorem ee_le (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (z : ℂ) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖ee γ W β δ a s z‖ ≤ (2 * δ⁻¹ + |r|) * wt ζ a b := by
  rw [c.ee_eq hδ z hs]
  have h1 : ‖((r * ∫ x in a..s, ζ x : ℝ) : ℂ)‖ ≤ |r| * ∫ x in a..b, |ζ x| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (c.abs_int_le hs) (abs_nonneg _)
  have h2 : ‖∫ x in a..s, 2 * (fl W δ x z)⁻¹‖ ≤ (2 * δ⁻¹) * |s - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => by
      rw [norm_mul, Complex.norm_two]
      exact mul_le_mul_of_nonneg_left (fl_inv c.contW hδ x z) zero_le_two
  have h3 : |s - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.2 hs.1)]; linarith [hs.2]
  have hκ : 0 < δ⁻¹ := inv_pos.2 hδ
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * δ⁻¹)
  have h5 : 0 ≤ |r| * (b - a) := mul_nonneg (abs_nonneg _) (sub_nonneg.2 c.ab)
  have h6 : 0 ≤ 2 * δ⁻¹ * ∫ x in a..b, |ζ x| := mul_nonneg (by positivity) c.absint
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ |r| * (∫ x in a..b, |ζ x|) + 2 * δ⁻¹ * (b - a) := add_le_add h1 (h2.trans h4)
    _ ≤ _ := by rw [wt]; nlinarith

/-- The Lipschitz constant of `fl⁻¹` in terms of the small factor. -/
def LL (γ r δ : ℝ) : ℝ := (δ⁻¹) ^ 2 * (2 * δ⁻¹ + |r| + |γ|) + 2 * δ⁻¹

theorem LL0 (hδ : 0 < δ) : 0 ≤ LL γ r δ := by rw [LL]; positivity

theorem inv_sub_le (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (z : ℂ) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖(fl W δ s z)⁻¹ - (fl W δ a z)⁻¹‖ ≤ LL γ r δ * mm ζ a b o := by
  have hκ : 0 < δ⁻¹ := inv_pos.2 hδ
  have hi := fl_inv c.contW hδ s z
  have hi' := fl_inv c.contW hδ a z
  have h1 : ‖(fl W δ s z)⁻¹ - (fl W δ a z)⁻¹‖ ≤ 2 * δ⁻¹ := (norm_sub_le _ _).trans (by linarith)
  have hd : ‖fl W δ s z - fl W δ a z‖ ≤ (2 * δ⁻¹ + |r| + |γ|) * (wt ζ a b + o) := by
    have e : fl W δ s z - fl W δ a z = ee γ W β δ a s z - ((γ * (β s - β a) : ℝ) : ℂ) := by
      rw [ee]; ring
    rw [e]
    have h3 : ‖((γ * (β s - β a) : ℝ) : ℂ)‖ ≤ |γ| * o := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (c.osc s hs) (abs_nonneg _)
    have h4 := c.ee_le hδ z hs
    have h5 := mul_nonneg (by positivity : 0 ≤ 2 * δ⁻¹ + |r|) c.o0
    have h6 := mul_nonneg (abs_nonneg γ) c.w0
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add h4 h3
      _ ≤ _ := by nlinarith
  have h2 : ‖(fl W δ s z)⁻¹ - (fl W δ a z)⁻¹‖ ≤ (δ⁻¹) ^ 2 * ((2 * δ⁻¹ + |r| + |γ|) * (wt ζ a b + o)) := by
    rw [inv_sub_inv (fl_ne c.contW hδ s z) (fl_ne c.contW hδ a z), div_eq_mul_inv, norm_mul, mul_inv,
      norm_mul, norm_sub_rev]
    calc _ ≤ ((2 * δ⁻¹ + |r| + |γ|) * (wt ζ a b + o)) * (δ⁻¹ * δ⁻¹) :=
          mul_le_mul hd (mul_le_mul hi hi' (norm_nonneg _) hκ.le) (by positivity)
            (mul_nonneg (by positivity) (add_nonneg c.w0 c.o0))
      _ = _ := by ring
  rw [mm, LL]
  have hK : 0 ≤ (δ⁻¹) ^ 2 * (2 * δ⁻¹ + |r| + |γ|) := by positivity
  have hwo := add_nonneg c.w0 c.o0
  rcases min_cases (1 : ℝ) (wt ζ a b + o) with h | h
  · rw [h.1]; linarith
  · rw [h.1]; nlinarith [mul_nonneg hκ.le hwo]

theorem ee_end (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (z : ℂ) :
    ‖ee γ W β δ a b z - ((r * ∫ x in a..b, ζ x : ℝ) : ℂ) + ((2 * (b - a) : ℝ) : ℂ) * (fl W δ a z)⁻¹‖ ≤
      2 * LL γ r δ * (wt ζ a b * mm ζ a b o) := by
  have hb : b ∈ Icc a b := ⟨c.ab, le_rfl⟩
  have hc := c.invc hδ z
  have e : ee γ W β δ a b z - ((r * ∫ x in a..b, ζ x : ℝ) : ℂ) + ((2 * (b - a) : ℝ) : ℂ) * (fl W δ a z)⁻¹ =
      -∫ x in a..b, 2 * ((fl W δ x z)⁻¹ - (fl W δ a z)⁻¹) := by
    have h2 : ∫ x in a..b, 2 * ((fl W δ x z)⁻¹ - (fl W δ a z)⁻¹) =
        (∫ x in a..b, 2 * (fl W δ x z)⁻¹) - ∫ x in a..b, 2 * (fl W δ a z)⁻¹ := by
      have hc2 : Continuous fun x => 2 * (fl W δ x z)⁻¹ := continuous_const.mul hc
      rw [← intervalIntegral.integral_sub (hc2.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
      simp only [mul_sub]
    rw [c.ee_eq hδ z hb, h2, intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  rw [e, norm_neg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => 2 * ((fl W δ x z)⁻¹ - (fl W δ a z)⁻¹)) (C := 2 * (LL γ r δ * mm ζ a b o)) fun x hx => by
      rw [uIoc_of_le c.ab] at hx
      rw [norm_mul, Complex.norm_two]
      exact mul_le_mul_of_nonneg_left (c.inv_sub_le hδ z (Ioc_subset_Icc_self hx)) zero_le_two
  rw [abs_of_nonneg (sub_nonneg.2 c.ab)] at h
  have h1 := mul_le_mul_of_nonneg_left c.len_le (mul_nonneg zero_le_two (mul_nonneg (LL0 (γ := γ) (r := r) hδ) c.m0))
  refine h.trans (h1.trans (le_of_eq ?_)); ring

/-- The constant of the step. -/
def CZ (γ r δ M : ℝ) : ℝ :=
  (δ⁻¹) ^ 3 * (4 * (|γ| ^ 3 + (2 * δ⁻¹ + |r|) ^ 3 * (M * (1 + M)))) + 2 * LL γ r δ * δ⁻¹ +
    (δ⁻¹) ^ 2 * ((2 * δ⁻¹ + |r|) ^ 2 * (1 + M) + 2 * |γ| * (2 * δ⁻¹ + |r|) * (1 + M))

theorem d_eq {z : ℂ} : fl W δ b z - fl W δ a z = ee γ W β δ a b z - ((γ * (β b - β a) : ℝ) : ℂ) := by
  rw [ee]; ring

theorem d_le (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (z : ℂ) :
    ‖fl W δ b z - fl W δ a z‖ ≤ |γ| * |β b - β a| + (2 * δ⁻¹ + |r|) * wt ζ a b := by
  rw [d_eq (γ := γ) (β := β)]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, add_comm]
  exact add_le_add le_rfl (c.ee_le hδ z ⟨c.ab, le_rfl⟩)

theorem re_mul_le (u v : ℂ) {A B : ℝ} (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ B) (hA : 0 ≤ A) : |(u * v).re| ≤ A * B :=
  (Complex.abs_re_le_norm _).trans ((norm_mul u v).trans_le (mul_le_mul hu hv (norm_nonneg _) hA))

end Cell

end MoT.S07C
