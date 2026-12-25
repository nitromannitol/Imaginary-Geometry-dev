import MoT.S07CC

/-!
# 7.3, part D: one time step of the tested mean and of the tested variance

For a continuous `φ` of compact support: `h_s = ∫ φ Re(1/fl_s)`, `k_s = ∫ φ Re(1/fl_s²)`, `l_s = ∫ φ log|fl_s|`,
`N_t = (2/γ) l_t + ∫₀ᵗ ((4/γ + γ) k - (2r/γ) ζ h)`, `A_t = ∫₀ᵗ 4 h²`. Then `dN = -2 h dβ`, `dA = d⟨N⟩`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace MoT.S07C

def h1 (W : ℝ → ℝ) (δ : ℝ) (φ : ℂ → ℝ) (s : ℝ) : ℝ := ∫ z, φ z * ((fl W δ s z)⁻¹).re
def h2 (W : ℝ → ℝ) (δ : ℝ) (φ : ℂ → ℝ) (s : ℝ) : ℝ := ∫ z, φ z * (((fl W δ s z)⁻¹) ^ 2).re
def h0 (W : ℝ → ℝ) (δ : ℝ) (φ : ℂ → ℝ) (s : ℝ) : ℝ := ∫ z, φ z * Real.log ‖fl W δ s z‖

/-- The density of the drift part of the mean. -/
def dens (γ r : ℝ) (W ζ : ℝ → ℝ) (δ : ℝ) (φ : ℂ → ℝ) (s : ℝ) : ℝ :=
  (4 / γ + γ) * h2 W δ φ s - 2 * r / γ * (ζ s * h1 W δ φ s)

/-- The tested mean, without the constant `(r/γ) ∫ φ log|z - Z₀|`. -/
def NN (γ r : ℝ) (W ζ : ℝ → ℝ) (δ : ℝ) (φ : ℂ → ℝ) (t : ℝ) : ℝ :=
  2 / γ * h0 W δ φ t + ∫ s in (0 : ℝ)..t, dens γ r W ζ δ φ s

/-- The lost variance. -/
def AA (W : ℝ → ℝ) (δ : ℝ) (φ : ℂ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, 4 * h1 W δ φ s ^ 2

variable {γ r : ℝ} {W β ζ : ℝ → ℝ} {a b o M δ : ℝ} {φ : ℂ → ℝ}

theorem c1 (hW : Continuous W) (hδ : 0 < δ) : Continuous fun p : ℝ × ℂ => ((fl W δ p.1 p.2)⁻¹).re :=
  Complex.continuous_re.comp ((fl_cont hW hδ).inv₀ fun p => fl_ne hW hδ _ _)

theorem c2 (hW : Continuous W) (hδ : 0 < δ) : Continuous fun p : ℝ × ℂ => (((fl W δ p.1 p.2)⁻¹) ^ 2).re :=
  Complex.continuous_re.comp (((fl_cont hW hδ).inv₀ fun p => fl_ne hW hδ _ _).pow 2)

theorem c0 (hW : Continuous W) (hδ : 0 < δ) : Continuous fun p : ℝ × ℂ => Real.log ‖fl W δ p.1 p.2‖ :=
  (fl_cont hW hδ).norm.log fun p => norm_ne_zero_iff.2 (fl_ne hW hδ _ _)

theorem avg_cont (hφ : Continuous φ) (hc : HasCompactSupport φ) {G : ℝ × ℂ → ℝ} (hG : Continuous G) :
    Continuous fun s => ∫ z, φ z * G (s, z) := by
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℂ))
    (f := fun s z => φ z * G (s, z)) ((hφ.comp continuous_snd).mul hG) hc
  refine h.congr fun s => setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem avg_int (hφ : Continuous φ) (hc : HasCompactSupport φ) {G : ℝ × ℂ → ℝ} (hG : Continuous G) (s : ℝ) :
    Integrable fun z => φ z * G (s, z) :=
  (hφ.mul (hG.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport hc.mul_right

/-- `∫ |φ|`. -/
def tot (φ : ℂ → ℝ) : ℝ := ∫ z, |φ z|

theorem tot0 (φ : ℂ → ℝ) : 0 ≤ tot φ := integral_nonneg fun _ => abs_nonneg _

theorem test_le (hφ : Continuous φ) (hc : HasCompactSupport φ) {e : ℂ → ℝ} {K : ℝ} (he : ∀ z, |e z| ≤ K) :
    |∫ z, φ z * e z| ≤ tot φ * K := by
  rw [tot, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (f := fun z => φ z * e z)
    (((hφ.integrable_of_hasCompactSupport hc).abs).mul_const K) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (he z) (abs_nonneg _)

theorem h1_cont (hW : Continuous W) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Continuous (h1 W δ φ) := avg_cont hφ hc (c1 hW hδ)

theorem h2_cont (hW : Continuous W) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Continuous (h2 W δ φ) := avg_cont hφ hc (c2 hW hδ)

theorem h0_cont (hW : Continuous W) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Continuous (h0 W δ φ) := avg_cont hφ hc (c0 hW hδ)

theorem h1_le (hW : Continuous W) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) (s : ℝ) :
    |h1 W δ φ s| ≤ tot φ * δ⁻¹ :=
  test_le hφ hc fun z => (Complex.abs_re_le_norm _).trans (fl_inv hW hδ s z)

theorem h2_le (hW : Continuous W) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) (s : ℝ) :
    |h2 W δ φ s| ≤ tot φ * (δ⁻¹) ^ 2 :=
  test_le hφ hc fun z => (Complex.abs_re_le_norm _).trans (by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (fl_inv hW hδ s z) 2)

theorem lin4 {fb fa f1 f2 : ℂ → ℝ} (ib : Integrable fb) (ia : Integrable fa) (i1 : Integrable f1)
    (i2 : Integrable f2) (A B D : ℝ) :
    (∫ z, fb z) - (∫ z, fa z) + A * (∫ z, f1 z) + B * (∫ z, f2 z) - D * (∫ z, f1 z) =
      ∫ z, (fb z - fa z + A * f1 z + B * f2 z - D * f1 z) := by
  have e1 : Integrable fun z => fb z - fa z := ib.sub ia
  have e2 : Integrable fun z => fb z - fa z + A * f1 z := e1.add (i1.const_mul A)
  have e3 : Integrable fun z => fb z - fa z + A * f1 z + B * f2 z := e2.add (i2.const_mul B)
  rw [integral_sub e3 (i1.const_mul D), integral_add e2 (i2.const_mul B), integral_add e1 (i1.const_mul A),
    integral_sub ib ia, integral_const_mul, integral_const_mul, integral_const_mul]

namespace Cell

theorem h1_sub (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {s : ℝ} (hs : s ∈ Icc a b) :
    |h1 W δ φ s - h1 W δ φ a| ≤ tot φ * (LL γ r δ * mm ζ a b o) := by
  have e : h1 W δ φ s - h1 W δ φ a =
      ∫ z, φ z * (((fl W δ s z)⁻¹).re - ((fl W δ a z)⁻¹).re) := by
    rw [h1, h1, ← integral_sub (avg_int hφ hc (c1 c.contW hδ) s) (avg_int hφ hc (c1 c.contW hδ) a)]
    simp only [mul_sub]
  rw [e]
  refine test_le hφ hc fun z => ?_
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (c.inv_sub_le hδ z hs)

theorem h2_sub (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {s : ℝ} (hs : s ∈ Icc a b) :
    |h2 W δ φ s - h2 W δ φ a| ≤ tot φ * (2 * δ⁻¹ * (LL γ r δ * mm ζ a b o)) := by
  have e : h2 W δ φ s - h2 W δ φ a =
      ∫ z, φ z * ((((fl W δ s z)⁻¹) ^ 2).re - (((fl W δ a z)⁻¹) ^ 2).re) := by
    rw [h2, h2, ← integral_sub (avg_int hφ hc (c2 c.contW hδ) s) (avg_int hφ hc (c2 c.contW hδ) a)]
    simp only [mul_sub]
  rw [e]
  refine test_le hφ hc fun z => ?_
  rw [← Complex.sub_re, sq_sub_sq]
  refine re_mul_le _ _ ((norm_add_le _ _).trans ?_) (c.inv_sub_le hδ z hs) (by positivity)
  linarith [fl_inv c.contW hδ s z, fl_inv c.contW hδ a z]

/-- The step of `l`. -/
theorem h0_step (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    |h0 W δ φ b - h0 W δ φ a + γ * (β b - β a) * h1 W δ φ a +
        (γ ^ 2 * (β b - β a) ^ 2 / 2 + 2 * (b - a)) * h2 W δ φ a - r * (∫ x in a..b, ζ x) * h1 W δ φ a| ≤
      tot φ * (CZ γ r δ M * err β ζ a b o) := by
  have i0 := avg_int hφ hc (c0 c.contW hδ)
  have i1 := avg_int hφ hc (c1 c.contW hδ) a
  have i2 := avg_int hφ hc (c2 c.contW hδ) a
  refine le_of_eq_of_le (congrArg _ ?_) (test_le hφ hc (c.step hδ))
  rw [h0, h0, h1, h2, lin4 (i0 b) (i0 a) i1 i2]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)

theorem h0_lip (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    |h0 W δ φ b - h0 W δ φ a| ≤
      tot φ * (δ⁻¹ * (|γ| + 2 * δ⁻¹ + |r|) * (|β b - β a| + wt ζ a b)) := by
  have i0 := avg_int hφ hc (c0 c.contW hδ)
  refine le_of_eq_of_le (congrArg _ ?_) (test_le hφ hc (c.step_lip hδ))
  rw [h0, h0, ← integral_sub (i0 b) (i0 a)]
  simp only [mul_sub]

theorem dens_int (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    IntervalIntegrable (dens γ r W ζ δ φ) volume a b :=
  (((h2_cont c.contW hδ hφ hc).const_mul _).intervalIntegrable _ _).sub
    ((c.int.mul_continuousOn (h1_cont c.contW hδ hφ hc).continuousOn).const_mul _)

/-- The step of the drift part. -/
theorem dens_step (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    |(∫ s in a..b, dens γ r W ζ δ φ s) - ((4 / γ + γ) * (b - a) * h2 W δ φ a -
        2 * r / γ * (∫ x in a..b, ζ x) * h1 W δ φ a)| ≤
      tot φ * ((|4 / γ + γ| * (2 * δ⁻¹) + |2 * r / γ|) * LL γ r δ) * (wt ζ a b * mm ζ a b o) := by
  have hκ : 0 < δ⁻¹ := inv_pos.2 hδ
  have hL := LL0 (γ := γ) (r := r) hδ
  have i1 : IntervalIntegrable (fun _ : ℝ => (4 / γ + γ) * h2 W δ φ a) volume a b :=
    continuous_const.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => 2 * r / γ * (ζ s * h1 W δ φ a)) volume a b :=
    (c.int.mul_const _).const_mul _
  have e : (∫ s in a..b, dens γ r W ζ δ φ s) - ((4 / γ + γ) * (b - a) * h2 W δ φ a -
        2 * r / γ * (∫ x in a..b, ζ x) * h1 W δ φ a) =
      ∫ s in a..b, ((4 / γ + γ) * (h2 W δ φ s - h2 W δ φ a) -
        2 * r / γ * (ζ s * (h1 W δ φ s - h1 W δ φ a))) := by
    have e1 : ∫ s in a..b, ((4 / γ + γ) * h2 W δ φ a - 2 * r / γ * (ζ s * h1 W δ φ a)) =
        (4 / γ + γ) * (b - a) * h2 W δ φ a - 2 * r / γ * (∫ x in a..b, ζ x) * h1 W δ φ a := by
      rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, smul_eq_mul]
      ring
    rw [← e1, ← intervalIntegral.integral_sub (c.dens_int hδ hφ hc) (i1.sub i2)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [dens]; ring
  have hm := c.m0
  have hB : ∀ s ∈ Ioc a b, ‖(4 / γ + γ) * (h2 W δ φ s - h2 W δ φ a) -
        2 * r / γ * (ζ s * (h1 W δ φ s - h1 W δ φ a))‖ ≤
      tot φ * ((|4 / γ + γ| * (2 * δ⁻¹)) * LL γ r δ) * mm ζ a b o +
        tot φ * (|2 * r / γ| * LL γ r δ) * mm ζ a b o * |ζ s| := by
    intro s hs
    have hs' := Ioc_subset_Icc_self hs
    have b1 := mul_le_mul_of_nonneg_left (c.h2_sub hδ hφ hc hs') (abs_nonneg (4 / γ + γ))
    have b2 := mul_le_mul_of_nonneg_left (c.h1_sub hδ hφ hc hs')
      (mul_nonneg (abs_nonneg (2 * r / γ)) (abs_nonneg (ζ s)))
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le c.ab (Eventually.of_forall hB)
    ((continuous_const.intervalIntegrable _ _).add (c.int.abs.const_mul _))
  rw [e]
  refine h.trans ?_
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (c.int.abs.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, wt]
  have p1 : 0 ≤ tot φ * ((|4 / γ + γ| * (2 * δ⁻¹)) * LL γ r δ) * mm ζ a b o := by
    have := tot0 φ; positivity
  have p2 : 0 ≤ tot φ * (|2 * r / γ| * LL γ r δ) * mm ζ a b o := by
    have := tot0 φ; positivity
  have q1 := mul_nonneg p1 c.absint
  have q2 := mul_nonneg p2 (sub_nonneg.2 c.ab)
  linarith

end Cell

end MoT.S07C
