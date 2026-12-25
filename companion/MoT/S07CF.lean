import MoT.S07CD
import MoT.S07CE

/-!
# 7.3, part F: the step of the exponential `exp(i N + A/2)` on a cell
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace MoT.S07C

variable {γ r : ℝ} {W β ζ : ℝ → ℝ} {a b o M δ : ℝ} {φ : ℂ → ℝ}

/-- The exponential `exp(i N + A/2)`. -/
def EE (γ r : ℝ) (W ζ : ℝ → ℝ) (δ : ℝ) (φ : ℂ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * NN γ r W ζ δ φ t + AA W δ φ t / 2)

theorem dens_ii (hW : Continuous W) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hζ : Integrable ζ) (x y : ℝ) : IntervalIntegrable (dens γ r W ζ δ φ) volume x y :=
  (((h2_cont hW hδ hφ hc).const_mul _).intervalIntegrable _ _).sub
    ((hζ.intervalIntegrable.mul_continuousOn (h1_cont hW hδ hφ hc).continuousOn).const_mul _)

theorem h1sq_cont (hW : Continuous W) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Continuous fun s => 4 * h1 W δ φ s ^ 2 := ((h1_cont hW hδ hφ hc).pow 2).const_mul 4

theorem NN_sub (hW : Continuous W) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hζ : Integrable ζ) (x y : ℝ) : NN γ r W ζ δ φ y - NN γ r W ζ δ φ x =
      2 / γ * (h0 W δ φ y - h0 W δ φ x) + ∫ s in x..y, dens γ r W ζ δ φ s := by
  rw [NN, NN, ← intervalIntegral.integral_interval_sub_left (dens_ii hW hδ hφ hc hζ 0 y) (dens_ii hW hδ hφ hc hζ 0 x)]
  ring

theorem AA_sub (hW : Continuous W) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) (x y : ℝ) :
    AA W δ φ y - AA W δ φ x = ∫ s in x..y, 4 * h1 W δ φ s ^ 2 :=
  intervalIntegral.integral_interval_sub_left ((h1sq_cont hW hδ hφ hc).intervalIntegrable _ _)
    ((h1sq_cont hW hδ hφ hc).intervalIntegrable _ _)

namespace Cell

theorem num (c : Cell γ r W β ζ a b o M) : Num (β b - β a) (b - a) (wt ζ a b) M (err β ζ a b o) where
  Δ0 := sub_nonneg.2 c.ab
  Δw := c.len_le
  wM := c.mass
  R0 := c.err0
  Rle := add_le_add (mul_le_of_le_one_right c.w0 (min_le_left _ _)) le_rfl
  q3 := c.q3_le
  w2 := c.w_sq
  wq := c.w_q
  w3 := c.w_cu

theorem CZ0 (hδ : 0 < δ) (hM : 0 ≤ M) : 0 ≤ CZ γ r δ M := by
  have := LL0 (γ := γ) (r := r) hδ
  rw [CZ]; positivity

/-- `K1`: the constant of the second order expansion of `N`. -/
def K1 (γ r δ M : ℝ) (φ : ℂ → ℝ) : ℝ :=
  2 / γ * (tot φ * CZ γ r δ M) + tot φ * ((|4 / γ + γ| * (2 * δ⁻¹) + |2 * r / γ|) * LL γ r δ)

theorem N_step (hγ : 0 < γ) (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hζ : Integrable ζ) :
    |(NN γ r W ζ δ φ b - NN γ r W ζ δ φ a) - (-2 * h1 W δ φ a) * (β b - β a) -
      (-2 * γ * h2 W δ φ a) / 2 * ((β b - β a) ^ 2 - (b - a))| ≤ K1 γ r δ M φ * err β ζ a b o := by
  have s1 := mul_le_mul_of_nonneg_left (c.h0_step hδ hφ hc) (by positivity : 0 ≤ 2 / γ)
  have s2 := (c.dens_step hδ hφ hc).trans (mul_le_mul_of_nonneg_left c.wm_le (by
    have := LL0 (γ := γ) (r := r) hδ
    have := tot0 φ
    have : 0 < δ⁻¹ := inv_pos.2 hδ
    positivity))
  rw [← abs_of_pos (by positivity : 0 < 2 / γ), ← abs_mul, abs_of_pos (by positivity : 0 < 2 / γ)] at s1
  have e : (NN γ r W ζ δ φ b - NN γ r W ζ δ φ a) - (-2 * h1 W δ φ a) * (β b - β a) -
      (-2 * γ * h2 W δ φ a) / 2 * ((β b - β a) ^ 2 - (b - a)) =
      2 / γ * (h0 W δ φ b - h0 W δ φ a + γ * (β b - β a) * h1 W δ φ a +
        (γ ^ 2 * (β b - β a) ^ 2 / 2 + 2 * (b - a)) * h2 W δ φ a - r * (∫ x in a..b, ζ x) * h1 W δ φ a) +
      ((∫ s in a..b, dens γ r W ζ δ φ s) - ((4 / γ + γ) * (b - a) * h2 W δ φ a -
        2 * r / γ * (∫ x in a..b, ζ x) * h1 W δ φ a)) := by
    rw [NN_sub c.contW hδ hφ hc hζ]
    field_simp
    ring
  rw [e, K1]
  exact (abs_add_le _ _).trans ((add_le_add s1 s2).trans (le_of_eq (by ring)))

/-- `K3`: the Lipschitz constant of `N`. -/
def K3 (γ r δ : ℝ) (φ : ℂ → ℝ) : ℝ :=
  2 / γ * (tot φ * (δ⁻¹ * (|γ| + 2 * δ⁻¹ + |r|))) + (|4 / γ + γ| * (tot φ * (δ⁻¹) ^ 2) + |2 * r / γ| * (tot φ * δ⁻¹))

theorem N_lip (hγ : 0 < γ) (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hζ : Integrable ζ) :
    |NN γ r W ζ δ φ b - NN γ r W ζ δ φ a| ≤ K3 γ r δ φ * (|β b - β a| + wt ζ a b) := by
  have hκ : 0 < δ⁻¹ := inv_pos.2 hδ
  have hm := tot0 φ
  have hγ' : 0 < 2 / γ := by positivity
  have s1 := mul_le_mul_of_nonneg_left (c.h0_lip hδ hφ hc) hγ'.le
  have hB : ∀ s ∈ Ioc a b, ‖dens γ r W ζ δ φ s‖ ≤
      |4 / γ + γ| * (tot φ * (δ⁻¹) ^ 2) + |2 * r / γ| * (tot φ * δ⁻¹) * |ζ s| := fun s _ => by
    have b1 := mul_le_mul_of_nonneg_left (h2_le c.contW hδ hφ hc s) (abs_nonneg (4 / γ + γ))
    have b2 := mul_le_mul_of_nonneg_left (h1_le c.contW hδ hφ hc s)
      (mul_nonneg (abs_nonneg (2 * r / γ)) (abs_nonneg (ζ s)))
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le c.ab (Eventually.of_forall hB)
    ((continuous_const.intervalIntegrable _ _).add (c.int.abs.const_mul _))
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (c.int.abs.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, Real.norm_eq_abs] at h
  rw [NN_sub c.contW hδ hφ hc hζ, K3, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos hγ']; exact s1.trans (le_of_eq (by ring))
  · have p1 : 0 ≤ |4 / γ + γ| * (tot φ * (δ⁻¹) ^ 2) := by positivity
    have p2 : 0 ≤ |2 * r / γ| * (tot φ * δ⁻¹) := by positivity
    have q1 := mul_nonneg p1 c.absint
    have q2 := mul_nonneg p2 (sub_nonneg.2 c.ab)
    have q3 := mul_nonneg (add_nonneg p1 p2) (abs_nonneg (β b - β a))
    refine h.trans ?_
    rw [wt]
    linarith

theorem A_lip (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    |AA W δ φ b - AA W δ φ a| ≤ 4 * (tot φ * δ⁻¹) ^ 2 * wt ζ a b := by
  rw [AA_sub c.contW hδ hφ hc]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun s => 4 * h1 W δ φ s ^ 2) (C := 4 * (tot φ * δ⁻¹) ^ 2) fun s _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h1_le c.contW hδ hφ hc s) 2) (by norm_num)
  rw [abs_of_nonneg (sub_nonneg.2 c.ab)] at h
  exact h.trans (mul_le_mul_of_nonneg_left c.len_le (by positivity))

theorem A_step (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    |(AA W δ φ b - AA W δ φ a) - (-2 * h1 W δ φ a) ^ 2 * (b - a)| ≤
      8 * (tot φ * δ⁻¹) * (tot φ * LL γ r δ) * err β ζ a b o := by
  have hκ : 0 < δ⁻¹ := inv_pos.2 hδ
  have hm := tot0 φ
  have hL := LL0 (γ := γ) (r := r) hδ
  have hcont := h1sq_cont c.contW hδ hφ hc
  have e : (AA W δ φ b - AA W δ φ a) - (-2 * h1 W δ φ a) ^ 2 * (b - a) =
      ∫ s in a..b, (4 * h1 W δ φ s ^ 2 - 4 * h1 W δ φ a ^ 2) := by
    rw [AA_sub c.contW hδ hφ hc, intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun s => 4 * h1 W δ φ s ^ 2 - 4 * h1 W δ φ a ^ 2)
    (C := 8 * (tot φ * δ⁻¹) * (tot φ * (LL γ r δ * mm ζ a b o))) fun s hs => by
      rw [uIoc_of_le c.ab] at hs
      have b1 := c.h1_sub hδ hφ hc (Ioc_subset_Icc_self hs)
      have b2 : |h1 W δ φ s + h1 W δ φ a| ≤ 2 * (tot φ * δ⁻¹) := (abs_add_le _ _).trans
        (by linarith [h1_le c.contW hδ hφ hc s, h1_le c.contW hδ hφ hc a])
      have b3 := mul_le_mul b2 b1 (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, show 4 * h1 W δ φ s ^ 2 - 4 * h1 W δ φ a ^ 2 =
        4 * ((h1 W δ φ s + h1 W δ φ a) * (h1 W δ φ s - h1 W δ φ a)) by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
  rw [abs_of_nonneg (sub_nonneg.2 c.ab)] at h
  have hmm := c.m0
  have p := mul_le_mul_of_nonneg_left c.len_le (by positivity : 0 ≤ 8 * (tot φ * δ⁻¹) * (tot φ * (LL γ r δ * mm ζ a b o)))
  have p' := mul_le_mul_of_nonneg_left c.wm_le (by positivity : 0 ≤ 8 * (tot φ * δ⁻¹) * (tot φ * LL γ r δ))
  refine h.trans (p.trans (le_of_eq_of_le (by ring) p'))

end Cell

/-- **The step of the exponential on a cell**, with a constant which depends only on `γ, r, δ, φ, M`. -/
theorem EE_step (hγ : 0 < γ) (hδ : 0 < δ) (hM : 0 ≤ M) (hφ : Continuous φ) (hc : HasCompactSupport φ) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (W β ζ : ℝ → ℝ) (a b o : ℝ), Cell γ r W β ζ a b o M → Integrable ζ →
      ‖Complex.exp (Complex.I * ((NN γ r W ζ δ φ b - NN γ r W ζ δ φ a : ℝ) : ℂ) + ((AA W δ φ b - AA W δ φ a : ℝ) : ℂ) / 2) - 1 -
        (Complex.I * ((-2 * h1 W δ φ a : ℝ) : ℂ) * ((β b - β a : ℝ) : ℂ) +
          (Complex.I * ((-2 * γ * h2 W δ φ a : ℝ) : ℂ) - ((-2 * h1 W δ φ a : ℝ) : ℂ) ^ 2) / 2 *
            (((β b - β a : ℝ) : ℂ) ^ 2 - ((b - a : ℝ) : ℂ)))‖ ≤ C * err β ζ a b o := by
  have hκ : 0 < δ⁻¹ := inv_pos.2 hδ
  have hm := tot0 φ
  have hL := Cell.LL0 (γ := γ) (r := r) hδ
  have hZ := Cell.CZ0 (γ := γ) (r := r) hδ hM
  have k1 : 0 ≤ Cell.K1 γ r δ M φ := by rw [Cell.K1]; positivity
  have k3 : 0 ≤ Cell.K3 γ r δ φ := by rw [Cell.K3]; positivity
  set k2 := 8 * (tot φ * δ⁻¹) * (tot φ * Cell.LL γ r δ) with hk2
  set k4 := 4 * (tot φ * δ⁻¹) ^ 2 with hk4
  set k5 := 2 * (tot φ * δ⁻¹) with hk5
  set k6 := 2 * γ * (tot φ * (δ⁻¹) ^ 2) with hk6
  have p2 : 0 ≤ k2 := by positivity
  have p4 : 0 ≤ k4 := by positivity
  have p5 : 0 ≤ k5 := by positivity
  have p6 : 0 ≤ k6 := by positivity
  set C := Cell.K1 γ r δ M φ + k2 + Cell.K3 γ r δ φ + k4 + k5 + k6 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨CE C M, by rw [CE]; positivity, fun W β ζ a b o c hζ => ?_⟩
  refine exp_step c.num hC0 ?_ ?_ ?_ ?_ ?_ ?_
  · exact (c.N_step hγ hδ hφ hc hζ).trans (mul_le_mul_of_nonneg_right (by linarith) c.err0)
  · exact (c.A_step hδ hφ hc).trans (mul_le_mul_of_nonneg_right (by linarith) c.err0)
  · exact (c.N_lip hγ hδ hφ hc hζ).trans (mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg (abs_nonneg _) c.w0))
  · exact (c.A_lip hδ hφ hc).trans (mul_le_mul_of_nonneg_right (by linarith) c.w0)
  · rw [abs_mul, abs_neg, abs_two]
    linarith [h1_le c.contW hδ hφ hc a]
  · rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hγ]
    have := mul_le_mul_of_nonneg_left (h2_le c.contW hδ hφ hc a) (by positivity : 0 ≤ 2 * γ)
    linarith

end MoT.S07C
