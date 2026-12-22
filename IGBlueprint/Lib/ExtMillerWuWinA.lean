import IGBlueprint.Lib.ExtMillerWuSum
import IGBlueprint.Lib.ExtMillerWuOneC
import IGBlueprint.Lib.ExtMillerWuUp

/-!
# Miller–Wu, intersection dimension: moments of the weights of the good points
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open QuantumZipper QuantumZipper.RS InteractingSLE
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The grid point over `x` at height `y`. -/
def zp (x y : ℝ) : ℂ := ⟨x, y⟩

/-- The kernel of the energy. -/
def ek (a : ℝ) (u v : ℂ) : ℝ := max 1 (‖u - v‖ ^ (-a))

theorem one_le_ek (a : ℝ) (u v : ℂ) : 1 ≤ ek a u v := le_max_left _ _
theorem ek_comm (a : ℝ) (u v : ℂ) : ek a u v = ek a v u := by rw [ek, ek, norm_sub_rev]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {κ r η d : ℝ} {m : Prm}

/-- The weight of a grid point: the power of the derivative on the good event. -/
def wI (m : Prm) (κ r : ℝ) (B : ℝ≥0 → Ω → ℝ) (y x : ℝ) (ω : Ω) : ℝ :=
  y ^ (1 + gg κ r) * (m.ev κ B (zp x y)).indicator
    (fun ω => Real.exp (rsLam κ r * ld (drive κ B ω) (zp x y) m.T₂)) ω

omit mΩ in
theorem wI_nonneg {y : ℝ} (hy : 0 < y) (x : ℝ) (ω : Ω) : 0 ≤ wI m κ r B y x ω :=
  mul_nonneg (Real.rpow_nonneg hy.le _) (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)

theorem Gb.meas_rev (h : Gb P B) {z : ℂ} (hz : 0 < z.im) (T : ℝ≥0) :
    Measurable fun ω => rsProc κ B z T ω := ((h.dyn_one κ hz).meas T).mono (h.fl.le T) le_rfl

theorem wI_meas (hm : m.Ok κ r η d 6) (h : Gb P B) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Measurable (wI m κ r B y x) := by
  have hz : 0 < (zp x y).im := hy
  refine Measurable.const_mul (Measurable.indicator ?_ (Prm.ev_meas hm h hz)) _
  exact Real.measurable_exp.comp ((measurable_snd.comp (h.meas_rev hz m.T₂)).const_mul _)

theorem ek_meas (h : Gb P B) {y : ℝ} (hy : 0 < y) (a x x' : ℝ) :
    Measurable fun ω => ek a (revMap (drive κ B ω) m.T₂ (zp x y)) (revMap (drive κ B ω) m.T₂ (zp x' y)) := by
  have h1 := measurable_fst.comp (h.meas_rev (κ := κ) (show 0 < (zp x y).im from hy) m.T₂)
  have h2 := measurable_fst.comp (h.meas_rev (κ := κ) (show 0 < (zp x' y).im from hy) m.T₂)
  exact measurable_const.max (((h1.sub h2).norm).pow_const _)

theorem wI_le (h : Gb P B) (ha : 0 ≤ rsLam κ r) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (x : ℝ) (ω : Ω) :
    wI m κ r B y x ω ≤ yU m.T₂ ^ rsLam κ r * y ^ (1 - (rsLam κ r - gg κ r)) := by
  have hz : zp x y ∈ H := hy
  have hU : 1 ≤ yU m.T₂ := one_le_yU m.T₂.coe_nonneg
  have h1 : Real.exp (ld (drive κ B ω) (zp x y) m.T₂) ≤ yU m.T₂ / y := by
    rw [le_div_iff₀ hy, mul_comm]
    exact (im_ge_exp_ld (h.dc κ ω) (h.d0 κ ω) hz m.T₂.coe_nonneg).trans
      (h.im_le_yU (κ := κ) (show 0 < (zp x y).im from hy) hy1 ω le_rfl)
  have h2 : Real.exp (rsLam κ r * ld (drive κ B ω) (zp x y) m.T₂) ≤ (yU m.T₂ / y) ^ rsLam κ r := by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le h1 ha
  have h3 : (m.ev κ B (zp x y)).indicator (fun ω => Real.exp (rsLam κ r *
      ld (drive κ B ω) (zp x y) m.T₂)) ω ≤ (yU m.T₂ / y) ^ rsLam κ r := by
    by_cases hω : ω ∈ m.ev κ B (zp x y)
    · rw [indicator_of_mem hω]; exact h2
    · rw [indicator_of_notMem hω]; positivity
  refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hy.le _)).trans (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) hy.le, mul_div_assoc', mul_comm, mul_div_assoc, ← Real.rpow_sub hy]
  congr 2; ring

omit mΩ in
theorem ofReal_wI {y : ℝ} (hy : 0 < y) (x : ℝ) (ω : Ω) : ENNReal.ofReal (wI m κ r B y x ω) =
    ENNReal.ofReal (y ^ (1 + gg κ r)) * (m.ev κ B (zp x y)).indicator (fun ω => ENNReal.ofReal
      (Real.exp (rsLam κ r * ld (drive κ B ω) (zp x y) m.T₂))) ω := by
  rw [wI, ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)]
  congr 1
  by_cases hω : ω ∈ m.ev κ B (zp x y)
  · rw [indicator_of_mem hω, indicator_of_mem hω]
  · rw [indicator_of_notMem hω, indicator_of_notMem hω, ENNReal.ofReal_zero]

theorem norm_zp {x y : ℝ} (hx : 1 ≤ x) (hx5 : x ≤ 5) (hy : 0 < y) (hy1 : y ≤ 1) :
    1 ≤ ‖zp x y‖ ∧ ‖zp x y‖ ≤ 6 := by
  constructor
  · exact hx.trans ((le_abs_self x).trans (Complex.abs_re_le_norm (zp x y)))
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    show |x| + |y| ≤ 6
    rw [abs_of_pos (by linarith), abs_of_pos hy]; linarith

theorem wI_lower (hm : m.Ok κ r η d 6) (h : Gb P B) (hκ : 0 < κ) (hr : 0 ≤ r) (ha : 0 ≤ rsLam κ r)
    {x y : ℝ} (hx : 1 ≤ x) (hx5 : x ≤ 5) (hy : 0 < y) (hy1 : y ≤ 1) (hK : m.K * y ≤ 1) :
    ENNReal.ofReal (m.cLow κ r * y) ≤ ∫⁻ ω, ENNReal.ofReal (wI m κ r B y x ω) ∂P := by
  obtain ⟨n1, n2⟩ := norm_zp hx hx5 hy hy1
  have hz : 0 < (zp x y).im := hy
  simp_rw [ofReal_wI hy]
  have hme : Measurable fun ω => (m.ev κ B (zp x y)).indicator (fun ω => ENNReal.ofReal
      (Real.exp (rsLam κ r * ld (drive κ B ω) (zp x y) m.T₂))) ω :=
    Measurable.indicator (Real.measurable_exp.comp ((measurable_snd.comp
      (h.meas_rev hz m.T₂)).const_mul _)).ennreal_ofReal (Prm.ev_meas hm h hz)
  rw [lintegral_const_mul _ hme]
  refine le_trans ?_ (mul_le_mul' le_rfl (Prm.lower hm h hκ hr ha hz hy1 (hK.trans hx) n2))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcL : 0 ≤ m.cLow κ r := by
    have h1 := yL_pos (Λ := m.Λ) (δ := m.δ) (T₁ := m.T₁) (T := m.T₂) (by
      have := hm.B.hΛ1; have := hm.B.hK; have := hm.B.hV; nlinarith) hm.B.hδ1 (NNReal.coe_lt_coe.2 hm.hTT)
    have h2 : 0 ≤ m.Λ := by have := hm.B.hΛ1; have := hm.B.hK; have := hm.B.hV; nlinarith
    have h3 := one_le_yU m.T₂.coe_nonneg
    unfold Prm.cLow; positivity
  have e : y ^ (1 + gg κ r) * (m.cLow κ r * (y ^ (-gg κ r) * ‖zp x y‖ ^ (2 * r))) =
      m.cLow κ r * y * ‖zp x y‖ ^ (2 * r) := by
    have : y ^ (1 + gg κ r) * y ^ (-gg κ r) = y := by
      rw [← Real.rpow_add hy]; simp
    linear_combination (m.cLow κ r * ‖zp x y‖ ^ (2 * r)) * this
  show _ ≤ y ^ (1 + gg κ r) * (m.cLow κ r * (y ^ (-gg κ r) * ‖zp x y‖ ^ (2 * r)))
  rw [e]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow n1 (by positivity))

theorem lam_pos (hm : m.Ok κ r η d 6) : 0 < m.Λ := by
  have := hm.B.hΛ1; have := hm.B.hK; have := hm.B.hV; nlinarith

theorem wI_upper (hm : m.Ok κ r η d 6) (h : Gb P B) (hκ : 0 < κ) (hr : 0 ≤ r)
    {x y : ℝ} (hx : 1 ≤ x) (hx5 : x ≤ 5) (hy : 0 < y) (hy1 : y ≤ 1) (hK : m.K * y ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (wI m κ r B y x ω) ∂P ≤ ENNReal.ofReal
      (yL m.Λ m.δ m.T₁ m.T₂ ^ (-(2 * r)) * yU m.T₂ ^ gg κ r * 6 ^ (2 * r) * y) := by
  obtain ⟨n1, n2⟩ := norm_zp hx hx5 hy hy1
  have hz : 0 < (zp x y).im := hy
  have hPp : IsProbabilityMeasure P := h.bm.isGaussianProcess.isProbabilityMeasure
  have hT : (m.T₁ : ℝ) < m.T₂ := NNReal.coe_lt_coe.2 hm.hTT
  have hL := yL_pos (T₁ := m.T₁) (T := m.T₂) (lam_pos hm) hm.B.hδ1 hT
  have hU := one_le_yU m.T₂.coe_nonneg
  set C := yL m.Λ m.δ m.T₁ m.T₂ ^ (-(2 * r)) * yU m.T₂ ^ gg κ r with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ ω, ENNReal.ofReal (wI m κ r B y x ω) ≤
      ENNReal.ofReal (y ^ (1 + gg κ r) * C) * ENNReal.ofReal (rsTest κ r (rsProc κ B (zp x y) m.T₂ ω)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hT0 : 0 ≤ rsTest κ r (rsProc κ B (zp x y) m.T₂ ω) :=
      rsTest_nonneg' (im_pos' (h.dc κ ω) (show zp x y ∈ H from hz) m.T₂.coe_nonneg).le
    rw [wI, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy.le _)
    by_cases hω : ω ∈ m.ev κ B (zp x y)
    · rw [indicator_of_mem hω]
      have h1 := (Prm.ev_sub hm h hz hy1 (hK.trans hx) n2 hω).mass (a := rsLam κ r) hy1 hT
        (gg_nonneg hκ.le r) (show 0 ≤ 2 * r by positivity)
      rw [rsTest_MX]
      exact h1
    · rw [indicator_of_notMem hω]; positivity
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ (show Measurable fun ω => ENNReal.ofReal
    (rsTest κ r (rsProc κ B (zp x y) m.T₂ ω)) from
      ((measurable_rsTest κ r).comp (h.meas_rev hz m.T₂)).ennreal_ofReal)]
  have h1 := h.sample_one hκ.le r hz (N := m.T₂) (σ := fun _ => 0) (τ := fun _ => m.T₂)
    (isStoppingTime_const _ _) (isStoppingTime_const _ _) (fun _ => zero_le) (fun _ => le_rfl)
    (ζ := fun _ => 1) measurable_const
  simp only [one_mul] at h1
  have e0 : ∀ ω, rsTest κ r (rsProc κ B (zp x y) 0 ω) = y ^ (-gg κ r) * ‖zp x y‖ ^ (2 * r) := fun ω => by
    rw [h.one_zero κ (show zp x y ∈ H from hz), rsTest_val, mul_zero, Real.exp_zero, one_mul]; rfl
  simp only [e0, lintegral_const, measure_univ, mul_one] at h1
  refine (mul_le_mul' le_rfl h1).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : y ^ (1 + gg κ r) * C * (y ^ (-gg κ r) * ‖zp x y‖ ^ (2 * r)) = C * ‖zp x y‖ ^ (2 * r) * y := by
    have : y ^ (1 + gg κ r) * y ^ (-gg κ r) = y := by rw [← Real.rpow_add hy]; simp
    linear_combination (C * ‖zp x y‖ ^ (2 * r)) * this
  rw [e]
  gcongr

end IGBlueprint.Lib.ExtMillerWu
