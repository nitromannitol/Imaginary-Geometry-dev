import MoT.S04L1C

/-!
# L1, part D: the average over the tilted initial direction, and the Markov property of `R^{v,d}`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

theorem radius_eq (v d x : ℝ) (a : ℝ × ℝ) (w : HalfPath × HalfPath × HalfPath) :
    Lev.toC (radius v d x a w) = pth v d (x • dir a) w := by
  have h : radius v d x a w = fun t => pth v d (x • dir a) w t := by
    funext t
    simp only [radius, pth, nrm, dir, Prod.smul_mk, smul_eq_mul, ContinuousMap.coe_mk, mul_assoc]
  ext t
  rw [toC_apply (by rw [h]; exact (pth v d (x • dir a) w).continuous), h]

theorem dirInt_congr {G H : ℝ × ℝ × ℝ → ℝ≥0∞} (h : ∀ a, G (dir a) = H (dir a)) : dirInt G = dirInt H := by
  unfold dirInt; exact lintegral_congr fun a => by rw [h]

theorem dirInt_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (G : ℝ × ℝ × ℝ → ℝ≥0∞) : dirInt (fun e => c * G e) = c * dirInt G := by
  unfold dirInt
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun a => mul_left_comm _ _ _

theorem lintegral_dirLaw (v d x : ℝ) {K : ℝ × ℝ × ℝ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ a, K (dir a) ∂dirLaw v d x =
      ENNReal.ofReal (4 * π * shc (d * x / v))⁻¹ * dirInt fun e => ENNReal.ofReal (Real.exp (d * x / v * e.1)) * K e := by
  have hs := shc_pos (d * x / v)
  have hpi := Real.pi_pos
  have hden : Measurable fun a : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (d * x / v * Real.cos a.1) * Real.sin a.1 / (4 * π * shc (d * x / v))) := by fun_prop
  have hKd : Measurable fun a : ℝ × ℝ => K (dir a) := hK.comp continuous_dir.measurable
  rw [dirLaw, lintegral_withDensity_eq_lintegral_mul _ hden hKd, dirInt,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_angles fun a ha => ?_
  have hsin := Real.sin_pos_of_mem_Ioo ha.1
  simp only [Pi.mul_apply]
  rw [← mul_assoc (ENNReal.ofReal (Real.sin a.1)), ← mul_assoc, ← ENNReal.ofReal_mul hsin.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [dir]
  field_simp

instance (v d x : ℝ) : SFinite (dirLaw v d x) := by unfold dirLaw; infer_instance

theorem condPosFrom_eq (v d x : ℝ) :
    condPosFrom v d x = ((dirLaw v d x).prod W3).map fun q => pth v d (x • dir q.1) q.2 := by
  unfold condPosFrom
  congr 1
  funext q
  exact radius_eq v d x q.1 q.2

/-- The expectation for the motion started at `x`. -/
theorem lintegral_condPosFrom (v d x : ℝ) {G : HalfPath → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w, G w ∂condPosFrom v d x =
      ENNReal.ofReal (4 * π * shc (d * x / v))⁻¹ *
        dirInt fun e => ENNReal.ofReal (Real.exp (d * x / v * e.1)) * En v d (x • e) G := by
  have hd : Measurable fun q : (ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => x • dir q.1 :=
    (continuous_dir.const_smul x).measurable.comp measurable_fst
  have hm : Measurable fun q : (ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => pth v d (x • dir q.1) q.2 :=
    measurable_pth_comp v d hd measurable_snd
  have hs : Measurable fun e : ℝ × ℝ × ℝ => x • e := measurable_const_smul x
  have hG2 : Measurable fun p : (ℝ × ℝ × ℝ) × HalfPath => G p.2 := hG.comp measurable_snd
  have hE : Measurable fun e : ℝ × ℝ × ℝ => En v d (x • e) G := measurable_En v d hs hG2
  have hGm : Measurable fun q : (ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => G (pth v d (x • dir q.1) q.2) := hG.comp hm
  rw [condPosFrom_eq, lintegral_map hG hm, lintegral_prod _ hGm.aemeasurable]
  exact lintegral_dirLaw v d x (K := fun e => En v d (x • e) G) hE

theorem isProbabilityMeasure' (v d x : ℝ) : IsProbabilityMeasure (condPosFrom v d x) := by
  constructor
  have h := lintegral_condPosFrom v d x (G := fun _ => 1) measurable_const
  have hs := shc_pos (d * x / v)
  have hpi := Real.pi_pos
  simp only [lintegral_const, one_mul, En, measure_univ, mul_one] at h
  rw [h, dirInt_axis, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

theorem nrm_smul_dir {y : ℝ} (hy : 0 ≤ y) (a : ℝ × ℝ) : nrm (y • dir a) = y := by
  have : (y • dir a).1 ^ 2 + (y • dir a).2.1 ^ 2 + (y • dir a).2.2 ^ 2 = y ^ 2 := by
    simp only [dir, Prod.smul_mk, smul_eq_mul]
    have h1 := Real.sin_sq_add_cos_sq a.1
    have h2 := Real.sin_sq_add_cos_sq a.2
    linear_combination (y ^ 2 * Real.sin a.1 ^ 2) * h2 + y ^ 2 * h1
  rw [nrm, this, Real.sqrt_sq hy]

/-- The part of the kernel which depends only on the radii. -/
def cKer (v d t x y : ℝ) : ℝ :=
  (√(2 * π * (v * t)))⁻¹ ^ 3 * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (v * t)) - d ^ 2 * t / (2 * v))

/-- The kernel of the text in terms of `sinh r / r`. -/
theorem qKer_eq {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (d : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    qKer v d t x y = (4 * π * shc (d * x / v))⁻¹ * (y ^ 2 * cKer v d t x y * (4 * π * shc (x * y / (v * t))) *
      (4 * π * shc (d * y / v))) := by
  have hpi := Real.pi_pos
  have hsF : ∀ z : ℝ, 0 < z → sFun v d z = z * Real.exp (-(d * z / v)) * shc (d * z / v) := by
    intro z hz
    unfold sFun
    split_ifs with hd
    · simp [hd, shc_zero]
    · have hne : d * z / v ≠ 0 := by positivity
      rw [shc_eq hne, Real.sinh_eq]
      have e : Real.exp (-2 * d * z / v) = Real.exp (-(d * z / v)) * Real.exp (-(d * z / v)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-(d * z / v)) * Real.exp (d * z / v) = 1 := by rw [← Real.exp_add]; simp
      rw [e]
      field_simp
      linear_combination (-1 : ℝ) * e2
  have hS : √(2 * π * (v * t)) ^ 2 = 2 * π * (v * t) := Real.sq_sqrt (by positivity)
  have hS0 : 0 < √(2 * π * (v * t)) := Real.sqrt_pos.2 (by positivity)
  have hinv : (√(2 * π * (v * t)))⁻¹ ^ 3 = (√(2 * π * (v * t)))⁻¹ * (2 * π * (v * t))⁻¹ := by
    have : (√(2 * π * (v * t)))⁻¹ ^ 3 = (√(2 * π * (v * t)))⁻¹ * (√(2 * π * (v * t)) ^ 2)⁻¹ := by ring
    rw [this, hS]
  rcases hx.eq_or_lt with rfl | hx
  · simp only [qKer, ite_true, uHit, gKer, cKer, hsF y hy, zero_mul, mul_zero, zero_div, shc_zero, hinv]
    have e : Real.exp (-(y - d * t) ^ 2 / (2 * (v * t))) * Real.exp (-(d * y / v)) =
        Real.exp (-(0 ^ 2 + y ^ 2) / (2 * (v * t)) - d ^ 2 * t / (2 * v)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [← e]
    field_simp
    ring
  · have hne : x * y / (v * t) ≠ 0 := by positivity
    simp only [qKer, ite_eq_right hx.ne', pKill, gKer, cKer, hsF y hy, hsF x hx, hinv, shc_eq hne, Real.sinh_eq]
    have hs := shc_pos (d * x / v)
    have e1 : Real.exp (d * (y - x) / v - d ^ 2 * t / (2 * v)) * Real.exp (-(y - x) ^ 2 / (2 * (v * t))) *
        Real.exp (-(d * y / v)) = Real.exp (-(x ^ 2 + y ^ 2) / (2 * (v * t)) - d ^ 2 * t / (2 * v)) *
          Real.exp (x * y / (v * t)) * Real.exp (-(d * x / v)) := by
      simp only [← Real.exp_add]; congr 1; field_simp; ring
    have e2 : Real.exp (d * (y - x) / v - d ^ 2 * t / (2 * v)) * Real.exp (-(y + x) ^ 2 / (2 * (v * t))) *
        Real.exp (-(d * y / v)) = Real.exp (-(x ^ 2 + y ^ 2) / (2 * (v * t)) - d ^ 2 * t / (2 * v)) *
          Real.exp (-(x * y / (v * t))) * Real.exp (-(d * x / v)) := by
      simp only [← Real.exp_add]; congr 1; field_simp; ring
    have e3 : Real.exp (d * (y - x) / v - d ^ 2 * t / (2 * v)) *
        ((√(2 * π * (v * t)))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * (v * t))) -
          (√(2 * π * (v * t)))⁻¹ * Real.exp (-(y + x) ^ 2 / (2 * (v * t)))) * (y * Real.exp (-(d * y / v)) * shc (d * y / v)) =
        (√(2 * π * (v * t)))⁻¹ * y * shc (d * y / v) * (Real.exp (-(x ^ 2 + y ^ 2) / (2 * (v * t)) - d ^ 2 * t / (2 * v)) *
          Real.exp (-(d * x / v)) * (Real.exp (x * y / (v * t)) - Real.exp (-(x * y / (v * t))))) := by
      linear_combination ((√(2 * π * (v * t)))⁻¹ * y * shc (d * y / v)) * (e1 - e2)
    rw [e3]
    have := Real.exp_pos (-(d * x / v))
    field_simp
    ring

/-- The tilted heat kernel, averaged over the initial direction. -/
theorem dirInt_heat {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (d : ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ × ℝ × ℝ) :
    dirInt (fun e => ENNReal.ofReal (Real.exp (d * x / v * e.1)) * ENNReal.ofReal (heat v d t (y - x • e))) =
      ENNReal.ofReal (cKer v d t x (nrm y) * Real.exp (d / v * y.1) * (4 * π * shc (x * nrm y / (v * t)))) := by
  have hc : 0 ≤ cKer v d t x (nrm y) * Real.exp (d / v * y.1) := by unfold cKer; positivity
  have hn2 : nrm y ^ 2 = y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hn : nrm ((x / (v * t)) • y) = x * nrm y / (v * t) := by
    have : ((x / (v * t)) • y).1 ^ 2 + ((x / (v * t)) • y).2.1 ^ 2 + ((x / (v * t)) • y).2.2 ^ 2 =
        (x * nrm y / (v * t)) ^ 2 := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have : (x * nrm y / (v * t)) ^ 2 = (x / (v * t)) ^ 2 * nrm y ^ 2 := by ring
      rw [this, hn2]; ring
    rw [nrm, this, Real.sqrt_sq]
    have : 0 ≤ nrm y := Real.sqrt_nonneg _
    positivity
  rw [ENNReal.ofReal_mul hc, ← hn, ← dirInt_dot]
  unfold dirInt
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun a => ?_
  dsimp only
  rw [mul_left_comm (ENNReal.ofReal (cKer v d t x (nrm y) * Real.exp (d / v * y.1))), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hc]
  congr 2
  simp only [heat, gKer, cKer, dir, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [hn2]
  have h1 := Real.sin_sq_add_cos_sq a.1
  have h2 := Real.sin_sq_add_cos_sq a.2
  have key : Real.exp (d * x / v * Real.cos a.1) * (Real.exp (-(y.1 - x * Real.cos a.1 - d * t) ^ 2 / (2 * (v * t))) *
      (Real.exp (-(y.2.1 - x * (Real.sin a.1 * Real.cos a.2)) ^ 2 / (2 * (v * t))) *
        Real.exp (-(y.2.2 - x * (Real.sin a.1 * Real.sin a.2)) ^ 2 / (2 * (v * t))))) =
      Real.exp (-(x ^ 2 + (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2)) / (2 * (v * t)) - d ^ 2 * t / (2 * v)) *
        Real.exp (d / v * y.1) * Real.exp (x / (v * t) * y.1 * Real.cos a.1 + x / (v * t) * y.2.1 * (Real.sin a.1 * Real.cos a.2) +
          x / (v * t) * y.2.2 * (Real.sin a.1 * Real.sin a.2)) := by
    simp only [← Real.exp_add]
    congr 1
    field_simp
    linear_combination (-x ^ 2 * Real.sin a.1 ^ 2) * h2 - x ^ 2 * h1
  linear_combination ((√(2 * π * (v * t)))⁻¹ ^ 3) * key

end MoT.S04L1
