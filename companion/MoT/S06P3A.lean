import MoT.S03F5E

/-!
# 6.P3, part A: the covariance of the mixed field near a small disk, and the inequality for the inverse mass

`ker_diff`: on the disk of radius `3δ/2` around a point at distance at least `3δ` from the two sides, the covariance of the mixed field is at
most the Green function of the disk of radius `2δ` plus `2 log (1/δ) + C` ("one log comes from the small Dirichlet radius and at most one
from a reflected singularity").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P3

open Anc6

/-- The Green function of the unit disk. -/
def gD (z w : ℂ) : ℝ := QuantumZipper.K3.discG 0 1 z w

theorem gD_eq (z w : ℂ) : gD z w = Real.log ‖1 - z * star w‖ - Real.log ‖z - w‖ := by
  unfold gD QuantumZipper.K3.discG
  simp

theorem mem_right {z : ℂ} : z ∈ points rightStrip ↔ (0 < z.im ∧ z.im < π) ∧ 0 < z.re := by rw [S03F5.points_right]; exact Iff.rfl

theorem norm_exp_neg (z : ℂ) : ‖Complex.exp (-z)‖ = Real.exp (-z.re) := by rw [Complex.norm_exp]; simp

theorem im_exp_neg (z : ℂ) : (Complex.exp (-z)).im = -(Real.exp (-z.re) * Real.sin z.im) := by
  rw [Complex.exp_im]; simp

/-- The mixed covariance is the even part of the Green function of the unit disk, in the coordinate `e^{-z}`. -/
theorem mix_eq (z w : ℂ) : mixKer z w = gD (Complex.exp (-z)) (Complex.exp (-w)) + gD (Complex.exp (-z)) (star (Complex.exp (-w))) := by
  rw [gD_eq, gD_eq, star_star]; unfold mixKer; ring

/-- `|e^{-z} - e^{-w}| ≥ e^{-4} |z-w| / 2` for near points with `x ≤ 4`. -/
theorem exp_sub_ge {z w : ℂ} (hz : z.re ≤ 4) (h : ‖z - w‖ ≤ 1 / 2) :
    Real.exp (-4) * (‖z - w‖ / 2) ≤ ‖Complex.exp (-z) - Complex.exp (-w)‖ := by
  have e : Complex.exp (-z) - Complex.exp (-w) = -(Complex.exp (-z) * (Complex.exp (z - w) - 1)) := by
    rw [mul_sub, ← Complex.exp_add]; ring_nf
  rw [e, norm_neg, norm_mul, norm_exp_neg]
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := z - w) (by linarith)
  have h2 : ‖z - w‖ - ‖Complex.exp (z - w) - 1 - (z - w)‖ ≤ ‖Complex.exp (z - w) - 1‖ := by
    have := norm_sub_norm_le (z - w) (-(Complex.exp (z - w) - 1 - (z - w)))
    rw [norm_neg] at this
    refine this.trans (le_of_eq ?_)
    congr 1; ring
  have h3 : ‖z - w‖ / 2 ≤ ‖Complex.exp (z - w) - 1‖ := by nlinarith [norm_nonneg (z - w)]
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) h3 (by positivity) (Real.exp_pos _).le

/-- `sin y ≥ δ/2` at distance `δ` from the sides. -/
theorem sin_ge {y δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ y) (h2 : y ≤ π - δ) : δ / 2 ≤ Real.sin y := by
  have key : ∀ t : ℝ, δ ≤ t → t ≤ π / 2 → δ / 2 ≤ Real.sin t := fun t a b => by
    refine le_trans ?_ (Real.mul_le_sin (by linarith) b)
    have : 1 / 2 ≤ 2 / π := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith
  rcases le_total y (π / 2) with h | h
  · exact key y h1 h
  · rw [← Real.sin_pi_sub]; exact key _ (by linarith) (by linarith)

theorem exp_star_ge {z w : ℂ} {δ : ℝ} (h0 : 0 < δ) (hz : z.re ≤ 4) (h1 : δ ≤ z.im) (h2 : z.im ≤ π - δ) (h3 : 0 < w.im) (h4 : w.im < π) :
    Real.exp (-4) * (δ / 2) ≤ ‖Complex.exp (-z) - star (Complex.exp (-w))‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have e : (Complex.exp (-z) - star (Complex.exp (-w))).im = -(Real.exp (-z.re) * Real.sin z.im + Real.exp (-w.re) * Real.sin w.im) := by
    have : (star (Complex.exp (-w))).im = -(Complex.exp (-w)).im := Complex.conj_im _
    rw [Complex.sub_im, this, im_exp_neg, im_exp_neg]; ring
  have s1 := sin_ge h0 h1 h2
  have s2 := Real.sin_pos_of_pos_of_lt_pi h3 h4
  have s3 : Real.exp (-4) * (δ / 2) ≤ Real.exp (-z.re) * Real.sin z.im :=
    mul_le_mul (Real.exp_le_exp.2 (by linarith)) s1 (by positivity) (Real.exp_pos _).le
  have s4 : 0 < Real.exp (-w.re) * Real.sin w.im := by positivity
  rw [e, abs_neg, abs_of_pos (by linarith [show 0 < Real.exp (-4) * (δ / 2) by positivity])]
  linarith

/-- The bound for the mixed covariance. -/
theorem mix_le {z w : ℂ} {δ : ℝ} (h0 : 0 < δ) (hz : 0 < z.re) (hz' : z.re ≤ 4) (h1 : δ ≤ z.im) (h2 : z.im ≤ π - δ) (hw : 0 < w.re) (h3 : 0 < w.im)
    (h4 : w.im < π) (hzw : ‖z - w‖ ≤ 1 / 2) (hne : z ≠ w) : mixKer z w ≤ 4 * Real.log 2 + 8 - Real.log ‖z - w‖ - Real.log δ := by
  have hp : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have l1 : ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → Real.log ‖1 - u * v‖ ≤ Real.log 2 := fun u v hu hv => by
    have h : ‖1 - u * v‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul]; nlinarith [norm_nonneg u, norm_nonneg v]
    rcases (norm_nonneg (1 - u * v)).eq_or_lt with h' | h'
    · rw [← h', Real.log_zero]; positivity
    · exact Real.log_le_log h' h
  have u1 : ‖Complex.exp (-z)‖ ≤ 1 := by rw [norm_exp_neg]; exact Real.exp_le_one_iff.2 (by linarith)
  have u2 : ‖Complex.exp (-w)‖ ≤ 1 := by rw [norm_exp_neg]; exact Real.exp_le_one_iff.2 (by linarith)
  have a1 := l1 (Complex.exp (-z)) (star (Complex.exp (-w))) u1 (by rwa [norm_star])
  have a2 := l1 (Complex.exp (-z)) (Complex.exp (-w)) u1 u2
  have a3 := Real.log_le_log (by positivity) (exp_sub_ge hz' hzw)
  have a4 := Real.log_le_log (by positivity) (exp_star_ge h0 hz' h1 h2 h3 h4)
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_div (by positivity) two_ne_zero] at a3 a4
  unfold mixKer
  dsimp only
  change Real.log ‖1 - Complex.exp (-z) * star (Complex.exp (-w))‖ + Real.log ‖1 - Complex.exp (-z) * Complex.exp (-w)‖ -
    Real.log ‖Complex.exp (-z) - Complex.exp (-w)‖ - Real.log ‖Complex.exp (-z) - star (Complex.exp (-w))‖ ≤ _
  linarith

/-- The bound for the Green function of the disk with center `c` and radius `ρ`. -/
theorem disk_ge {z w c : ℂ} {ρ : ℝ} (h0 : 0 < ρ) (hz : ‖z - c‖ ≤ 3 / 4 * ρ) (hw : ‖w - c‖ ≤ 3 / 4 * ρ) (hne : z ≠ w) :
    -2 * Real.log 2 + Real.log ρ - Real.log ‖z - w‖ ≤ gD ((z - c) / ρ) ((w - c) / ρ) := by
  have hp : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hn : ∀ u : ℂ, ‖u / (ρ : ℂ)‖ = ‖u‖ / ρ := fun u => by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  have b : ∀ u : ℂ, ‖u‖ ≤ 3 / 4 * ρ → ‖u / (ρ : ℂ)‖ ≤ 3 / 4 := fun u hu => by rw [hn, div_le_iff₀ h0]; exact hu
  rw [gD_eq, show (z - c) / (ρ : ℂ) - (w - c) / ρ = (z - w) / ρ by ring, hn, Real.log_div hp.ne' h0.ne']
  have h1 : (4 : ℝ)⁻¹ ≤ ‖1 - (z - c) / ρ * star ((w - c) / ρ)‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) ((z - c) / ρ * star ((w - c) / ρ))
    rw [norm_one, norm_mul, norm_star] at h2
    have := b _ hz; have := b _ hw
    nlinarith [norm_nonneg ((z - c) / (ρ : ℂ)), norm_nonneg ((w - c) / (ρ : ℂ))]
  have h3 := Real.log_le_log (by norm_num) h1
  rw [Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h3
  push_cast at h3
  linarith

/-- The points at which the mass is estimated: `1/2 ≤ x ≤ 3`, distance at least `3δ` from the sides. -/
structure Mid (c : ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1 / 16
  re_ge : 1 / 2 ≤ c.re
  re_le : c.re ≤ 3
  im_ge : 3 * δ ≤ c.im
  im_le : c.im ≤ π - 3 * δ

theorem near_coord {z c : ℂ} {r : ℝ} (h : ‖z - c‖ ≤ r) : |z.re - c.re| ≤ r ∧ |z.im - c.im| ≤ r :=
  ⟨(by simpa using (Complex.abs_re_le_norm (z - c)).trans h), (by simpa using (Complex.abs_im_le_norm (z - c)).trans h)⟩

theorem Mid.sub {c : ℂ} {δ : ℝ} (h : Mid c δ) : Metric.closedBall c (2 * δ) ⊆ points rightStrip := fun z hz => by
  obtain ⟨h1, h2⟩ := near_coord (mem_closedBall_iff_norm.1 hz)
  rw [abs_le] at h1 h2
  have := h.pos; have := h.small; have := h.re_ge; have := h.im_ge; have := h.im_le
  exact mem_right.2 ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- **The difference of the two covariances**: "variance at most `2 log (1/σ) + C`". -/
theorem ker_diff {c : ℂ} {δ : ℝ} (h : Mid c δ) {z w : ℂ} (hz : ‖z - c‖ ≤ 3 / 2 * δ) (hw : ‖w - c‖ ≤ 3 / 2 * δ) (hne : z ≠ w) :
    mixKer z w ≤ gD ((z - c) / (2 * δ : ℝ)) ((w - c) / (2 * δ : ℝ)) + (14 - 2 * Real.log δ) := by
  have hp := h.pos; have hs := h.small
  have mz := mem_right.1 (h.sub (mem_closedBall_iff_norm.2 (hz.trans (by linarith))))
  have mw := mem_right.1 (h.sub (mem_closedBall_iff_norm.2 (hw.trans (by linarith))))
  obtain ⟨h1, h2⟩ := near_coord hz
  rw [abs_le] at h1 h2
  have k1 := h.re_le; have k2 := h.im_ge; have k3 := h.im_le
  have hzw : ‖z - w‖ ≤ 1 / 2 := by
    have := norm_sub_le (z - c) (w - c)
    rw [show z - c - (w - c) = z - w by ring] at this
    linarith
  have a := mix_le hp mz.2 (by linarith) (by linarith) (by linarith) mw.2 mw.1.1 mw.1.2 hzw hne
  have b := disk_ge (c := c) (ρ := 2 * δ) (by linarith) (by linarith) (by linarith) hne
  rw [Real.log_mul two_ne_zero hp.ne'] at b
  have := Real.log_two_lt_d9
  linarith

/-- **Cauchy-Schwarz for the inverse mass**: `1/∫ e^{u} dm ≤ m^{-2} ∫ e^{-u} dm`. -/
theorem inv_mass {X : Type} [MeasurableSpace X] {m : Measure X} (h0 : m univ ≠ 0) (h1 : m univ ≠ ⊤) {u : X → ℝ} (hu : AEMeasurable u m) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (u x)) ∂m)⁻¹ ≤ (m univ)⁻¹ * ((m univ)⁻¹ * ∫⁻ x, ENNReal.ofReal (Real.exp (-u x)) ∂m) := by
  set A := ∫⁻ x, ENNReal.ofReal (Real.exp (u x)) ∂m
  set B := ∫⁻ x, ENNReal.ofReal (Real.exp (-u x)) ∂m
  have hm : ∀ t : ℝ, AEMeasurable (fun x => ENNReal.ofReal (Real.exp (t * u x))) m := fun t => (hu.const_mul t).exp.ennreal_ofReal
  have key : m univ * m univ ≤ A * B := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m (p := 2) (q := 2) (by constructor <;> norm_num) (hm (1 / 2)) (hm (-(1 / 2)))
    have e1 : ∀ x, ((fun x => ENNReal.ofReal (Real.exp (1 / 2 * u x))) * fun x => ENNReal.ofReal (Real.exp (-(1 / 2) * u x))) x = 1 := fun x => by
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show 1 / 2 * u x + -(1 / 2) * u x = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
    have e2 : ∀ t : ℝ, ∀ x, ENNReal.ofReal (Real.exp (t * u x)) ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (2 * t * u x)) := fun t x => by
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
    simp only [e1, e2, lintegral_one] at h
    norm_num at h
    have h3 : m univ ≤ (A * B) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      simpa [A, B] using h
    calc m univ * m univ ≤ (A * B) ^ (1 / 2 : ℝ) * (A * B) ^ (1 / 2 : ℝ) := mul_le_mul' h3 h3
      _ = A * B := by rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have hA : A ≠ 0 := fun h => by
    rw [h, zero_mul, nonpos_iff_eq_zero, mul_self_eq_zero] at key; exact h0 key
  rcases eq_or_ne A ⊤ with hA' | hA'
  · rw [hA', ENNReal.inv_top]; exact zero_le
  calc A⁻¹ = A⁻¹ * ((m univ)⁻¹ * ((m univ)⁻¹ * (m univ * m univ))) := by
        rw [← mul_assoc (m univ)⁻¹ (m univ), ENNReal.inv_mul_cancel h0 h1, one_mul, ENNReal.inv_mul_cancel h0 h1, mul_one]
    _ ≤ A⁻¹ * ((m univ)⁻¹ * ((m univ)⁻¹ * (A * B))) := by gcongr
    _ = (A⁻¹ * A) * ((m univ)⁻¹ * ((m univ)⁻¹ * B)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hA hA', one_mul]

end MoT.S06P3
