import MoT.S08EA

/-!
# Piece 8f, part A: conformal maps from the strip onto the disk

`mb p q u = (p u + q ε)/(u + ε)`, `ε = i/(1 - p̄ q)`: the map of the half-plane onto the disk with `∞ ↦ p`, `0 ↦ q`, with explicit coefficients.
`exists_mb`: every conformal map of the strip onto the disk is `z ↦ mb p q (e^{z - m})` for two different points `p`, `q` of the circle.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Real ComplexConjugate

namespace MoT.S08F
open Anc8 S08E

/-- The number `ε` of the header. -/
def ep (p q : ℂ) : ℂ := Complex.I / (1 - conj p * q)

/-- The map of the half-plane onto the disk with `∞ ↦ p`, `0 ↦ q`. -/
def mb (p q u : ℂ) : ℂ := (p * u + q * ep p q) / (u + ep p q)

/-- Its inverse. -/
def mbInv (p q w : ℂ) : ℂ := ep p q * (q - w) / (w - p)

variable {p q : ℂ}

theorem ep_im (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : p ≠ q) : 0 < (ep p q).im := by
  have hp' : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]; norm_num
  set c := 1 - conj p * q with hc
  have h1 : c ≠ 0 := fun h0 => h (by
    have : conj p * q = 1 := (sub_eq_zero.1 h0).symm
    calc p = p * (conj p * q) := by rw [this, mul_one]
      _ = (conj p * p) * q := by ring
      _ = q := by rw [hp', one_mul])
  have h2 : 0 < Complex.normSq c := Complex.normSq_pos.2 h1
  have h3 : ‖conj p * q‖ = 1 := by rw [norm_mul, Complex.norm_conj, hp, hq, one_mul]
  have h4 : Complex.normSq c = 2 * c.re := by
    have h5 : Complex.normSq (conj p * q) = 1 := by rw [Complex.normSq_eq_norm_sq, h3]; norm_num
    rw [Complex.normSq_apply] at h5 ⊢
    have e1 : c.re = 1 - (conj p * q).re := by rw [hc]; simp
    have e2 : c.im = -(conj p * q).im := by rw [hc]; simp
    rw [e1, e2]; nlinarith
  have h6 : (ep p q).im = c.re / Complex.normSq c := by
    rw [ep, ← hc, Complex.div_im]; simp
  rw [h6]; exact div_pos (by linarith) h2

theorem den_ne (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : p ≠ q) {u : ℂ} (hu : 0 ≤ u.im) : u + ep p q ≠ 0 := fun h0 => by
  have h1 := ep_im hp hq h
  have h2 : (u + ep p q).im = 0 := by rw [h0]; rfl
  rw [Complex.add_im] at h2; linarith

theorem mb_cont (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : p ≠ q) {u : ℂ} (hu : 0 ≤ u.im) : ContinuousAt (mb p q) u :=
  ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div (continuousAt_id.add continuousAt_const) (den_ne hp hq h hu)

theorem mb_zero (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : p ≠ q) : mb p q 0 = q := by
  have h1 := den_ne hp hq h (u := 0) le_rfl
  rw [zero_add] at h1
  rw [mb, mul_zero, zero_add, zero_add, mul_div_cancel_right₀ _ h1]

theorem mb_inf : Tendsto (mb p q) (Bornology.cobounded ℂ) (𝓝 p) := by
  have h1 : Tendsto (fun u : ℂ => p + (q * ep p q - p * ep p q) * (u + ep p q)⁻¹) (Bornology.cobounded ℂ) (𝓝 (p + (q * ep p q - p * ep p q) * 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv₀_cobounded.comp ?_))
    exact tendsto_add_const_cobounded _
  rw [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  have h2 : ∀ᶠ u : ℂ in Bornology.cobounded ℂ, u ≠ -ep p q := Bornology.eventually_ne_cobounded _
  filter_upwards [h2] with u hu
  have h3 : u + ep p q ≠ 0 := fun h => hu (eq_neg_of_add_eq_zero_left h)
  rw [mb]; field_simp; ring

theorem mbInv_mb (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : p ≠ q) {u : ℂ} (hu : 0 ≤ u.im) : mbInv p q (mb p q u) = u := by
  have h1 := den_ne hp hq h hu
  have h2 : ep p q ≠ 0 := by simpa using den_ne hp hq h (u := 0) le_rfl
  have h3 : q - p ≠ 0 := sub_ne_zero.2 h.symm
  have e1 : q - mb p q u = (q - p) * u / (u + ep p q) := by rw [mb]; field_simp; ring
  have e2 : mb p q u - p = (q - p) * ep p q / (u + ep p q) := by rw [mb]; field_simp; ring
  rw [mbInv, e1, e2]; field_simp

theorem exp_im {z : ℂ} (hz : z ∈ S) : 0 < (Complex.exp z).im := by
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mem_S.1 hz).1 (mem_S.1 hz).2)

theorem sub_mem_S {z : ℂ} (m : ℝ) (hz : z ∈ S) : z + m ∈ S := by
  rw [mem_S] at hz ⊢; simpa using hz

/-- The logarithm maps the half-plane onto the strip. -/
theorem log_mem {w : ℂ} (hw : 0 < w.im) : Complex.log w ∈ S := by
  rw [mem_S, Complex.log_im]
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw.le) fun h => ?_, lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_⟩
  · exact hw.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  · exact hw.ne' (Complex.arg_eq_pi_iff.1 h).2

theorem log_exp_S {z : ℂ} (hz : z ∈ S) : Complex.log (Complex.exp z) = z := by
  have := Real.pi_pos
  exact Complex.log_exp (by linarith [(mem_S.1 hz).1]) (mem_S.1 hz).2.le

/-- **Every conformal map of the strip onto the disk is a map `mb`.** -/
theorem exists_mb {μ : ℂ → ℂ} (hμ : IsConformalBijection μ S (ball 0 1)) :
    ∃ p q : ℂ, ∃ m : ℝ, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ p ≠ q ∧ ∀ z ∈ S, μ z = mb p q (Complex.exp (z - m)) := by
  have hH : ∀ {w : ℂ}, w ∈ QuantumZipper.H ↔ 0 < w.im := Iff.rfl
  have h1 : IsConformalBijection (fun w => μ (Complex.log (QuantumZipper.CA.cayleyInv w))) (ball 0 1) (ball 0 1) := by
    have hi : ∀ w ∈ ball (0 : ℂ) 1, QuantumZipper.CA.cayleyInv w ∈ QuantumZipper.H := fun w hw => QuantumZipper.CA.cayleyInv_mem_H hw
    have hn : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 1 := fun w hw h => by rw [h] at hw; simp at hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine hμ.1.comp (fun w hw => ?_) fun w hw => log_mem (hi w hw)
      exact ((Complex.differentiableAt_log (Or.inr (hH.1 (hi w hw)).ne')).comp w
        (QuantumZipper.CA.differentiableAt_cayleyInv (hn w hw))).differentiableWithinAt
    · exact fun w hw => hμ.2.mapsTo (log_mem (hi w hw))
    · intro w hw w' hw' h
      have h2 := hμ.2.injOn (log_mem (hi w hw)) (log_mem (hi w' hw')) h
      have h0 : ∀ {u : ℂ}, u ∈ QuantumZipper.H → u ≠ 0 := fun hu h => by rw [hH, h] at hu; simp at hu
      have h3 := congrArg Complex.exp h2
      rw [Complex.exp_log (h0 (hi w hw)), Complex.exp_log (h0 (hi w' hw'))] at h3
      rw [← QuantumZipper.CA.cayley_cayleyInv (hn w hw), h3, QuantumZipper.CA.cayley_cayleyInv (hn w' hw')]
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hμ.2.surjOn hy
      have h2 : Complex.exp z ∈ QuantumZipper.H := exp_im hz
      refine ⟨QuantumZipper.CA.cayley (Complex.exp z), QuantumZipper.CA.cayley_mem_ball h2, ?_⟩
      show μ (Complex.log (QuantumZipper.CA.cayleyInv (QuantumZipper.CA.cayley (Complex.exp z)))) = μ z
      rw [QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt (show 0 < (Complex.exp z).im from h2))), log_exp_S hz]
  obtain ⟨c, a, hc, ha, he⟩ := InteractingSLE.exists_eqOn_mul_diskMobius_of_isConformalBijection h1
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hne : ∀ {b : ℂ}, ‖b‖ < 1 → 1 - b ≠ 0 ∧ 1 + b ≠ 0 := fun {b} hb => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← sub_eq_zero.1 h, norm_one] at hb; exact lt_irrefl _ hb
    · rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hb; exact lt_irrefl _ hb
  obtain ⟨a1, a2⟩ := hne ha'
  obtain ⟨b1, b2⟩ := hne (b := conj a) (by rwa [Complex.norm_conj])
  have n1 : ‖1 - conj a‖ = ‖1 - a‖ := by rw [← Complex.norm_conj (1 - a)]; simp
  have n2 : ‖1 + conj a‖ = ‖1 + a‖ := by rw [← Complex.norm_conj (1 + a)]; simp
  have m1 : ‖1 - a‖ ≠ 0 := norm_ne_zero_iff.2 a1
  have m2 : ‖1 + a‖ ≠ 0 := norm_ne_zero_iff.2 a2
  have hcc : conj c * c = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  set p := c * (1 - a) / (1 - conj a) with hp
  set q := -c * (1 + a) / (1 + conj a) with hq
  have hp1 : ‖p‖ = 1 := by rw [hp, norm_div, norm_mul, hc, n1, one_mul, div_self m1]
  have hq1 : ‖q‖ = 1 := by rw [hq, norm_div, norm_mul, norm_neg, hc, n2, one_mul, div_self m2]
  set r : ℝ := 2 * (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 with hr
  have hr0 : 0 < r := by
    refine div_pos (mul_pos two_pos ?_) (by positivity)
    nlinarith [norm_nonneg a]
  have q1 : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have q2 : (1 - a) * (1 - conj a) = ((‖1 - a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show 1 - conj a = conj (1 - a) by simp, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have key : 1 - conj p * q = 2 * (1 - a * conj a) / ((1 - a) * (1 + conj a)) := by
    have e1 : conj p = conj c * (1 - conj a) / (1 - a) := by rw [hp]; simp
    rw [e1, hq, show conj c * (1 - conj a) / (1 - a) * (-c * (1 + a) / (1 + conj a)) =
      -(conj c * c) * ((1 - conj a) * (1 + a)) / ((1 - a) * (1 + conj a)) by field_simp, hcc]
    field_simp; ring
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hrC : (r : ℂ) = 2 * (1 - a * conj a) / ((1 - a) * (1 - conj a)) := by rw [q1, q2, hr]; push_cast; ring
  have hnum : 1 - a * conj a ≠ 0 := by
    rw [q1]; norm_cast; nlinarith [norm_nonneg a]
  have hep : (r : ℂ) * ep p q = Complex.I * (1 + conj a) / (1 - conj a) := by
    rw [ep, key, hrC]; field_simp
  have hpq : p ≠ q := fun h => by
    have h2 : conj p * q = 1 := by
      rw [← h, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp1]; norm_num
    rw [h2, sub_self] at key
    exact (div_ne_zero (mul_ne_zero two_ne_zero hnum) (mul_ne_zero a1 b2)) key.symm
  refine ⟨p, q, Real.log r, hp1, hq1, hpq, fun z hz => ?_⟩
  have h2 : 0 < (Complex.exp z).im := exp_im hz
  set w := Complex.exp z with hw
  have h3 : w + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg h2.le
  have h4 := he (QuantumZipper.CA.cayley_mem_ball (show w ∈ QuantumZipper.H from h2))
  simp only at h4
  rw [QuantumZipper.CA.cayleyInv_cayley h3, hw, log_exp_S hz, ← hw] at h4
  have h5 : Complex.exp (z - (Real.log r : ℝ)) = w / r := by
    rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hr0]
  have h6 : mb p q (w / r) = (p * w + q * (r * ep p q)) / (w + r * ep p q) := by
    have : w / r + ep p q = (w + r * ep p q) / r := by field_simp
    rw [mb, this, div_div_eq_mul_div]; congr 1; field_simp
  have h7 : w + r * ep p q ≠ 0 := fun h => by
    have h8 : (w + r * ep p q).im = w.im + r * (ep p q).im := by simp
    have h9 := ep_im hp1 hq1 hpq
    rw [h] at h8; simp only [Complex.zero_im] at h8
    nlinarith [mul_pos hr0 h9]
  have h10 : 1 - conj a * QuantumZipper.CA.cayley w ≠ 0 := by
    refine (hne ?_).1
    rw [norm_mul, Complex.norm_conj]
    have := mem_ball_zero_iff.1 (QuantumZipper.CA.cayley_mem_ball (show w ∈ QuantumZipper.H from h2))
    nlinarith [norm_nonneg a, norm_nonneg (QuantumZipper.CA.cayley w)]
  have h11 : w + Complex.I - conj a * (w - Complex.I) ≠ 0 := fun h => h10 (by
    rw [QuantumZipper.CA.cayley, show 1 - conj a * ((w - Complex.I) / (w + Complex.I)) = (w + Complex.I - conj a * (w - Complex.I)) / (w + Complex.I) by
      field_simp, h, zero_div])
  have h12 : QuantumZipper.CA.diskMobius a (QuantumZipper.CA.cayley w) =
      (w - Complex.I - a * (w + Complex.I)) / (w + Complex.I - conj a * (w - Complex.I)) := by
    rw [QuantumZipper.CA.diskMobius, div_eq_div_iff h10 h11, QuantumZipper.CA.cayley]; field_simp
  have h13 : w + Complex.I * (1 + conj a) / (1 - conj a) = (w + Complex.I - conj a * (w - Complex.I)) / (1 - conj a) := by
    field_simp; ring
  rw [h4, h5, h6, eq_div_iff h7, hep, h12, h13]
  set d := w + Complex.I - conj a * (w - Complex.I) with hd
  rw [show c * ((w - Complex.I - a * (w + Complex.I)) / d) * (d / (1 - conj a)) = c * (w - Complex.I - a * (w + Complex.I)) / (1 - conj a) by
    field_simp, hp, hq]
  field_simp
  ring

end MoT.S08F
