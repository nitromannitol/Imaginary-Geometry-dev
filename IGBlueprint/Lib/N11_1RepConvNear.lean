import IGBlueprint.Lib.N11_1RepConvNbd
import IGBlueprint.Lib.N11_1RepConvLog
import InteractingSLE.Spec.Supplement.BHMeanReal

/-! # Node 11.1, `Conv`: the angles near a free point of the line, uniformly in the driver and the time -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (fwdHull fwdMap IsForwardSol logDerivFwd)
open InteractingSLE InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_1Rep

theorem arg_small {q : ℂ} {θ : ℝ} (hθ : θ ≤ 1 / 2) (hq : ‖q - 1‖ ≤ θ) : |q.arg| ≤ 3 / 2 * θ := by
  have h1 := Complex.norm_log_one_add_half_le_self (hq.trans hθ)
  rw [add_sub_cancel] at h1
  rw [← Complex.log_im]
  exact (Complex.abs_im_le_norm _).trans (h1.trans (by linarith))

theorem arg_mul_close {p q : ℂ} {θ : ℝ} (hp : 0 < p.im) (hθ : θ ≤ 1 / 2) (hq : ‖q - 1‖ ≤ θ) (hpq : 0 < (p * q).im) :
    |(p * q).arg - p.arg| ≤ 3 / 2 * θ := by
  have h1 := arg_small hθ hq
  have hpi := Real.pi_gt_three
  have h2 := abs_le.1 h1
  have hp0 : p ≠ 0 := fun e => by rw [e] at hp; exact lt_irrefl _ hp
  have hq0 : q ≠ 0 := fun e => by rw [e, mul_zero] at hpq; exact lt_irrefl _ hpq
  have h3 : p.arg ∈ Ioo 0 Real.pi := by
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hp.le) fun e => ?_, Complex.arg_lt_pi_iff.2 (Or.inr hp.ne')⟩
    exact hp.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  have h4 : p.arg + q.arg ≤ Real.pi := by
    by_contra h5
    rw [not_le] at h5
    have h6 : (p * q).im = ‖p‖ * ‖q‖ * Real.sin (p.arg + q.arg) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p, ← Complex.norm_mul_exp_arg_mul_I q]
      rw [mul_mul_mul_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
    have h7 : Real.sin (p.arg + q.arg) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := p.arg + q.arg - Real.pi) (by linarith) (by linarith [h3.2])
      rw [Real.sin_sub_pi] at this
      linarith
    rw [h6] at hpq
    exact absurd hpq (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) h7.le))
  rw [(Complex.arg_mul_eq_add_arg_iff hp0 hq0).2 ⟨by linarith [h3.1], h4⟩, add_sub_cancel_left]
  exact h1

theorem NearLin.arg {f : ℂ → ℂ} {x ρ θ A : ℝ} (h : NearLin f x ρ θ A) (hθ : θ ≤ 1 / 2) {z : ℂ} (hz : z ∈ ball (x : ℂ) ρ)
    (hzi : 0 < z.im) (hfz : 0 < (f z).im) {t : ℝ} (ht : (t : ℂ) ∈ ball (x : ℂ) ρ) :
    |(f z - ((f t).re : ℝ)).arg - (z - t).arg| ≤ 3 / 2 * θ := by
  have hA : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
  have hzt : 0 < (z - t).im := by simpa using hzi
  have hzt0 : z - t ≠ 0 := fun e => by rw [e] at hzt; exact lt_irrefl _ hzt
  have h1 : f t = ((f t).re : ℂ) := Complex.ext (by simp) (by simp [h.real t ht])
  set q := (f z - f t) / (A * (z - t)) with hq
  have h2 : ‖q - 1‖ ≤ θ := by
    have e : q - 1 = (f z - f t - A * (z - t)) / (A * (z - t)) := by
      rw [hq, div_sub_one (mul_ne_zero hA hzt0)]
    rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 (mul_ne_zero hA hzt0)), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h.pos.le, ← mul_assoc]
    exact h.lin z hz t ht
  have h3 : f z - f t = A * ((z - t) * q) := by
    rw [hq]; field_simp
  have h4 : 0 < ((z - t) * q).im := by
    have h5 : 0 < (f z - f t).im := by rw [Complex.sub_im, h.real t ht, sub_zero]; exact hfz
    rw [h3, Complex.im_ofReal_mul] at h5
    exact (mul_pos_iff_of_pos_left h.pos).1 h5
  rw [← h1, h3, Complex.arg_real_mul _ h.pos]
  exact arg_mul_close hzt hθ h2 h4

/-- The state of the flow near `x`. -/
structure Free₀ (W : ℝ → ℝ) (s x r : ℝ) : Prop where
  cont : Continuous W
  zero : W 0 = 0
  nonneg : 0 ≤ s
  dis : Disjoint (ball (x : ℂ) r) (fwdHull W s)

theorem Free₀.im_pos {W : ℝ → ℝ} {s x r : ℝ} (h : Free₀ W s x r) {z : ℂ} (hz : z ∈ ball (x : ℂ) r) (hzi : 0 < z.im) :
    z ∈ QuantumZipper.H \ fwdHull W s ∧ 0 < (fwdMap W s z).im := by
  have h1 : z ∈ QuantumZipper.H \ fwdHull W s := ⟨hzi, fun h2 => Set.disjoint_left.1 h.dis hz h2⟩
  exact ⟨h1, QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont h.nonneg h1⟩

theorem rad_lt {r θ : ℝ} (hr : 0 < r) : rad (r / 2) θ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- **The argument of the derivative is small near a free point.** -/
theorem near_log {x r θ : ℝ} (hr : 0 < r) (h00 : (0 : ℂ) ∉ ball (x : ℂ) r) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) {W : ℝ → ℝ} {s : ℝ}
    (h : Free₀ W s x r) {z : ℂ} (hz : z ∈ ball (x : ℂ) (rad (r / 2) θ)) (hzi : 0 < z.im) :
    |(logDerivFwd W s z).im| ≤ 3 / 2 * θ := by
  obtain ⟨f, A, hf, he, -⟩ := flow_nearLin h.cont h.zero h.nonneg hr hθ (hθ1.trans (by norm_num)) h.dis h00
  set J : Set ℂ := ball (x : ℂ) (rad (r / 2) θ) ∩ QuantumZipper.H with hJ
  have hρ := rad_pos (half_pos hr) hθ
  have hJo : IsOpen J := isOpen_ball.inter QuantumZipper.isOpen_H
  have hJc : IsPreconnected J := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hJa : ∀ y ∈ J, y ∈ QuantumZipper.H \ fwdHull W s := fun y hy => (h.im_pos (ball_subset_ball (rad_lt hr).le hy.1) hy.2).1
  have hq : ∀ y ∈ J, ‖Complex.exp (logDerivFwd W s y) / A - 1‖ ≤ θ := fun y hy => by
    rw [← Ito.deriv_fwdMap_eq_exp h.cont h.nonneg (hJa y hy), ← (he.eventuallyEq_of_mem (hJo.mem_nhds hy)).deriv_eq]
    have hA : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hf.pos.ne'
    rw [div_sub_one hA, norm_div, Complex.norm_real, Real.norm_of_nonneg hf.pos.le, div_le_iff₀ hf.pos]
    exact hf.slope y hy.1
  have hcos : ∀ y ∈ J, 0 < Real.cos (logDerivFwd W s y).im := fun y hy => by
    have h1 := (Complex.abs_re_le_norm _).trans (hq y hy)
    rw [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re, Complex.exp_re] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : 0 < Real.exp (logDerivFwd W s y).re * Real.cos (logDerivFwd W s y).im / A := by linarith
    have h4 := (div_pos_iff_of_pos_right hf.pos).1 h3
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 h4
  have hxc : (x : ℂ) ∉ closure (fwdHull W s) := fun hc => by
    obtain ⟨y, h1, h2⟩ := mem_closure_iff.1 hc _ isOpen_ball (mem_ball_self hr)
    exact Set.disjoint_left.1 h.dis h1 h2
  have hlim := Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure h.cont h.zero h.nonneg hxc
  have := FiniteEndpoint.neBot_nhdsWithin_H (Complex.ofReal_im x)
  obtain ⟨a, ha1, ha2⟩ := ((hlim.eventually (ball_mem_nhds (0 : ℝ) (half_pos Real.pi_pos))).and
    (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)) self_mem_nhdsWithin : J ∈ 𝓝[QuantumZipper.H] (x : ℂ))).exists
  have h1 := band hJc (g := fun y => (logDerivFwd W s y).im) (fun y hy => (Complex.continuous_im.continuousAt.comp
    (continuousAt_logDerivFwd h.cont h.nonneg (hJa y hy))).continuousWithinAt) hcos ha2
    (by simpa [mem_ball, dist_eq_norm] using ha1) z ⟨hz, hzi⟩
  have h2 := arg_small hθ1 (hq z ⟨hz, hzi⟩)
  have h3 := abs_lt.1 h1
  have hpi := Real.pi_pos
  rwa [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.arg_real_mul _ (inv_pos.2 hf.pos), ← Complex.log_im,
    Complex.log_exp (by linarith) (by linarith)] at h2

end IGBlueprint.Lib.N11_1Rep
