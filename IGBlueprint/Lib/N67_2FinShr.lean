import IGBlueprint.Lib.N67_2FinTim
import IGBlueprint.Lib.N74_1Access

/-!
# Node 67.2: the shores in the cover

`sh u θ` is the real point of the half-plane at the angle `θ` of the circle. It increases on `(0, 2π)` from `-∞` to `∞`, with the value `0` at
`2 arg u`. The point `wp α` of the cover, `α` real, lies over the angle `2 arg u + α`, and its lap is `α/2π`.
`sh_in`: if `α` is in the lap next to the root on the side of its image, then the angle is in `(0, 2π)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (toH toD toH_toD toD_toH norm_toD_frontier)
open IGBlueprint.Lib.N51_1Fin.Tre (toH_inj)
open IGBlueprint.Lib.N57_2Fin (wp cover_wp)

variable {u : ℂ} {θ θ' α : ℝ} {s : Side}

/-- The real point at the angle `θ`. -/
def sh (u : ℂ) (θ : ℝ) : ℝ := u.re - u.im * (Real.cos (θ / 2) / Real.sin (θ / 2))

theorem sin_pos_of (h : θ ∈ Ioo 0 (2 * π)) : 0 < Real.sin (θ / 2) := Real.sin_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩

theorem toH_cis (h : θ ∈ Ioo 0 (2 * π)) : toH u (cis θ) = realPt (sh u θ) := by
  have hs := sin_pos_of h
  have hsc : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have e1 : cis θ = (Real.cos (θ / 2) + Real.sin (θ / 2) * Complex.I) ^ 2 := by
    unfold cis
    rw [show ((θ : ℝ) : ℂ) * Complex.I = ((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have e2 : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  set C : ℂ := (Real.cos (θ / 2) : ℂ)
  set S : ℂ := (Real.sin (θ / 2) : ℂ)
  have e3 : 1 - cis θ = -2 * Complex.I * S * (C + S * Complex.I) := by
    rw [e1, ← e2]; linear_combination (S ^ 2) * Complex.I_sq
  have hne : C + S * Complex.I ≠ 0 := fun h0 => by
    have : cis θ = 0 := by rw [e1, h0]; ring
    exact Complex.exp_ne_zero _ this
  have h1 : 1 - cis θ ≠ 0 := by
    rw [e3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsc) hne
  have h2 : cis θ ≠ 1 := fun h => h1 (by rw [h, sub_self])
  show diskToHalf u (pt (cis θ)) = _
  rw [N33_1Fin.diskToHalf_pt h2]
  refine congrArg pt ?_
  unfold N33_1Fin.dh sh
  rw [div_eq_iff h1]
  have hu : u = u.re + u.im * Complex.I := (Complex.re_add_im u).symm
  have hu' : star u = u.re - u.im * Complex.I := by
    apply Complex.ext <;> simp
  have e4 : ((u.re - u.im * (Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) * S = u.re * S - u.im * C := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
    show (u.re - u.im * (C / S)) * S = _
    field_simp
  have e5 : ((u.re - u.im * (Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) * (-2 * Complex.I * S * (C + S * Complex.I)) =
      -2 * Complex.I * (C + S * Complex.I) * (u.re * S - u.im * C) := by rw [← e4]; ring
  rw [hu', e3, e5, e1]
  generalize hx : (u.re : ℂ) = x at hu ⊢
  generalize hy : (u.im : ℂ) = y at hu ⊢
  rw [hu]
  linear_combination (-(x + y * Complex.I)) * e2 + (x * S ^ 2 + y * S ^ 2 * Complex.I) * Complex.I_sq

variable (hu : u ∈ H)
include hu

theorem sh_mono : StrictMonoOn (sh u) (Ioo 0 (2 * π)) := by
  intro a ha b hb hab
  have h1 := sin_pos_of ha
  have h2 := sin_pos_of hb
  have h3 : 0 < Real.sin (b / 2 - a / 2) := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [ha.1, hb.2, Real.pi_pos]⟩
  rw [Real.sin_sub] at h3
  have h4 : Real.cos (b / 2) / Real.sin (b / 2) < Real.cos (a / 2) / Real.sin (a / 2) := by
    rw [div_lt_div_iff₀ h2 h1]; linarith
  have h5 : (0 : ℝ) < u.im := hu
  unfold sh
  linarith [mul_lt_mul_of_pos_left h4 h5]

theorem cis_two_arg : toH u (cis (2 * u.arg)) = pt 0 := by
  have h1 : cis (2 * u.arg) = toD u (pt 0) := by
    have h2 := (N57_2Fin.cover_wp u 0).symm
    have h3 := N56_9Fin.coverIn_pole hu
    have h4 : coverIn u pole = diskToHalf u (pt (cis (2 * u.arg))) := by
      show diskToHalf u (coverDisk u pole) = _
      rw [show pole = wp 0 from by unfold N57_2Fin.wp; exact N59_2Fin.exchange_zero.symm, cover_wp]; simp
    rw [h3] at h4
    have h5 : toH u (cis (2 * u.arg)) = pt 0 := h4.symm
    rw [← h5, toD_toH hu (N41_1Fin.norm_cis _).le]
  rw [h1, toH_toD hu (by rw [← N7_3Fin.realPt_zero]; exact N9_8.realPt_mem_closure_half 0)]

theorem sh_zero : sh u (2 * u.arg) = 0 := by
  have h1 := toH_cis (u := u) (two_arg hu)
  rw [cis_two_arg hu, ← N7_3Fin.realPt_zero] at h1
  exact (Complex.ofReal_injective (OnePoint.coe_injective h1)).symm

theorem sh_surj (v : ℝ) : ∃ θ ∈ Ioo 0 (2 * π), sh u θ = v := by
  have h1 := norm_toD_frontier hu (N47_2Fin.realPt_front v)
  have h2 : toD u (realPt v) ≠ cis 0 := fun h => by
    have h3 := congrArg (toH u) h
    rw [toH_toD hu (N9_8.realPt_mem_closure_half v), show cis 0 = 1 by simp [cis], toH_one] at h3
    exact OnePoint.coe_ne_infty _ h3
  obtain ⟨θ, h3, h4⟩ := N74_1Access.exists_cis_Ioo' 0 h1 h2
  rw [zero_add] at h3
  refine ⟨θ, h3, ?_⟩
  have h5 := toH_cis (u := u) h3
  rw [h4, toH_toD hu (N9_8.realPt_mem_closure_half v)] at h5
  exact (Complex.ofReal_injective (OnePoint.coe_injective h5)).symm

omit hu in
theorem cover_real (u : ℂ) (α : ℝ) : coverIn u (wp α) = toH u (cis (2 * u.arg + α)) := by
  show diskToHalf u (coverDisk u (wp α)) = diskToHalf u (pt _)
  rw [cover_wp]
  congr 2
  unfold cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

omit hu in
theorem lap_wp (α : ℝ) : lapOf (wp α) = α / (2 * π) := by
  unfold lapOf coverLap N57_2Fin.wp fullTurn
  rcases eq_or_ne α 0 with rfl | h
  · rw [Complex.ofReal_zero, N59_2Fin.exchange_zero]; show -1 / (2 * π * (0 : ℂ).re) = _; simp
  · rw [N59_2Fin.exchange_of_ne (Complex.ofReal_ne_zero.2 h)]
    show -1 / (2 * π * (-(α : ℂ)⁻¹).re) = _
    rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_re]
    field_simp

/-- **A point of the lap next to the root, on the side of its image**, lies over an angle of `(0, 2π)`. -/
theorem sh_in {σ : Side} {x : ℝ} (hα : σ.sign * α ∈ Ioo 0 (2 * π)) (hx : 0 < σ.sign * x) (e : toH u (cis (2 * u.arg + α)) = realPt x) :
    2 * u.arg + α ∈ Ioo 0 (2 * π) ∧ sh u (2 * u.arg + α) = x := by
  have h1 := two_arg hu
  have hper : ∀ θ : ℝ, cis (θ + 2 * π) = cis θ := fun θ => by
    unfold cis; rw [Complex.ofReal_add, add_mul, Complex.exp_add, show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  have h0 : ∀ θ, toH u (cis θ) = realPt x → cis θ ≠ 1 := fun θ h h' => by rw [h', toH_one] at h; exact OnePoint.coe_ne_infty _ h.symm
  have key : 2 * u.arg + α ∈ Ioo 0 (2 * π) := by
    cases σ
    · simp only [Side.sign] at hα hx
      refine ⟨?_, by linarith [hα.1, h1.2]⟩
      by_contra! h2
      have h3 : 2 * u.arg + α + 2 * π ≠ 2 * π := fun h => h0 _ e (by rw [show 2 * u.arg + α = 0 by linarith]; simp [cis])
      have h4 : 2 * u.arg + α + 2 * π ∈ Ioo 0 (2 * π) := ⟨by linarith [hα.2, h1.1], lt_of_le_of_ne (by linarith) h3⟩
      rw [← hper, toH_cis h4] at e
      have h5 := sh_mono hu h1 h4 (by linarith [hα.2])
      rw [sh_zero hu, Complex.ofReal_injective (OnePoint.coe_injective e)] at h5
      linarith
    · simp only [Side.sign] at hα hx
      refine ⟨by linarith [hα.1, h1.1], ?_⟩
      by_contra! h2
      have h3 : 2 * u.arg + α - 2 * π ≠ 0 := fun h => h0 _ e (by rw [show 2 * u.arg + α = 0 + 2 * π by linarith, hper]; simp [cis])
      have h4 : 2 * u.arg + α - 2 * π ∈ Ioo 0 (2 * π) := ⟨lt_of_le_of_ne (by linarith) (Ne.symm h3), by linarith [hα.2, h1.2]⟩
      rw [show 2 * u.arg + α = 2 * u.arg + α - 2 * π + 2 * π by ring, hper, toH_cis h4] at e
      have h5 := sh_mono hu h4 h1 (by linarith [hα.2])
      rw [sh_zero hu, Complex.ofReal_injective (OnePoint.coe_injective e)] at h5
      linarith
  exact ⟨key, Complex.ofReal_injective (OnePoint.coe_injective ((toH_cis key).symm.trans e))⟩

end IGBlueprint.Lib.N67_2Fin
