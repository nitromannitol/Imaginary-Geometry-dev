import IGBlueprint.Lib.N72_7FinAbfMap
import IGBlueprint.Lib.N72_4FinHgt

/-!
# Node 72.7, `AbtField`: the zero boundary part in the chart of the arc

`me`: the coordinate `mu` of the half disc, continued to the disc `|z| < 1/2`. `zero_ph`: a field of the disc with the boundary value zero in both charts has the
height zero at each real point `|t| < 1/2` of the chart `ph`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin
open IGBlueprint.Lib.N72_7Fin.Abf
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt hb)
open IGBlueprint.Lib.N46_1Noise (inAtlas)
open IGBlueprint.Lib.N72_4Fin (crc)

/-- The root. -/
def rt (z : ℂ) : ℂ := Complex.exp (Complex.log (1 - 4 * z ^ 2) / 2)

/-- The coordinate, continued. -/
def me (z : ℂ) : ℂ := 2 * z / (1 + rt z)

variable {z : ℂ} {x y ρ : ℝ}

theorem me_slit (h : ‖z‖ < 1/2) : 1 - 4 * z ^ 2 ∈ Complex.slitPlane := by
  have h1 : ‖4 * z ^ 2‖ < 1 := by rw [norm_mul, norm_pow]; norm_num; nlinarith [norm_nonneg z]
  have h2 := abs_lt.1 ((Complex.abs_re_le_norm (4 * z ^ 2)).trans_lt h1)
  exact Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith)

theorem rt_sq (h : ‖z‖ < 1/2) : rt z ^ 2 = 1 - 4 * z ^ 2 := by
  unfold rt
  rw [← Complex.exp_nat_mul]
  rw [show ((2:ℕ):ℂ) * (Complex.log (1 - 4 * z ^ 2) / 2) = Complex.log (1 - 4 * z ^ 2) by push_cast; ring]
  exact Complex.exp_log (Complex.slitPlane_ne_zero (me_slit h))

theorem rt_re (h : ‖z‖ < 1/2) : 0 < (rt z).re := by
  unfold rt
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) ?_
  have h1 : (Complex.log (1 - 4 * z ^ 2) / 2).im = (1 - 4 * z ^ 2).arg / 2 := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im, Complex.log_im]
  rw [h1]
  have h2 := Complex.neg_pi_lt_arg (1 - 4 * z ^ 2)
  have h4 := lt_of_le_of_ne (Complex.arg_le_pi (1 - 4 * z ^ 2)) (Complex.mem_slitPlane_iff_arg.1 (me_slit h)).1
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem rt_den (h : ‖z‖ < 1/2) : 1 < ‖1 + rt z‖ := by
  have h1 := Complex.re_le_norm (1 + rt z)
  rw [Complex.add_re, Complex.one_re] at h1
  linarith [rt_re h]

theorem den_ne (h : ‖z‖ < 1/2) : 1 + rt z ≠ 0 := norm_pos_iff.1 (one_pos.trans (rt_den h))

theorem me_lt (h : ‖z‖ < 1/2) : ‖me z‖ < 1 := by
  unfold me
  rw [norm_div, norm_mul, div_lt_one (one_pos.trans (rt_den h))]
  have := rt_den h
  norm_num
  linarith

theorem me_den (h : ‖z‖ < 1/2) : 1 + me z ^ 2 = 2 / (1 + rt z) := by
  have h1 := den_ne h
  have h2 := rt_sq h
  unfold me
  field_simp
  linear_combination h2

theorem me_eq (h : ‖z‖ < 1/2) : me z / (1 + me z ^ 2) = z := by
  have h1 := den_ne h
  rw [me_den h]
  unfold me
  field_simp

theorem me_ne (h : ‖z‖ < 1/2) : 1 + me z ^ 2 ≠ 0 := by
  rw [me_den h]; exact div_ne_zero two_ne_zero (den_ne h)

theorem me_im (h : ‖z‖ < 1/2) : ∃ c > 0, z.im = c * (me z).im := by
  have h1 := sE_im (me z)
  rw [sE_eq, me_eq h] at h1
  refine ⟨_, mul_pos (one_div_pos.2 (Complex.normSq_pos.2 (me_ne h))) ?_, h1⟩
  nlinarith [norm_nonneg (me z), me_lt h]

theorem me_diff (h : ‖z‖ < 1/2) : DifferentiableAt ℂ me z := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - 4 * z ^ 2) z := by fun_prop
  have h2 : DifferentiableAt ℂ rt z := ((h1.clog (me_slit h)).div_const 2).cexp
  exact ((differentiableAt_id.const_mul (2:ℂ))).div ((differentiableAt_const _).add h2) (den_ne h)

theorem me_mu (hz : 0 ≤ z.im) (h : ‖z‖ < 1/2) : me z = mu z := by
  obtain ⟨h1, h2⟩ := mu_sE hz
  have h3 := mu_lt hz h
  have h4 := me_lt h
  rw [sE_eq] at h1
  have h5 := (me_eq h).trans h1.symm
  rw [div_eq_div_iff (me_ne h) h2] at h5
  have h6 : (me z - mu z) * (1 - me z * mu z) = 0 := by linear_combination h5
  refine sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right fun h7 => ?_)
  have h8 : ‖me z * mu z‖ = 1 := by rw [← sub_eq_zero.1 h7, norm_one]
  rw [norm_mul] at h8
  nlinarith [norm_nonneg (me z), norm_nonneg (mu z)]

theorem me_deriv {t : ℝ} (h : |t| < 1/2) : 0 < (deriv me t).re := by
  have hn : ‖(t:ℂ)‖ < 1/2 := by rwa [Complex.norm_real]
  have hd := (me_diff hn).hasDerivAt
  set m := me t with hm
  have h5 : HasDerivAt (fun m : ℂ => 1 + m ^ 2) (2 * m) m := by simpa using ((hasDerivAt_id m).pow 2).const_add 1
  have h4 : HasDerivAt (fun m : ℂ => m / (1 + m ^ 2)) ((1 * (1 + m ^ 2) - m * (2 * m)) / (1 + m ^ 2) ^ 2) m :=
    (hasDerivAt_id m).div h5 (me_ne hn)
  have h6 := h4.comp (t:ℂ) hd
  have h7 : (fun m : ℂ => m / (1 + m ^ 2)) ∘ me =ᶠ[𝓝 (t:ℂ)] id := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hn] with v hv
    exact me_eq hv
  have h8 := h6.unique ((hasDerivAt_id (t:ℂ)).congr_of_eventuallyEq h7)
  obtain ⟨c, hc, h9⟩ := me_im hn
  have h10 : m.im = 0 := by
    rw [Complex.ofReal_im] at h9; exact (mul_eq_zero.1 h9.symm).resolve_left hc.ne'
  have h11 : m = (m.re : ℂ) := Complex.ext rfl (by simp [h10])
  have h12 := abs_lt.1 ((Complex.abs_re_le_norm m).trans_lt (me_lt hn))
  have h13 : 0 < 1 - m.re ^ 2 := by nlinarith
  have h14 : ((1 * (1 + m ^ 2) - m * (2 * m)) / (1 + m ^ 2) ^ 2) = (((1 - m.re ^ 2) / (1 + m.re ^ 2) ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [← h11]; congr 1; ring
  rw [h14] at h8
  have h15 := congrArg Complex.re h8
  rw [Complex.re_ofReal_mul, Complex.one_re] at h15
  have h16 : 0 < (1 - m.re ^ 2) / (1 + m.re ^ 2) ^ 2 := by positivity
  by_contra! h17
  nlinarith

/-- **The zero boundary part in the chart.** -/
theorem zero_ph {g : DiskField} (hg : ∀ i, boundaryValue (inAtlas i g) univ 0) (hρ : 0 < ρ) {t : ℝ} (ht : |t| < 1/2) :
    RdAt g (ph y ρ) (fun _ => 0) t 0 := by
  set c : ℝ := ρ / fullTurn with hc
  have hF : 0 < fullTurn := by unfold fullTurn; positivity
  have hc0 : 0 < c := div_pos hρ hF
  set κ : ℂ → ℂ := fun z => (c : ℂ) * me z with hκ
  set R : ℝ := 1/2 - |t| with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  have hb1 : ∀ z ∈ ball (t : ℂ) R, ‖z‖ < 1/2 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - t) + t‖ := by congr 1; ring
      _ ≤ ‖z - t‖ + ‖(t:ℂ)‖ := norm_add_le _ _
      _ < 1/2 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have him : ∀ z, (κ z).im = c * (me z).im := fun z => Complex.im_ofReal_mul _ _
  have htn : ‖(t:ℂ)‖ < 1/2 := by rwa [Complex.norm_real]
  have hre : ∀ x : ℝ, (x:ℂ) ∈ ball (t : ℂ) R → (κ x).im = 0 := fun x hx => by
    obtain ⟨e, he, h1⟩ := me_im (hb1 _ hx)
    rw [Complex.ofReal_im] at h1
    rw [him, (mul_eq_zero.1 h1.symm).resolve_left he.ne', mul_zero]
  have ht0 : (t : ℂ) ∈ ball (t : ℂ) R := mem_ball_self hR0
  have h1 := N72_4Fin.zero_crc hg y (κ t).re
  have h2 := h1.germ (κ := κ) (x := t) (R := R) (c := 0) (γ := fun _ => 0) hR0
    ⟨fun z hz => ((me_diff (hb1 z hz)).const_mul _).differentiableWithinAt, hre⟩
    (fun z hz => by
      obtain ⟨e, he, h3⟩ := me_im (hb1 z hz.1)
      have h4 : 0 < z.im := hz.2
      rw [h3] at h4
      rw [him]; exact mul_pos hc0 (pos_of_mul_pos_right h4 he.le))
    (fun z hz hz0 => by
      obtain ⟨e, he, h3⟩ := me_im (hb1 z hz)
      rw [h3] at hz0
      rw [him]; exact mul_neg_of_pos_of_neg hc0 (by by_contra! h5; exact absurd hz0 (not_lt.2 (mul_nonneg he.le h5))))
    (by
      rw [hκ, deriv_const_mul _ (me_diff htn), Complex.re_ofReal_mul]
      exact mul_pos hc0 (me_deriv ht))
    (Complex.ext (by simp) (by rw [hre t ht0, Complex.ofReal_im])) continuousOn_const (fun _ _ => rfl)
  rw [add_zero] at h2
  refine h2.congr hR0 (fun z hz => ?_) fun z _ => by simp
  show ph y ρ z = crc y ((c:ℂ) * me z)
  unfold ph crc
  rw [me_mu (le_of_lt (show 0 < z.im from hz.2)) (hb1 z hz.1)]
  have : (fullTurn : ℂ) * (c * mu z) = ρ * mu z := by
    rw [← mul_assoc, ← Complex.ofReal_mul, hc, mul_div_cancel₀ _ hF.ne']
  rw [this]

end IGBlueprint.Lib.N72_7Fin.Abt
