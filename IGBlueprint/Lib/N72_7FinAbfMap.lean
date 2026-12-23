import IGBlueprint.Lib.N72_5FinJou
import IGBlueprint.Lib.N72_4FinGeo
import IGBlueprint.Lib.N72_4FinPexGeo

/-!
# Node 72.7, `AbvField`: the chart of a small half disc at the circle

`mu z = mE z`, a point of the closed unit half disc. `ph y ρ z = exp (i (y + ρ mu z))`: the half-plane as a half disc about the point `y` of the circle.
`ta y ρ`: the argument of its derivative. `ph_bank`: `ph` is a bank chart of the disc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Abf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin

/-- The coordinate of the half disc. -/
def mu (z : ℂ) : ℂ := mE (pt z)

variable {z : ℂ} {y ρ : ℝ}

theorem mu_mem (hz : 0 ≤ z.im) : 0 ≤ (mu z).im ∧ ‖mu z‖ ≤ 1 := mE_mem (N4_5.pt_mem_closure_half hz)

theorem mu_sE (hz : 0 ≤ z.im) : sE (mu z) = z ∧ 1 + mu z ^ 2 ≠ 0 := by
  have h1 := kE_mE (N4_5.pt_mem_closure_half hz)
  have h2 := mu_mem hz
  unfold kE at h1
  split_ifs at h1 with h3
  · exact (OnePoint.coe_ne_infty _ h1.symm).elim
  exact ⟨OnePoint.coe_injective h1, fun h => h3 ((den_zero h2.1).1 h)⟩

theorem mu_cont : ContinuousOn mu {z | 0 ≤ z.im} :=
  mE_cont.comp OnePoint.continuous_coe.continuousOn fun _ hz => N4_5.pt_mem_closure_half hz

/-- Near the centre the coordinate is off the unit circle. -/
theorem mu_lt (hz : 0 ≤ z.im) (h : ‖z‖ < 1/2) : ‖mu z‖ < 1 := by
  obtain ⟨h1, h2⟩ := mu_sE hz
  refine lt_of_le_of_ne (mu_mem hz).2 fun h3 => ?_
  rw [sE_eq, div_eq_iff h2] at h1
  have h4 := congrArg norm h1
  have h5 : ‖1 + mu z ^ 2‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, norm_pow, h3]; norm_num)
  rw [h3, norm_mul] at h4
  nlinarith [norm_nonneg z]

theorem mu_real {t : ℝ} (h : |t| < 1/2) : (mu t).im = 0 ∧ |(mu t).re| < 1 := by
  have h0 : (0:ℝ) ≤ (t : ℂ).im := by simp
  have h1 := mu_lt h0 (by rwa [Complex.norm_real])
  obtain ⟨h2, h3⟩ := mu_sE h0
  have h4 := sE_im (mu t)
  rw [h2, Complex.ofReal_im] at h4
  refine ⟨?_, (Complex.abs_re_le_norm _).trans_lt h1⟩
  have h5 : 0 < 1 / Complex.normSq (1 + mu t ^ 2) := one_div_pos.2 (Complex.normSq_pos.2 h3)
  have h6 : 0 < 1 - ‖mu t‖ ^ 2 := by nlinarith [norm_nonneg (mu t)]
  exact (mul_eq_zero.1 h4.symm).resolve_left (mul_pos h5 h6).ne'

/-! ### The chart -/

/-- The chart. -/
def ph (y ρ : ℝ) (z : ℂ) : ℂ := Complex.exp (Complex.I * ((y : ℂ) + ρ * mu z))

/-- The argument of its derivative. -/
def ta (y ρ : ℝ) (z : ℂ) : ℝ := π / 2 + (y + ρ * (mu z).re) + (2 * (1 + mu z ^ 2).arg - (1 - mu z ^ 2).arg)

theorem ph_norm (z : ℂ) : ‖ph y ρ z‖ = Real.exp (-(ρ * (mu z).im)) := by
  unfold ph; rw [Complex.norm_exp]; congr 1; simp

theorem ph_ne (z : ℂ) : ph y ρ z ≠ 0 := Complex.exp_ne_zero _

theorem ph_D (hρ : 0 < ρ) (hz : 0 < z.im) : ph y ρ z ∈ D := by
  refine mem_ball_zero_iff.2 ?_
  rw [ph_norm, Real.exp_lt_one_iff]
  have := mul_pos hρ (mE_open hz).1
  show -(ρ * (mE (pt z)).im) < 0
  linarith

theorem ph_cis {z : ℂ} (h : (mu z).im = 0) : ph y ρ z = cis (y + ρ * (mu z).re) := by
  have h1 : mu z = ((mu z).re : ℂ) := Complex.ext rfl (by simp [h])
  unfold ph cis
  rw [h1]; push_cast; simp only [Complex.ofReal_re]; congr 1; ring

theorem ph_cont : ContinuousOn (ph y ρ) {z | 0 ≤ z.im} :=
  (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul mu_cont))).cexp

/-- The points whose square does not meet the slits. -/
theorem sq_slit {m : ℂ} (h : ‖m‖ < 1) : 1 + m ^ 2 ∈ Complex.slitPlane ∧ 1 - m ^ 2 ∈ Complex.slitPlane := by
  have h1 : ‖m ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg m]
  have h2 := abs_lt.1 ((Complex.abs_re_le_norm (m ^ 2)).trans_lt h1)
  exact ⟨Or.inl (by rw [Complex.add_re, Complex.one_re]; linarith), Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith)⟩

theorem mu_deriv (hz : 0 < z.im) : HasDerivAt mu ((1 + mu z ^ 2) ^ 2 / (1 - mu z ^ 2)) z := by
  obtain ⟨h1, h2, h3⟩ := mE_open hz
  have h2' : ‖mu z‖ < 1 := h2
  obtain ⟨s1, s2⟩ := sq_slit h2'
  have n1 := Complex.slitPlane_ne_zero s1
  have n2 := Complex.slitPlane_ne_zero s2
  have hd : HasDerivAt mu (deriv mu z) z := (mE_diff hz).hasDerivAt
  have h4 : HasDerivAt (fun m : ℂ => m / (1 + m ^ 2)) ((1 * (1 + mu z ^ 2) - mu z * (2 * mu z)) / (1 + mu z ^ 2) ^ 2) (mu z) := by
    have h5 : HasDerivAt (fun m : ℂ => 1 + m ^ 2) (2 * mu z) (mu z) := by simpa using ((hasDerivAt_id (mu z)).pow 2).const_add 1
    exact (hasDerivAt_id (mu z)).div h5 n1
  have h6 := h4.comp z hd
  have h7 : (fun m : ℂ => m / (1 + m ^ 2)) ∘ mu =ᶠ[𝓝 z] id := by
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with v hv
    have := (mu_sE (z := v) (le_of_lt hv)).1
    rw [sE_eq] at this; exact this
  have h8 := h6.unique ((hasDerivAt_id z).congr_of_eventuallyEq h7)
  convert hd using 1
  field_simp at h8 ⊢
  linear_combination -h8

theorem ph_deriv (hz : 0 < z.im) : HasDerivAt (ph y ρ) (ph y ρ z * (Complex.I * (ρ * ((1 + mu z ^ 2) ^ 2 / (1 - mu z ^ 2))))) z :=
  ((((mu_deriv hz).const_mul (ρ : ℂ)).const_add (y : ℂ)).const_mul Complex.I).cexp

theorem ph_diff : DifferentiableOn ℂ (ph y ρ) H := fun _ hz => (ph_deriv hz).differentiableAt.differentiableWithinAt

theorem ta_at (h0 : 0 ≤ z.im) (h : ‖mu z‖ < 1) : ContinuousWithinAt (ta y ρ) {z | 0 ≤ z.im} z := by
  obtain ⟨s1, s2⟩ := sq_slit h
  have hc := mu_cont z h0
  have c1 : ContinuousWithinAt (fun z => (1 + mu z ^ 2).arg) {z | 0 ≤ z.im} z :=
    ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg s1) (continuousWithinAt_const.add (hc.pow 2))
  have c2 : ContinuousWithinAt (fun z => (1 - mu z ^ 2).arg) {z | 0 ≤ z.im} z :=
    ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg s2) (continuousWithinAt_const.sub (hc.pow 2))
  exact (continuousWithinAt_const.add (continuousWithinAt_const.add
    (continuousWithinAt_const.mul (Complex.continuous_re.continuousAt.comp_continuousWithinAt hc)))).add ((continuousWithinAt_const.mul c1).sub c2)

theorem ta_real {t : ℝ} (h : |t| < 1/2) : ta y ρ t = π / 2 + (y + ρ * (mu t).re) := by
  obtain ⟨h1, h2⟩ := mu_real h
  have e : mu t = ((mu t).re : ℂ) := Complex.ext rfl (by simp [h1])
  have h3 := abs_lt.1 h2
  have h4 : (mu t).re ^ 2 < 1 := by nlinarith
  have e1 : 1 + mu t ^ 2 = ((1 + (mu t).re ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_pow, ← e, Complex.ofReal_one]
  have e2 : 1 - mu t ^ 2 = ((1 - (mu t).re ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_pow, ← e, Complex.ofReal_one]
  unfold ta
  rw [e1, e2, Complex.arg_ofReal_of_nonneg (by positivity), Complex.arg_ofReal_of_nonneg (by linarith)]; ring

/-- `ta` is the argument of the derivative. -/
theorem ta_lift (hρ : 0 < ρ) : Lift H (ph y ρ) (ta y ρ) := by
  refine ⟨fun z hz => (ta_at (le_of_lt hz) (mE_open hz).2.1).mono fun v (hv : 0 < v.im) => le_of_lt hv, fun z hz => ?_⟩
  obtain ⟨s1, s2⟩ := sq_slit (m := mu z) (mE_open hz).2.1
  rw [(ph_deriv hz).deriv]
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have h1 := N21_2Fin.argOf_exp_im_copy (Complex.I * ((y : ℂ) + ρ * mu z) + (π / 2 * Complex.I + ((Real.log ρ : ℝ) + (2 * Complex.log (1 + mu z ^ 2) - Complex.log (1 - mu z ^ 2)))))
  have e : Complex.exp (2 * Complex.log (1 + mu z ^ 2)) = (1 + mu z ^ 2) ^ 2 := by
    rw [two_mul, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero s1)]; ring
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_sub, e, Complex.exp_log (Complex.slitPlane_ne_zero s2), ← Complex.ofReal_exp,
    Real.exp_log hρ, Complex.exp_pi_div_two_mul_I] at h1
  have e3 : (Complex.I * ((y : ℂ) + ρ * mu z) + (π / 2 * Complex.I + ((Real.log ρ : ℝ) + (2 * Complex.log (1 + mu z ^ 2) - Complex.log (1 - mu z ^ 2))))).im = ta y ρ z := by
    have e4 : (2 * Complex.log (1 + mu z ^ 2)).im = 2 * (1 + mu z ^ 2).arg := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.log_im]
    have e5 : ((π : ℂ) / 2 * Complex.I).im = π / 2 := by
      rw [show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    rw [Complex.add_im, Complex.add_im, Complex.add_im, Complex.sub_im, e4, e5, Complex.log_im, Complex.ofReal_im]
    unfold ta; simp; ring
  rwa [e3] at h1

theorem ph_inj (hρ : 0 < ρ) (hπ : ρ ≤ π) : InjOn (ph y ρ) H := by
  intro z hz z' hz' h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have e1 : (ρ : ℂ) * (mu z - mu z') = (n * (2 * π) : ℝ) := by
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    push_cast; linear_combination hn
  have h1 := congrArg norm e1
  have h2 : ‖mu z - mu z'‖ < 2 := (norm_sub_le _ _).trans_lt (by have := (mE_open hz).2.1; have := (mE_open hz').2.1; unfold mu; linarith)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ.le, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h1
  have h3 : |(n : ℝ)| < 1 := by
    by_contra! h4
    nlinarith [norm_nonneg (mu z - mu z'), Real.pi_pos]
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h5] at e1
  have h6 : mu z = mu z' := by
    have := (mul_eq_zero.1 (e1.trans (by simp))).resolve_left (Complex.ofReal_ne_zero.2 hρ.ne')
    exact sub_eq_zero.1 this
  have h7 := (mE_open hz).2.2
  rw [show mE (pt z) = mE (pt z') from h6, (mE_open hz').2.2] at h7
  exact h7.symm

/-- **The bank chart.** -/
theorem ph_bank (hρ : 0 < ρ) (hπ : ρ ≤ π) : bankChart (points dWin) (1/2) (ph y ρ) := by
  refine ⟨by norm_num, ph_diff.mono inter_subset_left, (ph_inj hρ hπ).mono inter_subset_left, fun z hz => by rw [N46_1Noise.dpts]; exact ph_D hρ hz.1,
    fun x hx L hL hLc => ?_⟩
  have hx' := abs_lt.2 hx
  have h1 : ph y ρ x ∈ Lᶜ := fun h => by
    have h2 := hL h
    rw [N46_1Noise.dpts] at h2
    have h3 : ‖ph y ρ x‖ = 1 := by rw [ph_norm, (mu_real hx').1]; simp
    exact absurd (mem_ball_zero_iff.1 h2) (by rw [h3]; exact lt_irrefl _)
  have h2 : ContinuousWithinAt (ph y ρ) (halfDisk (1/2)) x := (ph_cont x (by simp)).mono fun v hv => le_of_lt (show 0 < v.im from hv.1)
  exact h2.eventually_mem (hLc.isClosed.isOpen_compl.mem_nhds h1)

end IGBlueprint.Lib.N72_7Fin.Abf
