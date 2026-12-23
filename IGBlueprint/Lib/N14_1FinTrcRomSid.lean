import IGBlueprint.Lib.N14_1FinTrcRomOut

/-!
# Node 14.1, room at a tip: angles measured from one of the two rays

`hz σ h φ` is the point of the level `h` with the angle `φ` from the ray of the side `σ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd

/-- The identity for the right side, the reflection for the left side. -/
def mir (σ : Side) (z : ℂ) : ℂ := σ.select (-conj z) z

/-- The point of the level `h` with the angle `φ` from the ray of the side `σ`. -/
def hz (σ : Side) (h φ : ℝ) : ℂ := mir σ (Complex.exp ⟨h, φ⟩)

variable {σ : Side} {h φ : ℝ} {z : ℂ}

theorem mir_mir : mir σ (mir σ z) = z := by cases σ <;> simp [mir, Side.select]

theorem mir_cont : Continuous (mir σ) := by
  cases σ
  · show Continuous fun z => -conj z; exact Complex.continuous_conj.neg
  · exact continuous_id

theorem mir_norm : ‖mir σ z‖ = ‖z‖ := by cases σ <;> simp [mir, Side.select]

theorem mir_im : (mir σ z).im = z.im := by cases σ <;> simp [mir, Side.select]

theorem mir_re : (mir σ z).re = σ.sign * z.re := by cases σ <;> simp [mir, Side.select, Side.sign]

theorem hz_norm : ‖hz σ h φ‖ = Real.exp h := by rw [hz, mir_norm, Complex.norm_exp]

theorem hz_ne : hz σ h φ ≠ 0 := by rw [← norm_pos_iff, hz_norm]; exact Real.exp_pos _

theorem hz_im : (hz σ h φ).im = Real.exp h * Real.sin φ := by rw [hz, mir_im, Complex.exp_im]

theorem hz_re : (hz σ h φ).re = σ.sign * (Real.exp h * Real.cos φ) := by rw [hz, mir_re, Complex.exp_re]

theorem hz_low (b : ℝ) : low b (pt (hz σ h φ)) ↔ h < b := by
  have h1 : pt (hz σ h φ) = logPoint (Complex.log (hz σ h φ)) := by unfold logPoint; rw [Complex.exp_log hz_ne]
  rw [h1, N14_1FinOvl.low_log, Complex.log_re, hz_norm, Real.log_exp]

theorem hz_half (h0 : 0 < φ) (h1 : φ < π) : pt (hz σ h φ) ∈ half := N17_2Chart.mem_half.2 (by
  rw [hz_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h0 h1))

theorem hz_closed (h0 : 0 ≤ φ) (h1 : φ ≤ π) : pt (hz σ h φ) ∈ closure half := closed_pt (by
  rw [hz_im]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1))

theorem hz_wall : pt (hz σ h 0) = realPt (σ.sign * Real.exp h) := congrArg pt (Complex.ext (by rw [hz_re, Real.cos_zero, mul_one, Complex.ofReal_re]) (by rw [hz_im, Real.sin_zero, mul_zero, Complex.ofReal_im]))

theorem hz_ray : pt (hz σ h 0) ∈ σ.physicalRay := by
  rw [hz_wall]
  refine ⟨_, ?_, rfl⟩
  show 0 < σ.sign * (σ.sign * Real.exp h)
  have := Real.exp_pos h
  cases σ <;> simp only [Side.sign] <;> linarith

/-- Off the wall. -/
theorem hz_not_ray (h0 : 0 < φ) (h1 : φ ≤ π) : pt (hz σ h φ) ∉ σ.physicalRay := by
  rintro ⟨x, hx, e⟩
  have e' : (x : ℂ) = hz σ h φ := OnePoint.coe_injective e
  rcases h1.eq_or_lt with rfl | h2
  · have h3 := congrArg Complex.re e'
    rw [hz_re, Real.cos_pi, Complex.ofReal_re] at h3
    have h4 : 0 < σ.sign * x := hx
    have := Real.exp_pos h
    cases σ <;> simp only [Side.sign] at h3 h4 <;> linarith
  · have h3 := congrArg Complex.im e'
    rw [hz_im, Complex.ofReal_im] at h3
    exact (mul_pos (Real.exp_pos h) (Real.sin_pos_of_pos_of_lt_pi h0 h2)).ne h3

theorem hz_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous fun t => hz σ (f t) (g t) := by
  refine mir_cont.comp (Complex.continuous_exp.comp ?_)
  simp only [Complex.mk_eq_add_mul_I]; fun_prop

/-- The coordinates of a point. -/
theorem hz_of (hz0 : z ≠ 0) : z = hz σ (Complex.log (mir σ z)).re (Complex.log (mir σ z)).im := by
  unfold hz
  rw [Complex.eta, Complex.exp_log (by rw [← norm_pos_iff, mir_norm]; exact norm_pos_iff.2 hz0), mir_mir]

theorem hz_log (h0 : -π < φ) (h1 : φ ≤ π) : Complex.log (mir σ (hz σ h φ)) = ⟨h, φ⟩ := by
  unfold hz; rw [mir_mir, Complex.log_exp h0 h1]

theorem log_im_nonneg (h : 0 ≤ z.im) : 0 ≤ (Complex.log (mir σ z)).im := by
  rw [Complex.log_im, Complex.arg_nonneg_iff, mir_im]; exact h

theorem log_im_pos (h : 0 < z.im) : 0 < (Complex.log (mir σ z)).im ∧ (Complex.log (mir σ z)).im < π := by
  rw [Complex.log_im]
  have h1 : 0 < (mir σ z).im := by rw [mir_im]; exact h
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun e => h1.ne' (Complex.arg_eq_zero_iff.1 e.symm).2,
    lt_of_le_of_ne (Complex.arg_le_pi _) fun e => h1.ne' (Complex.arg_eq_pi_iff.1 e).2⟩

/-- An open set around the slab next to the wall. -/
def Uw (σ : Side) (h₃ φ₁ : ℝ) : Set ℂ := {z | mir σ z ∈ Complex.slitPlane ∧ |(Complex.log (mir σ z)).re - h₃| < 1 ∧ (Complex.log (mir σ z)).im < φ₁}

theorem Uw_open (h₃ φ₁ : ℝ) : IsOpen (Uw σ h₃ φ₁) := by
  have h1 : ContinuousOn (fun z => Complex.log (mir σ z)) (mir σ ⁻¹' Complex.slitPlane) := fun z hz =>
    (continuousAt_clog hz).comp_continuousWithinAt mir_cont.continuousWithinAt
  have h2 : IsOpen {w : ℂ | |w.re - h₃| < 1 ∧ w.im < φ₁} :=
    (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter (isOpen_lt Complex.continuous_im continuous_const)
  exact h1.isOpen_inter_preimage (Complex.isOpen_slitPlane.preimage mir_cont) h2

theorem hz_slit (h0 : -π < φ) (h1 : φ < π) : mir σ (hz σ h φ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg, ← Complex.log_im, hz_log h0 h1.le]
  exact ⟨h1.ne, by rw [← norm_pos_iff, mir_norm]; exact norm_pos_iff.2 hz_ne⟩

theorem hz_Uw {h₃ φ₁ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < φ₁) (h2 : φ₁ < π) (h3 : |h - h₃| < 1) : hz σ h φ ∈ Uw σ h₃ φ₁ := by
  have := Real.pi_pos
  refine ⟨hz_slit (by linarith) (by linarith), ?_⟩
  rw [hz_log (by linarith) (by linarith)]; exact ⟨h3, h1⟩

theorem Uw_spec {h₃ φ₁ : ℝ} (hU : z ∈ Uw σ h₃ φ₁) (hi : 0 ≤ z.im) : ∃ h φ, |h - h₃| < 1 ∧ 0 ≤ φ ∧ φ < φ₁ ∧ (0 < z.im → 0 < φ) ∧ z = hz σ h φ := by
  have h0 : z ≠ 0 := fun e => by
    have := Complex.slitPlane_ne_zero hU.1
    rw [← norm_pos_iff, mir_norm, e, norm_zero] at this; exact lt_irrefl _ this
  exact ⟨_, _, hU.2.1, log_im_nonneg hi, hU.2.2, fun h => (log_im_pos h).1, hz_of h0⟩

/-- An open set around the slab on the other side. -/
def Uc (σ : Side) (h₃ : ℝ) : Set ℂ := {z | -mir σ z ∈ Complex.slitPlane ∧ |Real.log ‖z‖ - h₃| < 1}

theorem Uc_open (h₃ : ℝ) : IsOpen (Uc σ h₃) := by
  have h1 : ContinuousOn (fun z : ℂ => Real.log ‖z‖) ((fun z => -mir σ z) ⁻¹' Complex.slitPlane) := fun z hz => by
    have h0 : z ≠ 0 := fun e => by
      have h2 := Complex.slitPlane_ne_zero (show -mir σ z ∈ Complex.slitPlane from hz)
      rw [← norm_pos_iff, norm_neg, mir_norm, e, norm_zero] at h2; exact lt_irrefl _ h2
    exact (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 h0)).continuousWithinAt
  exact h1.isOpen_inter_preimage (Complex.isOpen_slitPlane.preimage mir_cont.neg) (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const)

theorem hz_Uc {h₃ : ℝ} (h0 : 0 < φ) (h1 : φ ≤ π) (h3 : |h - h₃| < 1) : hz σ h φ ∈ Uc σ h₃ := by
  refine ⟨?_, by rwa [hz_norm, Real.log_exp]⟩
  unfold hz
  rw [mir_mir, Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, Complex.exp_re, Complex.exp_im]
  rcases h1.eq_or_lt with rfl | h2
  · left; simp [Real.exp_pos]
  · right; exact neg_ne_zero.2 (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h0 h2)).ne'

theorem Uc_not_ray {h₃ : ℝ} (hU : z ∈ Uc σ h₃) : pt z ∉ σ.physicalRay := by
  rintro ⟨x, hx, e⟩
  have e' : (x : ℂ) = z := OnePoint.coe_injective e
  have h1 := Complex.mem_slitPlane_iff.1 hU.1
  have h4 : 0 < σ.sign * x := hx
  rw [Complex.neg_re, Complex.neg_im, mir_re, mir_im, ← e', Complex.ofReal_re, Complex.ofReal_im] at h1
  rcases h1 with h | h
  · linarith
  · simp at h

/-- The levels in the two open sets. -/
theorem Uw_level {h₃ φ₁ : ℝ} (hU : z ∈ Uw σ h₃ φ₁) : |Real.log ‖z‖ - h₃| < 1 := by
  have := hU.2.1; rwa [Complex.log_re, mir_norm] at this

theorem low_norm {b : ℝ} (h0 : z ≠ 0) (h : Real.log ‖z‖ < b) : low b (pt z) := by
  rw [hz_of (σ := .right) h0, hz_low, Complex.log_re, mir_norm]; exact h

end IGBlueprint.Lib.N14_1FinTrcRom
