import IGBlueprint.Lib.N66_1FinRWnd

/-!
# Node 66.1, `ReadStep`: a chart near infinity

`Far F θ R`: the map `F` of the half-plane is conformal outside the disc of radius `R`, real on the real line, large at infinity, and the argument `θ` of its
derivative tends to `0` at the far real points. `far_lift`: the lift of the increments of `F` with the diagonal `θ`; for `w → ∞` it is
`arg F w - arg w`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin

/-- The far part of the half-plane. -/
def farH (R : ℝ) : Set ℂ := {z | z ∈ H ∧ R < ‖z‖}

structure Far (F : ℂ → ℂ) (θ : ℂ → ℝ) (R : ℝ) : Prop where
  pos : 0 < R
  cont : ContinuousOn F {z | 0 ≤ z.im ∧ R < ‖z‖}
  dif : DifferentiableOn ℂ F (farH R)
  inj : InjOn F {z | 0 ≤ z.im ∧ R < ‖z‖}
  up : MapsTo F (farH R) H
  real : ∀ x : ℝ, R < |x| → (F x).im = 0
  sgn : ∀ x : ℝ, R < |x| → 0 < x * (F x).re
  lim : Tendsto (fun z => ‖F z‖) (Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) atTop
  lift : Lift (farH R) F θ
  flat : ∀ x : ℝ, R < |x| → Tendsto θ (𝓝[H] (x : ℂ)) (𝓝 0)

theorem farH_open (R : ℝ) : IsOpen (farH R) := N59_2Fin.isOpen_uh.inter (isOpen_lt continuous_const continuous_norm)

theorem farH_mono {R R' : ℝ} (h : R ≤ R') : farH R' ⊆ farH R := fun _ hz => ⟨hz.1, h.trans_lt hz.2⟩

theorem inv_im (z : ℂ) : (-z⁻¹).im = z.im / Complex.normSq z := by rw [Complex.neg_im, Complex.inv_im]; ring

theorem inv_im_pos {z : ℂ} (hz : z ∈ H) : -z⁻¹ ∈ H := by
  have h1 : 0 < z.im := hz
  show 0 < (-z⁻¹).im
  rw [inv_im]
  exact div_pos h1 (Complex.normSq_pos.2 (by rintro rfl; simp at h1))

theorem inv_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (-z⁻¹).im := by rw [inv_im]; exact div_nonneg hz (Complex.normSq_nonneg _)

theorem inv_inv' (z : ℂ) : -(-z⁻¹)⁻¹ = z := by rw [inv_neg, neg_neg, inv_inv]

theorem inv_norm (z : ℂ) : ‖-z⁻¹‖ = ‖z‖⁻¹ := by rw [norm_neg, norm_inv]

/-- The argument of `-1/z`. -/
theorem inv_arg {z : ℂ} (hz : 0 < z.im) : (-z⁻¹).arg = π - z.arg := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 : z.arg ∈ Ioo 0 π := ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) (fun h => by
    have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith), Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')⟩
  have h2 : -z⁻¹ = ((‖z‖⁻¹ : ℝ) : ℂ) * (Real.cos (π - z.arg) + Real.sin (π - z.arg) * Complex.I) := by
    have h3 := N27_3Fin.argOf_neg (N27_1Fin.argOf_inv' (N27_3Fin.argOf_arg h0))
    conv_lhs => rw [h3.2]
    rw [norm_neg, norm_inv, cis, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    congr 3 <;> push_cast <;> ring_nf
  rw [h2]
  have h4 : 0 < ‖z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h0)
  have := Complex.arg_mul_cos_add_sin_mul_I h4 (θ := π - z.arg) ⟨by linarith [h1.2, Real.pi_pos], by linarith [h1.1]⟩
  rw [Complex.ofReal_cos, Complex.ofReal_sin]; exact this

variable {F : ℂ → ℂ} {θ : ℂ → ℝ} {R : ℝ}

/-- The map `F` in the coordinate `-1/z`. -/
def flip (F : ℂ → ℂ) (ζ : ℂ) : ℂ := if ζ = 0 then 0 else -(F (-ζ⁻¹))⁻¹

theorem flip_ne {ζ : ℂ} (h : ζ ≠ 0) : flip F ζ = -(F (-ζ⁻¹))⁻¹ := ite_eq_right h
theorem flip_zero : flip F 0 = 0 := ite_eq_left rfl
theorem flip_inv {z : ℂ} (h : z ≠ 0) : flip F (-z⁻¹) = -(F z)⁻¹ := by rw [flip_ne (neg_ne_zero.2 (inv_ne_zero h)), inv_inv']

namespace Far

variable (h : Far F θ R)
include h

theorem ne (z : ℂ) (hi : 0 ≤ z.im) (hz : R < ‖z‖) : F z ≠ 0 := fun e => by
  rcases hi.eq_or_lt with h1 | h1
  · have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h1.symm
    have h3 := h.sgn z.re (by rwa [h2, Complex.norm_real] at hz)
    rw [← h2, e] at h3; simp at h3
  · have h2 : 0 < (F z).im := h.up ⟨h1, hz⟩
    rw [e] at h2; simp at h2

theorem im_nonneg (z : ℂ) (hi : 0 ≤ z.im) (hz : R < ‖z‖) : 0 ≤ (F z).im := by
  rcases hi.eq_or_lt with h1 | h1
  · have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h1.symm
    rw [h2]; exact (h.real z.re (by rwa [h2, Complex.norm_real] at hz)).ge
  · exact le_of_lt (show 0 < (F z).im from h.up ⟨h1, hz⟩)

theorem arg_cont : ContinuousOn (fun z => (F z).arg - z.arg) {z | 0 ≤ z.im ∧ R < ‖z‖} := by
  refine (N28_2P7.continuousOn_arg_up.comp h.cont fun z hz => ⟨h.im_nonneg z hz.1 hz.2, h.ne z hz.1 hz.2⟩).sub
    (N28_2P7.continuousOn_arg_up.mono fun z hz => ⟨hz.1, norm_pos_iff.1 (h.pos.trans hz.2)⟩)

theorem arg_real {y : ℝ} (hy : R < |y|) : (F y).arg - (y : ℂ).arg = 0 := by
  have h1 := h.sgn y hy
  have h2 : F y = (((F y).re : ℝ) : ℂ) := Complex.ext rfl (by rw [h.real y hy]; rfl)
  rw [h2]
  rcases lt_or_ge y 0 with h3 | h3
  · rw [Complex.arg_ofReal_of_neg h3, Complex.arg_ofReal_of_neg (by nlinarith), sub_self]
  · rw [Complex.arg_ofReal_of_nonneg h3, Complex.arg_ofReal_of_nonneg (by nlinarith), sub_self]

theorem arg_lim {y : ℝ} (hy : R < |y|) : Tendsto (fun z => (F z).arg - z.arg) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  have h1 := h.arg_cont (y : ℂ) ⟨by simp, by rwa [Complex.norm_real]⟩
  have h2 : Tendsto (fun z => (F z).arg - z.arg) (𝓝[{z | 0 ≤ z.im ∧ R < ‖z‖}] (y : ℂ)) (𝓝 0) := by
    have h3 := h1.tendsto; rwa [h.arg_real hy] at h3
  refine h2.mono_left (nhdsWithin_le_of_mem ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds
    (show (y : ℂ) ∈ {z : ℂ | R < ‖z‖} by show R < ‖(y : ℂ)‖; rwa [Complex.norm_real]))] with z a1 a2 using ⟨le_of_lt a1, a2⟩

theorem far_of {ζ : ℂ} (h0 : ζ ≠ 0) (hi : 0 ≤ ζ.im) (hr : ‖ζ‖ < R⁻¹) : 0 ≤ (-ζ⁻¹).im ∧ R < ‖-ζ⁻¹‖ := by
  refine ⟨inv_im_nonneg hi, ?_⟩
  rw [inv_norm]; exact (lt_inv_comm₀ h.pos (norm_pos_iff.2 h0)).2 hr

theorem flip_cont : ContinuousOn (flip F) (base R⁻¹) := by
  intro ζ hζ
  by_cases h0 : ζ = 0
  · subst h0
    have h1 : Tendsto (fun ζ : ℂ => -ζ⁻¹) (𝓝[base R⁻¹ \ {0}] 0) (Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · exact tendsto_neg_cobounded.comp ((tendsto_inv₀_nhdsNE_zero (α := ℂ)).mono_left (nhdsWithin_mono _ fun z hz => hz.2))
      · filter_upwards [self_mem_nhdsWithin] with z hz using inv_im_nonneg hz.1.1
    have h2 : Tendsto (flip F) (𝓝[base R⁻¹ \ {0}] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_inv_atTop_zero.comp (h.lim.comp h1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [flip_ne hz.2, inv_norm]; rfl
    have h3 : ContinuousWithinAt (flip F) (base R⁻¹ \ {0}) 0 := by show Tendsto _ _ (𝓝 (flip F 0)); rw [flip_zero]; exact h2
    have h4 := h3.insert
    rwa [insert_sdiff_singleton, insert_eq_of_mem hζ] at h4
  · have h1 : ContinuousOn (fun ζ : ℂ => -(F (-ζ⁻¹))⁻¹) (base R⁻¹ \ {0}) := by
      refine (ContinuousOn.inv₀ (h.cont.comp (f := fun ζ : ℂ => -ζ⁻¹) (ContinuousOn.inv₀ continuousOn_id fun z hz => hz.2).neg fun z hz => ?_) fun z hz => ?_).neg
      · exact h.far_of hz.2 hz.1.1 hz.1.2
      · obtain ⟨a1, a2⟩ := h.far_of hz.2 hz.1.1 hz.1.2
        exact h.ne _ a1 a2
    have h2 : ContinuousWithinAt (flip F) (base R⁻¹ \ {0}) ζ :=
      (h1 ζ ⟨hζ, h0⟩).congr (fun z hz => flip_ne hz.2) (flip_ne h0)
    refine h2.mono_of_mem_nhdsWithin ?_
    exact inter_mem_nhdsWithin _ (isOpen_ne.mem_nhds h0)

theorem flip_inj : InjOn (flip F) (base R⁻¹) := by
  have key : ∀ ζ ∈ base R⁻¹, ζ ≠ 0 → flip F ζ ≠ 0 := fun ζ hζ h0 => by
    obtain ⟨a1, a2⟩ := h.far_of h0 hζ.1 hζ.2
    rw [flip_ne h0]; exact neg_ne_zero.2 (inv_ne_zero (h.ne _ a1 a2))
  intro ζ hζ ω hω e
  by_cases h0 : ζ = 0
  · by_contra h1
    rw [h0, flip_zero] at e
    exact key ω hω (fun h2 => h1 (by rw [h0, h2])) e.symm
  · by_cases h1 : ω = 0
    · rw [h1, flip_zero] at e; exact (key ζ hζ h0 e).elim
    · rw [flip_ne h0, flip_ne h1, neg_inj, inv_inj] at e
      have := h.inj (h.far_of h0 hζ.1 hζ.2) (h.far_of h1 hω.1 hω.2) e
      rwa [neg_inj, inv_inj] at this

theorem half_far {ζ : ℂ} (hζ : ζ ∈ halfDisk R⁻¹) : ζ ≠ 0 ∧ -ζ⁻¹ ∈ farH R := by
  have h1 : 0 < ζ.im := hζ.1
  have h0 : ζ ≠ 0 := by rintro rfl; simp at h1
  exact ⟨h0, inv_im_pos hζ.1, (h.far_of h0 h1.le (mem_ball_zero_iff.1 hζ.2)).2⟩

theorem half_near {z : ℂ} (hz : z ∈ farH R) : -z⁻¹ ∈ halfDisk R⁻¹ :=
  ⟨inv_im_pos hz.1, by rw [mem_ball_zero_iff, inv_norm]; exact (inv_lt_inv₀ (h.pos.trans hz.2) h.pos).2 hz.2⟩

/-- The derivative in the coordinate `-1/z`. -/
theorem flip_deriv {ζ : ℂ} (hζ : ζ ∈ halfDisk R⁻¹) :
    HasDerivAt (flip F) (deriv F (-ζ⁻¹) / F (-ζ⁻¹) ^ 2 * (-ζ⁻¹) ^ 2) ζ := by
  obtain ⟨h0, h1⟩ := h.half_far hζ
  have h2 := ((h.dif _ h1).differentiableAt ((farH_open R).mem_nhds h1)).hasDerivAt
  have h3 : HasDerivAt (fun ζ : ℂ => -ζ⁻¹) ((-ζ⁻¹) ^ 2) ζ := by
    have := (hasDerivAt_inv h0).neg
    refine this.congr_deriv ?_
    rw [neg_neg, neg_sq, inv_pow]
  have h4 := h.ne _ (le_of_lt (show 0 < (-ζ⁻¹).im from h1.1)) h1.2
  have h5 := ((h2.comp ζ h3).inv h4).neg
  refine (h5.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_ne.mem_nhds h0] with w hw using flip_ne hw
  · show -(-(deriv F (-ζ⁻¹) * (-ζ⁻¹) ^ 2) / F (-ζ⁻¹) ^ 2) = _
    ring

theorem flip_lift : Lift (halfDisk R⁻¹) (flip F) (fun ζ => θ (-ζ⁻¹) - 2 * (F (-ζ⁻¹)).arg + 2 * (-ζ⁻¹).arg) := by
  have c0 : ContinuousOn (fun ζ : ℂ => -ζ⁻¹) (halfDisk R⁻¹) := (ContinuousOn.inv₀ continuousOn_id fun z hz => (h.half_far hz).1).neg
  have m0 : MapsTo (fun ζ : ℂ => -ζ⁻¹) (halfDisk R⁻¹) (farH R) := fun z hz => (h.half_far hz).2
  have up : ∀ z ∈ H, z ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun z hz => ⟨le_of_lt hz, by rintro rfl; exact lt_irrefl (0 : ℝ) hz⟩
  refine ⟨((h.lift.1.comp c0 m0).sub (ContinuousOn.const_mul ?_ 2)).add (ContinuousOn.const_mul ?_ 2), fun ζ hζ => ?_⟩
  · exact N28_2P7.continuousOn_arg_up.comp (h.dif.continuousOn.comp c0 m0) fun z hz => up _ (h.up (m0 hz))
  · exact N28_2P7.continuousOn_arg_up.comp c0 fun z hz => up _ (m0 hz).1
  · have h1 := m0 hζ
    rw [(h.flip_deriv hζ).deriv]
    have a1 := N27_3Fin.argOf_arg (up _ (h.up h1)).2
    have a2 := N27_3Fin.argOf_arg (up _ h1.1).2
    have a3 := N27_3Fin.argOf_mul (N27_1Fin.argOf_div' (h.lift.2 _ h1) (N27_3Fin.argOf_mul a1 a1)) (N27_3Fin.argOf_mul a2 a2)
    rw [sq, sq]
    convert a3 using 1; ring

end Far

end IGBlueprint.Lib.N66_1Fin
