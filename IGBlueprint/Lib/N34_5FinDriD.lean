import IGBlueprint.Lib.N34_5FinDriC

/-!
# Node 34.5, `DriveStep`: the infinitesimal form of a transition map

`herg`: a function with positive real part, whose real part is small at the circle off `W`, is close to `(W + z) / (W - z)`.
`est`: the increment of a transition map which omits points near `W` only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

/-- The field of the radial equation with the driving point `W`. -/
def fld' (W z : ℂ) : ℂ := z * ((W + z) / (W - z))

theorem ne_sub {W z : ℂ} (hW : ‖W‖ = 1) (hz : z ∈ D) : 1 - ‖z‖ ≤ ‖W - z‖ ∧ W - z ≠ 0 := by
  have h1 := norm_sub_norm_le W z
  rw [hW] at h1
  refine ⟨h1, fun h => ?_⟩
  rw [h, norm_zero] at h1
  linarith [mem_D.1 hz]

theorem herg {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q D) (h0 : Q 0 = 1) (hre : ∀ z ∈ D, 0 ≤ (Q z).re) {W : ℂ} (hW : ‖W‖ = 1)
    {η : ℝ} (hη : 0 < η) (hs : ∀ e > 0, ∃ r < 1, ∀ z ∈ D, η ≤ ‖z - W‖ → r < ‖z‖ → (Q z).re < e) {z : ℂ} (hz : z ∈ D) :
    ‖Q z - (W + z) / (W - z)‖ ≤ 8 * η / (1 - ‖z‖) ^ 2 := by
  have hz1 := mem_D.1 hz
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - ‖z‖ := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  have hd1 : d ≤ 1 := by linarith [norm_nonneg z]
  obtain ⟨r₀, hr₀, h1⟩ := hs (η / 2) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = max ((r₀ + 1) / 2) (1 - d / 2) := ⟨_, rfl⟩
  have hr1 : r < 1 := by rw [hr]; exact max_lt (by linarith) (by linarith)
  have hr2 : r₀ < r := lt_of_lt_of_le (by linarith : r₀ < (r₀ + 1) / 2) (hr ▸ le_max_left _ _)
  have hr3 : 1 - d / 2 ≤ r := hr ▸ le_max_right _ _
  have hr0 : 0 < r := by linarith
  have hsub : sphere (0 : ℂ) r ⊆ ball 0 1 := fun ζ hζ => by
    rw [mem_sphere_zero_iff_norm] at hζ
    exact mem_ball_zero_iff.2 (by linarith)
  have hQc : ContinuousOn Q (sphere 0 r) := (hQ.mono hsub).continuousOn
  have hRc : ContinuousOn (fun ζ => (Q ζ).re) (sphere 0 r) := Complex.continuous_re.comp_continuousOn hQc
  have hCc : ContinuousOn (fun ζ => (((Q ζ).re : ℝ) : ℂ)) (sphere 0 r) := Complex.continuous_ofReal.comp_continuousOn hRc
  have hKc : ∀ a : ℂ, ‖a‖ < r → ContinuousOn (herglotzRieszKernel 0 a) (sphere 0 r) := fun a ha => by
    have := continuousOn_herglotzRieszKernel_sphere (c := 0) (w := a) (R := r) (by
      rw [abs_of_pos hr0, mem_sphere_zero_iff_norm]; exact ha.ne)
    rwa [abs_of_pos hr0] at this
  have hzr : ‖z‖ < r := by linarith
  have him : (Q 0).im = 0 := by rw [h0]; simp
  have e1 := schwarz_formula hQ hr0 hr1 him (w := z) (mem_ball_zero_iff.2 hzr)
  have e2 := schwarz_formula hQ hr0 hr1 him (w := 0) (mem_ball_self hr0)
  obtain ⟨P, hP⟩ : ∃ P, P = (W + z) / (W - z) := ⟨_, rfl⟩
  have i1 : CircleIntegrable (fun ζ => herglotzRieszKernel 0 z ζ • (((Q ζ).re : ℝ) : ℂ)) 0 r :=
    ContinuousOn.circleIntegrable hr0.le ((hKc z hzr).smul hCc)
  have i2 : CircleIntegrable (fun ζ => P • (herglotzRieszKernel 0 0 ζ • (((Q ζ).re : ℝ) : ℂ))) 0 r :=
    ContinuousOn.circleIntegrable hr0.le (((hKc 0 (by rwa [norm_zero])).smul hCc).const_smul P)
  have e3 : Q z - P = Real.circleAverage (fun ζ => herglotzRieszKernel 0 z ζ • (((Q ζ).re : ℝ) : ℂ) -
      P • (herglotzRieszKernel 0 0 ζ • (((Q ζ).re : ℝ) : ℂ))) 0 r := by
    rw [Real.circleAverage_fun_sub i1 i2, ← e1, Real.circleAverage_fun_smul, ← e2, h0, smul_eq_mul, mul_one]
  rw [← hP, ← hd, e3]
  refine norm_circleAverage_le_avg.trans ?_
  have hmono : Real.circleAverage (fun ζ => ‖herglotzRieszKernel 0 z ζ • (((Q ζ).re : ℝ) : ℂ) -
      P • (herglotzRieszKernel 0 0 ζ • (((Q ζ).re : ℝ) : ℂ))‖) 0 r ≤
      Real.circleAverage (fun ζ => 4 * η / d ^ 2 * (Q ζ).re + 4 * η / d ^ 2) 0 r := by
    apply Real.circleAverage_mono
    · exact ContinuousOn.circleIntegrable hr0.le
        (((hKc z hzr).smul hCc).sub (((hKc 0 (by rwa [norm_zero])).smul hCc).const_smul P)).norm
    · exact ContinuousOn.circleIntegrable hr0.le ((continuousOn_const.mul hRc).add continuousOn_const)
    intro ζ hζ
    rw [abs_of_pos hr0] at hζ
    have hζn : ‖ζ‖ = r := mem_sphere_zero_iff_norm.1 hζ
    have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; linarith
    have hx := hre ζ (hsub hζ)
    have a1 : d / 2 ≤ ‖ζ - z‖ := by have := norm_sub_norm_le ζ z; linarith
    have a2 : ζ - z ≠ 0 := fun h => by rw [h, norm_zero] at a1; linarith
    obtain ⟨a3, a4⟩ := ne_sub hW hz
    rw [← hd] at a3
    have a5 : herglotzRieszKernel 0 z ζ • (((Q ζ).re : ℝ) : ℂ) - P • (herglotzRieszKernel 0 0 ζ • (((Q ζ).re : ℝ) : ℂ)) =
        2 * z * (W - ζ) / ((ζ - z) * (W - z)) * (((Q ζ).re : ℝ) : ℂ) := by
      rw [herglotzRieszKernel_def, herglotzRieszKernel_def, hP]
      simp only [sub_zero, add_zero, smul_eq_mul, div_self hζ0, one_mul]
      field_simp
      ring
    show ‖_‖ ≤ _
    rw [a5, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_two]
    have a6 : d ^ 2 / 2 ≤ ‖ζ - z‖ * ‖W - z‖ := by nlinarith
    have a7 : 2 * ‖z‖ * ‖W - ζ‖ / (‖ζ - z‖ * ‖W - z‖) ≤ 4 * ‖W - ζ‖ / d ^ 2 := by
      rw [show 4 * ‖W - ζ‖ / d ^ 2 = 2 * ‖W - ζ‖ / (d ^ 2 / 2) by field_simp; ring]
      refine div_le_div₀ (by positivity) ?_ (by positivity) a6
      nlinarith [norm_nonneg (W - ζ)]
    refine (mul_le_mul_of_nonneg_right a7 hx).trans ?_
    have a8 : 0 ≤ 4 * η / d ^ 2 := by positivity
    rcases lt_or_ge ‖ζ - W‖ η with h2 | h2
    · rw [norm_sub_rev] at h2
      have a9 : 4 * ‖W - ζ‖ / d ^ 2 ≤ 4 * η / d ^ 2 := by gcongr
      nlinarith
    · have h3 := h1 ζ (hsub hζ) h2 (by rw [hζn]; exact hr2)
      have h4 : ‖W - ζ‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hW, hζn]; linarith)
      have a9 : 4 * ‖W - ζ‖ / d ^ 2 ≤ 8 / d ^ 2 := by gcongr; linarith
      have a10 : 4 * ‖W - ζ‖ / d ^ 2 * (Q ζ).re ≤ 8 / d ^ 2 * (η / 2) := mul_le_mul a9 h3.le hx (by positivity)
      have a11 : 8 / d ^ 2 * (η / 2) = 4 * η / d ^ 2 := by ring
      nlinarith [mul_nonneg a8 hx]
  refine hmono.trans (le_of_eq ?_)
  have i3 : CircleIntegrable (fun ζ => 4 * η / d ^ 2 * (Q ζ).re) 0 r := ContinuousOn.circleIntegrable hr0.le (continuousOn_const.mul hRc)
  have i4 : CircleIntegrable (fun _ : ℂ => 4 * η / d ^ 2) 0 r := ContinuousOn.circleIntegrable hr0.le continuousOn_const
  have e4 : Real.circleAverage (fun ζ => 4 * η / d ^ 2 * (Q ζ).re) 0 r = 4 * η / d ^ 2 * (Q 0).re := by
    have := Real.circleAverage_fun_smul (a := 4 * η / d ^ 2) (f := fun ζ => (Q ζ).re) (c := 0) (R := r)
    simp only [smul_eq_mul] at this
    rw [this, circleAverage_re_eq hQ hr0 hr1]
  rw [Real.circleAverage_fun_add i3 i4, Real.circleAverage_const, e4, h0, Complex.one_re]
  ring

/-- **The increment of a transition map which omits points near `W` only.** -/
theorem est (DM : DiamStep) {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∃ h₀ > 0, ∀ (φ : ℂ → ℂ) (h : ℝ) (W : ℂ), Tr φ h → 0 < h → h ≤ h₀ →
    ‖W‖ = 1 → (∀ y ∈ D, y ∉ φ '' D → ‖y - W‖ < ε) → ∀ z ∈ D, 6 * h ≤ 1 - ‖z‖ →
      ‖φ z - z + h * fld' W z‖ ≤ h * (η / (1 - ‖z‖) ^ 2) := by
  obtain ⟨ε, hε, h₀, hh₀, hl⟩ := loc DM (η := η / 16) (by positivity)
  refine ⟨ε, hε, min h₀ (η / 72), lt_min hh₀ (by positivity), fun φ h W T hh h1 hW hO z hz h2 => ?_⟩
  obtain ⟨Q, q1, q2, q3, q4⟩ := T.exists_q hh
  have h3 := hl φ h W T hh (h1.trans (min_le_left _ _)) hW hO
  have h4 := herg q1 q2 q3 hW (η := η / 16) (by positivity) (fun e he => by
    obtain ⟨r, hr, h5⟩ := T.re_small hh q4 hO he
    exact ⟨r, hr, fun ξ hξ h6 h7 => h5 ξ hξ (h3 ξ hξ h6) h7⟩) hz
  have hz1 := mem_D.1 hz
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - ‖z‖ := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  have h5 := q_bound q1 q2 q3 hz
  rw [← hd] at h2 h4 h5 ⊢
  have h6 : ‖-((h : ℂ) * Q z)‖ ≤ h * (6 / d) := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left h5 hh.le
  have h7 : h * (6 / d) ≤ 1 := by rw [← mul_div_assoc, div_le_one hd0]; linarith
  have h8 := Complex.norm_exp_sub_one_sub_id_le (h6.trans h7)
  have h9 : φ z - z + h * fld' W z = z * (Complex.exp (-(h * Q z)) - 1 - -(h * Q z)) - h * (z * (Q z - (W + z) / (W - z))) := by
    rw [q4 z hz, fld']; ring
  have h10 : ‖-((h : ℂ) * Q z)‖ ^ 2 ≤ h * (η / 2 / d ^ 2) := by
    calc ‖-((h : ℂ) * Q z)‖ ^ 2 ≤ (h * (6 / d)) ^ 2 := by gcongr
      _ = h * (36 * h / d ^ 2) := by ring
      _ ≤ h * (η / 2 / d ^ 2) := by
        have := h1.trans (min_le_right _ _)
        gcongr
        linarith
  rw [h9]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have a1 : ‖z‖ * ‖Complex.exp (-(h * Q z)) - 1 - -(h * Q z)‖ ≤ h * (η / 2 / d ^ 2) :=
    (mul_le_of_le_one_left (norm_nonneg _) hz1.le).trans (h8.trans h10)
  have a2 : h * (‖z‖ * ‖Q z - (W + z) / (W - z)‖) ≤ h * (η / 2 / d ^ 2) := by
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hz1.le).trans (h4.trans (le_of_eq (by ring)))) hh.le
  refine (add_le_add a1 a2).trans (le_of_eq (by ring))

end IGBlueprint.Lib.N34_5Fin
