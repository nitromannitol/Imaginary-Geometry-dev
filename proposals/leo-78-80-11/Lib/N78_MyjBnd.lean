import InteractingSLE.Spec.Sec6.ConformalGrowth
import InteractingSLE.Spec.Sec7.Aux57
import InteractingSLE.Spec.Sec7.SideHeightLift

/-!
# Node 78.1, `FlowWallStep`, first part: the argument of the derivative near a free real point

`log_bound`: if a ball of radius `ρ` at a real point is off the hull, the argument of the derivative of the Loewner map is bounded on the half ball
of radius `ρ / 4` by a constant which depends on nothing (Schwarz reflection and Koebe's distortion theorem).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open QuantumZipper (H fwdHull fwdMap logDerivFwd)
open InteractingSLE InteractingSLE.Sec7

namespace IGBlueprint.Lib.N78_Myj

/-- The point `x + r ζ`. -/
theorem scale_H {x r : ℝ} (hr : 0 < r) {ζ : ℂ} (hζ : ζ ∈ H) : (x : ℂ) + (r : ℂ) * ζ ∈ H := by
  show 0 < ((x : ℂ) + (r : ℂ) * ζ).im
  have h : 0 < ζ.im := hζ
  simpa using mul_pos hr h

theorem scale_ball {x r : ℝ} (hr : 0 < r) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : (x : ℂ) + (r : ℂ) * ζ ∈ ball (x : ℂ) r := by
  rw [mem_ball_zero_iff] at hζ
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  nlinarith

/-- **The argument of the derivative is bounded near a free real point**, uniformly in the hull. -/
theorem log_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℝ), Continuous W → W 0 = 0 → ∀ t : ℝ, 0 ≤ t → ∀ x ρ : ℝ, 0 < ρ →
    Disjoint (ball (x : ℂ) ρ) (fwdHull W t) → ∀ z ∈ ball (x : ℂ) (ρ / 4) ∩ H, |(logDerivFwd W t z).im| ≤ C := by
  refine ⟨|QuantumZipper.CA.Koebe.koebeDistExp| * Real.log 2, mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num)),
    fun W hW hW0 t ht x ρ hρ hd z hz => ?_⟩
  have hA := isHPHull_fwdHull hW ht
  have hg := isMapOut_fwdMap hW hW0 ht
  have hL := SideHeight.isCanonicalDerivLog_fwdMap hW hW0 ht
  obtain ⟨G, hG⟩ := exists_isBdryReflection (x := x) hA hg hρ hd
  set r : ℝ := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  set g : ℂ → ℂ := fun ζ => G ((x : ℂ) + (r : ℂ) * ζ) with hgd
  have hsc : ∀ ζ : ℂ, HasDerivAt (fun ζ : ℂ => (x : ℂ) + (r : ℂ) * ζ) (r : ℂ) ζ := fun ζ => by
    simpa using ((hasDerivAt_id ζ).const_mul (r : ℂ)).const_add (x : ℂ)
  have hder : ∀ ζ ∈ ball (0 : ℂ) 1, HasDerivAt g (deriv G ((x : ℂ) + (r : ℂ) * ζ) * r) ζ := fun ζ hζ =>
    ((hG.diff.differentiableAt (isOpen_ball.mem_nhds (scale_ball hr0 hζ))).hasDerivAt).comp ζ (hsc ζ)
  have hdiff : DifferentiableOn ℂ g (ball 0 1) := fun ζ hζ => (hder ζ hζ).differentiableAt.differentiableWithinAt
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hinj : InjOn g (ball 0 1) := fun a ha b hb hab => by
    have := hG.injOn hg (scale_ball hr0 ha) (scale_ball hr0 hb) hab
    exact mul_left_cancel₀ hrc (add_left_cancel this)
  obtain ⟨ℓ, hℓ⟩ := exists_isDerivLog isOpen_ball Sec6.isSimplyConnected_unitBall hdiff
    fun ζ hζ => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hdiff hinj hζ
  -- the canonical logarithm, read in the unit ball
  set D : Set ℂ := ball 0 1 ∩ H with hD
  have hDo : IsOpen D := isOpen_ball.inter QuantumZipper.isOpen_H
  have hDc : IsPreconnected D := (convex_ball_inter_H 0 1).isPreconnected
  have hmem : ∀ ζ ∈ D, (x : ℂ) + (r : ℂ) * ζ ∈ ball (x : ℂ) r ∩ H := fun ζ hζ => ⟨scale_ball hr0 hζ.1, scale_H hr0 hζ.2⟩
  have hΛ : IsDerivLog g (fun ζ => logDerivFwd W t ((x : ℂ) + (r : ℂ) * ζ) + ((Real.log r : ℝ) : ℂ)) D := by
    refine ⟨((hL.1.1.comp (fun ζ _ => (hsc ζ).differentiableAt.differentiableWithinAt)
      fun ζ hζ => hG.subset (hmem ζ hζ))).add_const _, fun ζ hζ => ?_⟩
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0, hL.1.2 _ (hG.subset (hmem ζ hζ)), (hder ζ hζ.1).deriv, hG.deriv_eq (hmem ζ hζ)]
  obtain ⟨n, hn⟩ := hΛ.exists_int_eqOn hDo hDc (hℓ.mono inter_subset_left)
  have him : ∀ ζ ∈ D, (logDerivFwd W t ((x : ℂ) + (r : ℂ) * ζ)).im = (ℓ ζ).im + 2 * Real.pi * n := fun ζ hζ => by
    have := congrArg Complex.im (hn hζ)
    simpa using this
  -- the integer is the one of the logarithm at the centre
  have hlim : Tendsto (fun ζ => (logDerivFwd W t ((x : ℂ) + (r : ℂ) * ζ)).im) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
    refine (hL.tendsto_im_nhdsWithin_zero hA hg hρ hd).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (hsc 0).continuousAt.tendsto
      simp only [mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun ζ hζ => scale_H hr0 hζ
  have hlim2 : Tendsto (fun ζ => (ℓ ζ).im + 2 * Real.pi * n) (𝓝[H] (0 : ℂ)) (𝓝 ((ℓ 0).im + 2 * Real.pi * n)) := by
    have := (hℓ.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
    exact ((Complex.continuous_im.continuousAt.comp this).tendsto.mono_left nhdsWithin_le_nhds).add_const _
  have hne : (𝓝[H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (closure_mono inter_subset_right (subset_closure_ball_inter_H (0 : ℂ) 1 ⟨mem_ball_self one_pos, show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl⟩))
  have h0 : (0 : ℝ) = (ℓ 0).im + 2 * Real.pi * n := by
    refine tendsto_nhds_unique hlim (hlim2.congr' ?_)
    filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (0 : ℂ) one_pos)] with ζ hζ
    exact (him ζ ⟨hζ.2, hζ.1⟩).symm
  -- the point
  set ζ : ℂ := (z - x) / r with hζd
  have hzζ : (x : ℂ) + (r : ℂ) * ζ = z := by rw [hζd]; field_simp; ring
  have hζn : ‖ζ‖ < 1 / 2 := by
    rw [hζd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_lt_iff₀ hr0, ← dist_eq_norm]
    have := mem_ball.1 hz.1
    rw [hr]; linarith
  have hζH : ζ ∈ H := by
    have h1 : 0 < z.im := hz.2
    rw [← hzζ] at h1
    have h2 : 0 < r * ζ.im := by simpa using h1
    exact pos_of_mul_pos_right h2 hr0.le
  have hζ1 : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have key := Sec6.norm_derivLog_sub_le hdiff hinj hℓ hζ1
  have h1 : (logDerivFwd W t z).im = (ℓ ζ - ℓ 0).im := by
    have := him ζ ⟨hζ1, hζH⟩
    rw [hzζ] at this
    rw [this, Complex.sub_im]; linarith
  rw [h1]
  refine (Complex.abs_im_le_norm _).trans (key.trans ?_)
  have h2 : 0 ≤ -Real.log (1 - ‖ζ‖) := by
    rw [neg_nonneg]
    exact Real.log_nonpos (by linarith) (by linarith [norm_nonneg ζ])
  have h3 : -Real.log (1 - ‖ζ‖) ≤ Real.log 2 := by
    rw [← Real.log_inv]
    refine Real.log_le_log (inv_pos.2 (by linarith)) ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) h2).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))

end IGBlueprint.Lib.N78_Myj
