import IGBlueprint.Lib.N75_0FinDir

/-! # Node 75.0: the access estimate as a separate theorem

`access`: let `f` be a normalized reciprocal chart at capacity time `t`, let `p` be a point of the closed disk with `f p = η`, and suppose that the
open disk of radius `1/|η|` lies in the image of the reciprocal chart and that the preimage of its straight radius to `1/η` ends at `p`. Then the
imaginary part of the boundary log at `p` is at most an absolute constant. No ray and no law occurs. `access_ray` is the case of a generated ray at a
time when the tip is further from zero than the past. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N75_0Fin

open IGBlueprint IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.N29_1

/-- **The access estimate** with an absolute constant. -/
theorem access : ∃ C > (0 : ℝ), ∀ (K : Set ℂ) (t : ℝ) (f : SphereMap) (η p : ℂ) (g : ℝ → ℂ), reciprocalDisk K t f → (0 : ℂ) ∈ K →
    η ≠ 0 → ‖η‖ ≤ 4 * Real.exp t → ball (0 : ℂ) ‖η‖⁻¹ ⊆ recip f '' D → p ∈ closure D → f (pt p) = pt η →
    (∀ r ∈ Ico (0 : ℝ) 1, g r ∈ D ∧ recip f (g r) = r / η) → Tendsto g (𝓝[<] 1) (𝓝 p) → |(bdLog t f p).im| ≤ C := by
  obtain ⟨C, hC, H⟩ := spiralStep
  refine ⟨C, hC, fun K t f η p g hf hK hη ht hsub hp hfp hgD hgt => ?_⟩
  set R := ‖η‖
  have hR : 0 < R := norm_pos_iff.2 hη
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set ℓ := logAt D (diskB t f) 0 0
  obtain ⟨hℓd, hℓ0, hℓe⟩ := logAt_diskB hf hK
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hder : deriv (fun z => (R : ℂ) * recip f z) 0 = R * (Real.exp (-t) : ℂ) := by
    rw [deriv_const_mul _ ((differentiableOn_recip hf hK).differentiableAt (isOpen_ball.mem_nhds h0D))]
    exact congrArg _ hf.2.2
  have hbd := H (fun z => (R : ℂ) * recip f z) ℓ ((differentiableOn_recip hf hK).const_mul _)
    (fun a ha b hb h => injOn_recip hf hK ha hb (mul_left_cancel₀ hRc h)) (by simp [recip_zero hf])
    (by rw [hder]; exact mul_ne_zero hRc (by exact_mod_cast (Real.exp_pos _).ne'))
    (by
      rw [hder, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact ht)
    (fun y hy => by
      have h1 : y / R ∈ ball (0 : ℂ) R⁻¹ := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_eq_mul_inv]
        exact mul_lt_of_lt_one_left (inv_pos.2 hR) (mem_ball_zero_iff.1 hy)
      obtain ⟨z, hz, h2⟩ := hsub h1
      exact ⟨z, hz, by show (R : ℂ) * recip f z = y; rw [h2, mul_div_cancel₀ _ hRc]⟩)
    hℓd hℓ0
    (fun z hz => by
      show Complex.exp (ℓ z) * ((R : ℂ) * recip f z) = _
      by_cases hz0 : z = 0
      · rw [hz0, recip_zero hf]; simp
      · have h1 := diskB_ne_zero (t := t) hf hK hz
        rw [diskB_of_ne hz0] at h1
        have h2 : localCoord f z ≠ 0 := right_ne_zero_of_mul h1
        rw [hℓe z hz, diskB_of_ne hz0, hder, recip_apply]
        have h3 : localCoord f z * (value (f (pt z)))⁻¹ = 1 := mul_inv_cancel₀ h2
        linear_combination ((Real.exp (-t) : ℂ) * z * R) * h3)
  -- the limit along the access
  have hlim := (bdLog_props hf hK hp hη hfp).2.2
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT one_pos
  have hgt' : Tendsto g (𝓝[<] 1) (𝓝[D] p) := tendsto_nhdsWithin_iff.2 ⟨hgt, hev.mono fun r hr => (hgD r hr).1⟩
  have hl := ((Complex.continuous_im.tendsto _).comp (hlim.comp hgt')).abs
  refine le_of_tendsto hl (hev.mono fun r hr => ?_)
  refine hbd (g r) (hgD r hr).1 ?_
  show ‖(R : ℂ) * recip f (g r)‖ < 1
  rw [(hgD r hr).2, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hr.1,
    mul_div_cancel₀ _ hR.ne']
  exact hr.2

/-- The access estimate for a generated ray, with the same constant for all rays: at a time `T` when the tip is further from zero than the whole past,
the boundary correction is bounded. -/
theorem access_ray : ∃ C > (0 : ℝ), ∀ e : PlaneRay, e.generated → ∀ T, e.η T ≠ 0 → (∀ t < T, ‖e.η t‖ < ‖e.η T‖) →
    |e.reciprocalCorrection T| ≤ C := by
  obtain ⟨C, hC, H⟩ := access
  refine ⟨C, hC, fun e hg T hη hlt => ?_⟩
  obtain ⟨hsub, g, hgD, hgt⟩ := accessStep e hg T hη hlt
  have hat := atTip_of_generated hg T
  rw [reciprocalCorrection_eq]
  refine H _ T _ _ _ g hat.1 (zero_mem_trace e T) hη (norm_tip_le hg T) hsub (RadSew.mem_closure_D_cis _) ?_ hgD hgt
  have := hat.2
  rwa [cpt, PlaneRay.w, cis_neg_fracTurn] at this

/-- **The bound at first visits (last clause of node 75.0)** without a law and with one constant for all parameters and all rays. -/
theorem first_visits : ∃ C > (0 : ℝ), ∀ e : PlaneRay, e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → ∀ θ, negativeAngle e θ → ∃ b₀,
      (∀ t, θ t-e.reciprocalU t+e.reciprocalCorrection t = b₀) ∧
      ∀ R > 0, let T := e.firstRadius R
        Real.log (R/4) ≤ T ∧ T ≤ Real.log R ∧ |θ T-e.reciprocalU T-b₀| ≤ C :=
  absolute liftStep timeStep accessStep spiralStep

end IGBlueprint.Lib.N75_0Fin
