import IGBlueprint.Lib.N22_1FinCap

/-!
# Node 22.1, finite weights: the ray reveals part of the cutoff variable

`gap_pos`: let `B ⊆ A` be open sets where `B` avoids a connected closed set through the origin and
another point, and let `θ` be a smooth compactly supported function on `A` equal to one near the
origin. The variance of the field variable `Lθ` on `B` is strictly smaller than on `A`. If the two
were equal, then `Cov_B(Lθ, χ) = Cov_A(Lθ, χ) = ∫ θ χ` for every test `χ`, but the tests of mass
one near the origin have small variance on `B`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N22_1Weight

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N22_1Fin

theorem gap_pos {A B : Opens ℂ} (hA : Anch A) (hne : (A : Set ℂ).Nonempty) (hB : Anch B)
    (hBne : (B : Set ℂ).Nonempty) (hBA : B ≤ A) {C : Set ℂ} (hC : Pit C) (hBC : (B : Set ℂ) ⊆ C)
    (θ : zsSub (A : Set ℂ)) {ρ : ℝ} (hρ : 0 < ρ) (hθ : ∀ z, ‖z‖ < ρ → θ.1 z = 1) :
    greenCov B (lapT θ) (lapT θ) < greenCov A (lapT θ) (lapT θ) := by
  have hle := fun φ : TestC => gc_mono hA hne hB hBA hBne φ
  refine lt_of_le_of_ne (hle _) fun heq => ?_
  -- equality at `Lθ` forces equality of the bilinear forms against `Lθ`
  have key : ∀ χ : TestC, greenCov B (lapT θ) χ = greenCov A (lapT θ) χ := fun χ => by
    have h1 : ∀ t : ℝ, 0 ≤ (greenCov A χ χ - greenCov B χ χ) * (t * t) +
        (2 * (greenCov A (lapT θ) χ - greenCov B (lapT θ) χ)) * t + 0 := fun t => by
      have h2 := hle (lapT θ + t • χ)
      have e : ∀ {D : Opens ℂ}, Anch D → (D : Set ℂ).Nonempty →
          greenCov D (lapT θ + t • χ : TestC) (lapT θ + t • χ : TestC) =
            greenCov D (lapT θ) (lapT θ) + 2 * t * greenCov D (lapT θ) χ +
              t ^ 2 * greenCov D χ χ := fun {D} hD hDne => by
        have e1 : (⟪rz D χ, rz D (lapT θ)⟫ : ℝ) = ⟪rz D (lapT θ), rz D χ⟫ := real_inner_comm _ _
        rw [gc_eq hD, gc_eq hD, gc_eq hD, gc_eq hD, rz_add hD hDne, rz_smul hD hDne,
          inner_add_left, inner_add_right, inner_add_right]
        have e2 : (⟪t • rz D χ, rz D (lapT θ)⟫ : ℝ) = t * ⟪rz D χ, rz D (lapT θ)⟫ :=
          real_inner_smul_left (rz D χ).1 (rz D (lapT θ)).1 t
        have e3 : (⟪rz D (lapT θ), t • rz D χ⟫ : ℝ) = t * ⟪rz D (lapT θ), rz D χ⟫ :=
          real_inner_smul_right (rz D (lapT θ)).1 (rz D χ).1 t
        have e4 : (⟪t • rz D χ, t • rz D χ⟫ : ℝ) = t * (t * ⟪rz D χ, rz D χ⟫) := by
          have e5 : (⟪t • rz D χ, t • rz D χ⟫ : ℝ) = t * ⟪rz D χ, t • rz D χ⟫ :=
            real_inner_smul_left (rz D χ).1 (t • rz D χ).1 t
          rw [e5]
          congr 1
          exact real_inner_smul_right (rz D χ).1 (rz D χ).1 t
        rw [e2, e3, e4, e1]
        ring
      rw [e hA hne, e hB hBne, heq] at h2
      nlinarith
    have h2 := discrim_le_zero h1
    unfold discrim at h2
    nlinarith [sq_nonneg (greenCov A (lapT θ) χ - greenCov B (lapT θ) χ)]
  -- the tests near the origin
  have hsmall : ∀ᶠ n : ℕ in atTop, greenCov A (lapT θ) (nearTest n) = 1 := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / ρ ^ 2) (show (1 : ℝ) < 4 by norm_num)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [gc_lap hA hne, ← mass_nearTest n]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show θ.1 z * nearTest n z = nearTest n z
    by_cases hz : nearTest n z = 0
    · rw [hz, mul_zero]
    · rw [hθ z, one_mul]
      by_contra hcon
      rw [not_lt] at hcon
      have h1 := nearTest_supp hz
      have h2 : (4 : ℝ) ^ N ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
      have h3 : 2 < 4 ^ n * ρ ^ 2 :=
        (div_lt_iff₀ (by positivity)).1 (hN.trans_le h2)
      have h4 : ρ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hρ.le hcon 2
      have h5 : (4 : ℝ) ^ n * ρ ^ 2 ≤ 4 ^ n * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith
  have hlim : Tendsto (fun n => √(greenCov B (lapT θ) (lapT θ)) *
      √(greenCov C (nearTest n) (nearTest n))) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto _).comp hC.near_zero
    rw [Real.sqrt_zero] at h1
    simpa using h1.const_mul (√(greenCov B (lapT θ) (lapT θ)))
  obtain ⟨n, h1, h2⟩ := (hsmall.and (hlim.eventually (gt_mem_nhds one_pos))).exists
  have h3 := gc_abs_le hB hBne (lapT θ) (nearTest n)
  rw [key, h1, abs_one] at h3
  have h4 : greenCov B (nearTest n) (nearTest n) ≤ greenCov C (nearTest n) (nearTest n) :=
    gc_mono (A := hC.op) hC.anch hC.ne hB hBC hBne _
  have h5 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4)
    (Real.sqrt_nonneg (greenCov B (lapT θ) (lapT θ)))
  linarith

end IGBlueprint.Lib.N22_1Weight
