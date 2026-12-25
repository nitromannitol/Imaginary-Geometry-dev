import IGBlueprint.Lib.G19Mean

/-!
An injective holomorphic function into the disc takes a given boundary value at most once across its banks: there are
at most as many bank points with a prescribed boundary value as one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.G19

set_option quotPrecheck false in
local notation "U" => {z : ℂ | 0 < z.im}

theorem bank_value_subsingleton {G : ℂ → ℂ} (hi : InjOn G U) (c : ℂ) :
    {ξ : ℝ | ∃ Φ : ℂ → ℂ, Bank G Φ ξ ∧ exp (Φ ξ) = c}.Subsingleton := by
  rintro x₁ ⟨Φ₁, ⟨r₁, hr₁, hd₁, hG₁, hre₁, him₁⟩, hc₁⟩ x₂ ⟨Φ₂, ⟨r₂, hr₂, hd₂, hG₂, hre₂, him₂⟩, hc₂⟩
  set r := min r₁ r₂ with hr
  have key : ∀ (x s : ℝ) (Φ : ℂ → ℂ), r ≤ s → DifferentiableOn ℂ Φ (ball (x:ℂ) s) →
      (∀ w ∈ ball (x:ℂ) s ∩ U, G w = exp (Φ w)) →
      (∀ t : ℝ, (t:ℂ) ∈ ball (x:ℂ) s → (Φ t).re = 0) → 0 < (deriv Φ x).im →
      DifferentiableOn ℂ (fun w => Φ (x + w)) (ball 0 r) ∧
      (∀ w ∈ halfDisk r, (x:ℂ) + w ∈ U) ∧
      (∀ w ∈ halfDisk r, G (x + w) = 1 * exp (Φ (x + w))) ∧
      (∀ t : ℝ, |t| < r → (Φ (x + t)).re = 0) ∧ 0 < (deriv (fun w => Φ (x + w)) 0).im := by
    intro x s Φ hrs hd hG hre him
    have hm : ∀ w : ℂ, ‖w‖ < r → (x:ℂ) + w ∈ ball (x:ℂ) s := fun w hw => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hw.trans_le hrs
    have hu : ∀ w ∈ halfDisk r, (x:ℂ) + w ∈ U := fun w hw => by
      have h : 0 < w.im := hw.1
      show 0 < ((x:ℂ) + w).im
      simpa using h
    have hn : ∀ w ∈ halfDisk r, ‖w‖ < r := fun w hw => mem_ball_zero_iff.1 hw.2
    refine ⟨?_, hu, fun w hw => ?_, fun t ht => ?_, ?_⟩
    · refine hd.comp ((differentiableOn_const _).add differentiableOn_id) fun w hw => ?_
      exact hm w (mem_ball_zero_iff.1 hw)
    · rw [one_mul]
      exact hG _ ⟨hm w (hn w hw), hu w hw⟩
    · have h := hre (x + t) (by
        push_cast
        exact hm t (by rwa [Complex.norm_real, Real.norm_eq_abs]))
      simpa using h
    · rw [deriv_comp_const_add, add_zero]
      exact him
  have hr0 : 0 < r := lt_min hr₁ hr₂
  obtain ⟨a1, a2, a3, a4, a5⟩ := key x₁ r₁ Φ₁ (min_le_left _ _) hd₁ hG₁ hre₁ him₁
  obtain ⟨b1, b2, b3, b4, b5⟩ := key x₂ r₂ Φ₂ (min_le_right _ _) hd₂ hG₂ hre₂ him₂
  refine reflect_unique (G := G) (W := U) hi hr0 (l₁ := 1) (l₂ := 1) (by simp) (by simp)
    a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 ?_
  rw [one_mul, one_mul, add_zero, add_zero, hc₁, hc₂]

end IGBlueprint.Lib.G19
