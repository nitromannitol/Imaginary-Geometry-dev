import IGBlueprint.Lib.N21_3Cmp

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

/-! # Node 21.3: uniqueness of the normalized exterior map

Two maps with `reciprocalDisk K t f` (same hull containing `0`, same capacity) agree on the
disc (`eqOn_disc_of_reciprocalDisk`). The comparison map of `N21_3Cmp` at equal times is a
holomorphic self-map of the disc fixing `0` with derivative `1`, hence the identity by the
equality case of the Schwarz lemma (`Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div`).
So `inv t` is determined by `trace t`: the first step towards the measurability of the chart
at the cut. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

section Uniq

variable {K : Set ℂ} {t : ℝ} {f₁ f₂ : SphereMap} (h₁ : reciprocalDisk K t f₁)
  (h₂ : reciprocalDisk K t f₂) (h0 : (0 : ℂ) ∈ K)
include h₁ h₂ h0

theorem cmpDom_eq_ball : cmpDom f₁ f₂ = ball 0 1 := by
  refine Subset.antisymm (fun w hw => hw.1) fun w hw => ?_
  by_cases hw0 : w = 0
  · rw [hw0]; exact zero_mem_cmpDom h₁ h₂ subset_rfl h0
  have hwP := mem_puncDisc hw hw0
  obtain ⟨v, hvP, hv⟩ := exists_chart_eq h₂ h₁ subset_rfl h0 hwP
  refine ⟨hw, v, hvP.1, ?_⟩
  rw [recipChart_eq h₂ hvP, recipChart_eq h₁ hwP, hv]

theorem deriv_cmpMap_eq_one : deriv (cmpMap f₁ f₂) 0 = 1 := by
  have hU := isOpen_cmpDom h₁ h₂ subset_rfl h0
  have h0U := zero_mem_cmpDom h₁ h₂ subset_rfl h0
  have hΦd : DifferentiableAt ℂ (cmpMap f₁ f₂) 0 :=
    ((isConformalBijection_cmpMap h₁ h₂ subset_rfl h0).1 0 h0U).differentiableAt
      (hU.mem_nhds h0U)
  have hg₂ : DifferentiableAt ℂ (recipChart f₂) (cmpMap f₁ f₂ 0) := by
    rw [cmpMap_zero h₁ h₂ subset_rfl h0]
    exact (differentiableOn_recipChart h₂ h0 0 (mem_ball_self one_pos)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hc : deriv (recipChart f₂ ∘ cmpMap f₁ f₂) 0 =
      deriv (recipChart f₂) (cmpMap f₁ f₂ 0) * deriv (cmpMap f₁ f₂) 0 :=
    deriv_comp 0 hg₂ hΦd
  have heq : recipChart f₂ ∘ cmpMap f₁ f₂ =ᶠ[𝓝 0] recipChart f₁ :=
    eventuallyEq_of_mem (hU.mem_nhds h0U) fun w hw => recipChart_cmpMap h₁ h₂ subset_rfl h0 hw
  rw [heq.deriv_eq, cmpMap_zero h₁ h₂ subset_rfl h0] at hc
  have e₁ : deriv (recipChart f₁) 0 = (Real.exp (-t) : ℂ) := h₁.2.2
  have e₂ : deriv (recipChart f₂) 0 = (Real.exp (-t) : ℂ) := h₂.2.2
  rw [e₁, e₂] at hc
  have hne : (Real.exp (-t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  exact (mul_eq_left₀ hne).1 hc.symm

/-- The comparison map at equal times is the identity. -/
theorem cmpMap_eq_id : EqOn (cmpMap f₁ f₂) id (ball 0 1) := by
  have hB := cmpDom_eq_ball h₁ h₂ h0
  have hΦ := isConformalBijection_cmpMap h₁ h₂ subset_rfl h0
  rw [hB] at hΦ
  have hΦ0 := cmpMap_zero h₁ h₂ subset_rfl h0
  have hmaps : MapsTo (cmpMap f₁ f₂) (ball 0 1) (closedBall (cmpMap f₁ f₂ 0) 1) := by
    rw [hΦ0]; exact fun w hw => ball_subset_closedBall (hΦ.2.mapsTo hw)
  have hds : dslope (cmpMap f₁ f₂) 0 0 = 1 := by
    rw [dslope_same, deriv_cmpMap_eq_one h₁ h₂ h0]
  have h := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hΦ.1 hmaps
    (mem_ball_self one_pos) (by rw [hds, norm_one, div_one])
  intro w hw
  rw [h hw, hΦ0, hds]
  simp

/-- **Uniqueness of the normalized exterior map** on the disc. -/
theorem eqOn_disc_of_reciprocalDisk : EqOn f₁ f₂ disc := by
  rintro _ ⟨w, hw, rfl⟩
  by_cases hw0 : w = 0
  · rw [hw0, h₁.2.1, h₂.2.1]
  have hwP := mem_puncDisc hw hw0
  have hB := cmpDom_eq_ball h₁ h₂ h0
  have hg : recipChart f₂ w = recipChart f₁ w := by
    have := recipChart_cmpMap h₁ h₂ subset_rfl h0 (show w ∈ cmpDom f₁ f₂ by rw [hB]; exact hw)
    rwa [cmpMap_eq_id h₁ h₂ h0 hw] at this
  rw [recipChart_eq h₂ hwP, recipChart_eq h₁ hwP, inv_inj] at hg
  rw [chart_spec h₁ hwP, chart_spec h₂ hwP, hg]

end Uniq

end IGBlueprint.Lib.N21_3
