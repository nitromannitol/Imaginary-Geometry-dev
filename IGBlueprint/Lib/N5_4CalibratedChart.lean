import IGBlueprint.Lib.N5_4TwoEndLift

/-! The actual corridor chart with one derivative lift calibrated at
the launch and the positive receiving coordinate. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Filter
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N5_4

theorem calibrate_ordered_inverse {U : Set ℂ} {F : SphereMap} {x b : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hU : U ⊆ H)
    (hFc : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hFim : F '' closure half = pt '' closure U)
    (hF : IsConformalBijection (localCoord F) H U)
    (hF0 : F (pt 0) = pt 0) (hFb : F (realPt b) = realPt x)
    (h0 : UpperCollar H F 0) (h1 : UpperCollar H F b) :
    ∃ d > 0, 2*d ≤ b ∧ ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧
      (∀ t ∈ Ioo (-d) d, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      (∀ t ∈ Ioo (b-d) (b+d), Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      (∀ t ∈ Ioo (-d) d, F (realPt t) = realPt (localCoord F t).re) ∧
      (∀ t ∈ Ioo (b-d) (b+d), F (realPt t) = realPt (localCoord F t).re) ∧
      StrictMonoOn (fun t : ℝ => (localCoord F t).re) (Ioo (-d) d) ∧
      StrictMonoOn (fun t : ℝ => (localCoord F t).re) (Ioo (b-d) (b+d)) := by
  obtain ⟨hfin,hfc,hfi⟩ := coord_on_closed_half hFc hFi hFim
  obtain ⟨d₀,hd₀,h0u,h0c,-,h0r,h0m⟩ := h0
  obtain ⟨d₁,hd₁,h1u,h1c,-,h1r,h1m⟩ := h1
  let d := min (min d₀ d₁) (b/2)
  have hd : 0 < d := lt_min (lt_min hd₀ hd₁) (half_pos hb)
  have hdd₀ : d ≤ d₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hdd₁ : d ≤ d₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hdb : 2*d ≤ b := by dsimp [d]; linarith [min_le_right (min d₀ d₁) (b/2)]
  have hmap : MapsTo F (pt '' H) half := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hfin z (show 0 < z.im from hz).le]
    exact mem_image_of_mem pt (hU (hF.2.mapsTo hz))
  obtain ⟨-, -, hreal₀,hmono₀⟩ := N4_2.collar H F 0 d₀ d hdd₀ hmap h0u h0c h0r h0m
  obtain ⟨-, -, hreal₁,hmono₁⟩ := N4_2.collar H F b d₁ d hdd₁ hmap h1u h1c h1r h1m
  have horder : (localCoord F 0).re < (localCoord F b).re := by
    have h0f : localCoord F 0 = 0 := congrArg value hF0
    have hbf : localCoord F b = (x : ℂ) := congrArg value hFb
    rw [h0f,hbf,Complex.zero_re,Complex.ofReal_re]
    exact hx
  obtain ⟨a,ha,ha₀,ha₁⟩ := two_end_lift hb hd hdb hfc hfi hF.1
    (hF.2.mapsTo.mono subset_rfl hU) (by simpa using hreal₀) hreal₁
    (by simpa using hmono₀) hmono₁ horder
  refine ⟨d,hd,hdb,a,ha,ha₀,ha₁,?_,?_,by simpa using hmono₀,hmono₁⟩
  · intro t ht
    exact h0r t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro t ht
    exact h1r t ⟨by linarith [ht.1],by linarith [ht.2]⟩

end IGBlueprint.Lib.N5_4
