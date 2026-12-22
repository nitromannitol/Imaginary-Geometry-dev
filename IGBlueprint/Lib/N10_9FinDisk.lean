import IGBlueprint.Lib.N10_9FinClear

/-!
# Node 10.9: small disks at the wall line, seen in the chart

`foot_near`: a point whose image is close to a point outside the open strip is close to an edge of the chart
strip. `det_disk`: the points sent into a small disk at a point of the wall line lie in one small disk at an
edge point of the chart strip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint)

local notation "I" => unitInterval

theorem exp_H {ζ : ℂ} (hζ : ζ ∈ Sopen) : Complex.exp ζ ∈ H := by
  show 0 < (Complex.exp ζ).im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo ⟨hζ.1, hζ.2⟩)

theorem F_Sopen {Φ : SphereMap} (hΦ : Zp Φ) {ζ : ℂ} (hζ : ζ ∈ Sopen) : F Φ ζ ∈ Sopen := by
  rw [F_open]; exact (G_spec hΦ (exp_H hζ)).1

theorem F_isOpen {Φ : SphereMap} (hΦ : Zp Φ) {B : Set ℂ} (hB : IsOpen B) (hBS : B ⊆ Sopen) :
    IsOpen (F Φ '' B) := by
  have h1 : IsOpen (Complex.exp '' B) := Complex.isOpenMap_exp B hB
  have h2 := G_open hΦ h1 (by rintro _ ⟨ζ, hζ, rfl⟩; exact exp_H (hBS hζ))
  rwa [← image_comp] at h2

theorem off_edges {ζ : ℂ} (hζ : ζ ∈ Sclosed) {η : ℝ} (h : ∀ s : Side, η < |ζ.im - bankCoord s|) :
    η < ζ.im ∧ ζ.im < π - η := by
  have h1 := h .right
  have h2 := h .left
  have e1 : bankCoord .right = 0 := rfl
  have e2 : bankCoord .left = π := rfl
  rw [e1, sub_zero, abs_of_nonneg hζ.1] at h1
  rw [e2, abs_of_nonpos (by linarith [hζ.2])] at h2
  exact ⟨h1, by linarith⟩

/-- **A point sent close to the outside of the open strip is close to an edge.** -/
theorem foot_near {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ {Φ : SphereMap} {δ : ℝ} {ζ z₀ : ℂ}, Zp Φ →
    0 < δ → ζ ∈ Sclosed → Fi Φ ζ → Clr Φ δ (F Φ ζ) → z₀ ∉ Sopen → ‖F Φ ζ - z₀‖ < ρ * δ →
      ∃ s : Side, |ζ.im - bankCoord s| ≤ η := by
  obtain ⟨ρ, hρ, hρ1, H⟩ := chart_near (half_pos hη)
  refine ⟨ρ, hρ, hρ1, fun {Φ δ ζ z₀} hΦ hδ hζ hf hc hz₀ hlt => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := off_edges hζ hn
  have hB : closedBall ζ η ⊆ Sopen := fun w hw => by
    have h3 : |(w - ζ).im| ≤ η := (Complex.abs_im_le_norm (w - ζ)).trans (by rw [← dist_eq_norm]; exact hw)
    rw [Complex.sub_im, abs_le] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hE := F_isOpen hΦ isOpen_ball (ball_subset_closedBall.trans hB)
  have hcl : closure (F Φ '' ball ζ η) ⊆ F Φ '' closedBall ζ η :=
    closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall ζ η).image_of_continuousOn
      ((F_cont hΦ).mono fun w hw => ⟨Sopen_sub (hB hw), Fi_open hΦ (hB hw)⟩)).isClosed
  have hV : ball (F Φ ζ) (ρ * δ) ⊆ F Φ '' ball ζ η := by
    refine (convex_ball _ _).isPreconnected.subset_of_closure_inter_subset hE
      ⟨F Φ ζ, mem_ball_self (by positivity), ζ, mem_ball_self hη, rfl⟩ ?_
    rintro x ⟨hx, hxV⟩
    obtain ⟨w, hw, rfl⟩ := hcl hx
    refine ⟨w, mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hw) fun e => ?_), rfl⟩
    have h3 := H hΦ hδ hζ (Sopen_sub (hB hw)) hf (Fi_open hΦ (hB hw)) hc (by
      rw [← dist_eq_norm, dist_comm]; exact hxV)
    rw [← dist_eq_norm, e] at h3
    linarith
  obtain ⟨w, hw, e⟩ := hV (show z₀ ∈ ball (F Φ ζ) (ρ * δ) by rw [mem_ball, dist_comm, dist_eq_norm]; exact hlt)
  exact hz₀ (e ▸ F_Sopen hΦ (hB (ball_subset_closedBall hw)))

/-- **A small disk at the wall line lies in a small disk at an edge of the chart strip.** -/
theorem det_disk {A g d δ : ℝ} (hg : 0 ≤ g) (hδ : 0 < δ) (hδd : δ ≤ d) (hd1 : d ≤ 1) {η : ℝ}
    (hη : 0 < η) : ∃ r : ℝ, 0 < r ∧ ∀ {Φ : SphereMap} {P : Side → Prop}, Bed Φ P d (A + g + 3) →
      ∀ z₀ : ℂ, z₀ ∉ Sopen → ∃ (s : Side) (x : ℂ), x.im = bankCoord s ∧ ∀ {c : Curve}, Ok Φ P d δ A g c →
        ∀ (t : I), ∀ z ∈ win0 A, Φ (c.rep t) = logPoint z → ‖z - z₀‖ < r → enters c (ball x η) := by
  obtain ⟨ρ₁, h1, h1', H1⟩ := foot_near (show 0 < η / 3 by positivity)
  obtain ⟨ρ₂, h2, h2', H2⟩ := chart_near (show 0 < η / 3 by positivity)
  refine ⟨min ρ₁ ρ₂ * δ / 2, by positivity, fun {Φ P} hB z₀ hz₀ => ?_⟩
  have hΦ := hB.zp
  set r := min ρ₁ ρ₂ * δ / 2 with hr
  have hr1 : 2 * r ≤ ρ₁ * δ := by
    have := mul_le_mul_of_nonneg_right (min_le_left ρ₁ ρ₂) hδ.le
    rw [hr]; linarith
  have hr2 : 2 * r ≤ ρ₂ * δ := by
    have := mul_le_mul_of_nonneg_right (min_le_right ρ₁ ρ₂) hδ.le
    rw [hr]; linarith
  have hr0 : 0 < r := by positivity
  -- a point of an admissible chord, in the chart
  have key : ∀ {c : Curve}, Ok Φ P d δ A g c → ∀ (t : I), ∀ z ∈ win0 A, Φ (c.rep t) = logPoint z →
      ∃ ζ ∈ Sclosed, c.rep t = logPoint ζ ∧ Fi Φ ζ ∧ F Φ ζ = z ∧ Clr Φ δ z := fun {c} hc t z hz h => by
    have hcl := hc.clr hδd hd1 hg hB hz h
    obtain ⟨n1, n2⟩ := not_end hcl (by rw [sub_self, norm_zero]; exact hδ) hz.1 h
    obtain ⟨a1, a2⟩ := lg_spec (rep_mem hc.half.2.2 t) n1 n2
    obtain ⟨f1, f2⟩ := F_eq (Φ := Φ) hz.1 (by rw [a2]; exact h)
    exact ⟨_, a1, a2.symm, f1, f2, hcl⟩
  by_cases hex : ∃ ζ ∈ Sclosed, Fi Φ ζ ∧ Clr Φ δ (F Φ ζ) ∧ ‖F Φ ζ - z₀‖ < r
  · obtain ⟨ζ, k1, k2, k3, k4⟩ := hex
    obtain ⟨s, hs⟩ := H1 hΦ hδ k1 k2 k3 hz₀ (by linarith)
    refine ⟨s, foot s ζ, rfl, fun {c} hc t z hz h hlt => ?_⟩
    obtain ⟨ζ', a1, a2, a3, a4, -⟩ := key hc t z hz h
    have h3 := H2 hΦ hδ k1 a1 k2 a3 k3 (by
      rw [a4]
      calc ‖F Φ ζ - z‖ = ‖(F Φ ζ - z₀) - (z - z₀)‖ := by congr 1; ring
        _ ≤ ‖F Φ ζ - z₀‖ + ‖z - z₀‖ := norm_sub_le _ _
        _ < ρ₂ * δ := by linarith)
    refine ⟨ζ', ⟨a1, by show logPoint ζ' ∈ c.trace; rw [← a2]; exact N17_2Chart.rep_mem_trace c t⟩, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have h4 := norm_foot s ζ
    calc ‖ζ' - foot s ζ‖ = ‖(ζ' - ζ) + (ζ - foot s ζ)‖ := by congr 1; ring
      _ ≤ ‖ζ' - ζ‖ + ‖ζ - foot s ζ‖ := norm_add_le _ _
      _ < η := by rw [h4]; linarith
  · refine ⟨.right, 0, rfl, fun {c} hc t z hz h hlt => ?_⟩
    obtain ⟨ζ', a1, -, a3, a4, a5⟩ := key hc t z hz h
    exact absurd ⟨ζ', a1, a3, by rw [a4]; exact a5, by rw [a4]; exact hlt⟩ hex

end IGBlueprint.Lib.N10_9Fin
