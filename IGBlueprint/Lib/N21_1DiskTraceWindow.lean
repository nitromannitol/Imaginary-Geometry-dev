import IGBlueprint.Lib.N21_1PairTraceCover

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ENNReal Classical

namespace IGBlueprint.Lib.RadSew

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW

variable {W : Angle} (hW : Continuous W)
include hW

/-- A short interval with uniformly small driver variation admits a
traced chart window avoiding all labelled marks at its start. This is
the chart witness used by the generation cover. -/
theorem window_step_word_chart {ι : Type} [Fintype ι] (V : ι → Angle)
    {s τ : ℚ} (htr : ∀ x : ℚ, (∀ i, AvoidsMod x (V i (s : ℝ).toNNReal)) →
       WinTracedE W (s : ℝ).toNNReal τ x) (hs : 0 ≤ s) (hτ : 0 < τ) (hτ2 : (τ : ℝ) ≤ π / 16)
    (hcl : ∀ r ∈ Icc (0 : ℝ) τ,
      |W ((s : ℝ).toNNReal + r.toNNReal) - W (s : ℝ).toNNReal| < π / 8) :
    ∃ θ A C u : ℝ → ℝ, IsWindow (shiftW W (s:ℝ).toNNReal) (τ:ℝ) θ A C u ∧
      chordDriver A C θ (shiftW W (s:ℝ).toNNReal) u (τ:ℝ) 0=0 ∧
      ∃ η : ℝ → ℂ, InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ (shiftW W (s:ℝ).toNNReal) u (τ:ℝ)) (u (τ:ℝ)) η ∧
        ContinuousOn η (Icc 0 (u (τ:ℝ))) := by
  set s' : ℝ≥0 := (s : ℝ).toNNReal
  set W' := shiftW W s'
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hW'c : ContinuousOn (fun r : ℝ => W' r.toNNReal) (Icc 0 (τ : ℝ)) :=
    (continuous_toNNReal_comp (continuous_shiftW hW s')).continuousOn
  have hpi := Real.pi_pos
  obtain ⟨x, hx1, hx2, hxv⟩ := exists_rat_avoids_all
    (show W s' - π - π / 8 < W s' - π + π / 8 by linarith) (by linarith) (fun i => V i s')
  have hx : |(x : ℝ) - (W s' - π)| < π / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := pole_exists hτ0.le hW'c hk (x : ℝ)
  have hθb : ∀ r ∈ Icc (0 : ℝ) τ, |θ r - x| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) τ, 1 / 2 ≤ Real.sin ((W' r.toNNReal - θ r) / 2) := by
    intro r hr
    apply sin_ge_half
    have h1 := hcl r hr
    have h2 := hθb r hr
    have e : W' r.toNNReal - θ r - π =
        (W (s' + r.toNNReal) - W s') + ((W s' - π) - x) + (x - θ r) := by
      simp only [W', shiftW]; ring
    rw [e]
    calc |(W (s' + r.toNNReal) - W s') + ((W s' - π) - x) + (x - θ r)|
        ≤ |W (s' + r.toNNReal) - W s'| + |(W s' - π) - x| + |x - θ r| := abs_add_three _ _ _
      _ < π / 8 + π / 8 + π / 8 := by
          rw [abs_sub_comm ((W s' - π)) x, abs_sub_comm (x : ℝ) (θ r)]
          linarith
      _ = 3 * π / 8 := by ring
  have hpole := pole_of_clamp (W := W') hθd hsepk
  have hsep : ∀ r ∈ Icc (0 : ℝ) τ, Real.sin ((θ r - W' r.toNNReal) / 2) ≠ 0 := by
    intro r hr
    rw [show (θ r - W' r.toNNReal) / 2 = -((W' r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
    have := hsepk r hr
    intro h; linarith
  obtain ⟨A, C, u, hwin, hc0, η, hη, hηc⟩ := htr x hxv θ hθ0 hpole hsep
  exact ⟨θ,A,C,u,hwin,hc0,η,hη,hηc⟩

end IGBlueprint.Lib.RadSew
