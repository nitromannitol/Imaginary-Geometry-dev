import IGBlueprint.Lib.N29_1InteriorCover

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N29_1

open IGBlueprint RadSew SW

/-- The traced window event with the open half-plane property of its chordal trace. -/
def WinTracedInterior (W : Angle) (s : ℝ≥0) (T x : ℝ) : Prop :=
  ∀ θ : ℝ → ℝ, θ 0 = x →
    (∀ r ∈ Icc 0 T, HasDerivWithinAt θ (Real.cot ((θ r - shiftW W s r.toNNReal) / 2)) (Icc 0 T) r) →
    (∀ r ∈ Icc 0 T, Real.sin ((θ r - shiftW W s r.toNNReal) / 2) ≠ 0) →
    ∃ A C u : ℝ → ℝ, IsWindow (shiftW W s) T θ A C u ∧
      chordDriver A C θ (shiftW W s) u T 0 = 0 ∧
      ∃ η : ℝ → ℂ, InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ (shiftW W s) u T) (u T) η ∧
        ContinuousOn η (Icc 0 (u T)) ∧ ∀ v ∈ Ioc 0 (u T), η v ∈ QuantumZipper.H

variable {W : Angle} (hW : Continuous W)
include hW

/-- A short rational window has its radial tip in the open disk whenever the
corresponding chordal trace stays in the half-plane. -/
theorem window_step_interior (V : Angle)
    (htr : ∀ s T x : ℚ, 0 ≤ s → 0 < T → AvoidsMod x (V (s : ℝ).toNNReal) →
      WinTracedInterior W (s : ℝ).toNNReal T x)
    {s τ : ℚ} (hs : 0 ≤ s) (hτ : 0 < τ) (hτ2 : (τ : ℝ) ≤ π / 16)
    (hcl : ∀ r ∈ Icc (0 : ℝ) τ,
      |W ((s : ℝ).toNNReal + r.toNNReal) - W (s : ℝ).toNNReal| < π / 8) :
    ∀ r : ℝ≥0, (r : ℝ) ≤ τ →
      diskGenerated (shiftW W (s : ℝ).toNNReal) r ∧
      (0 < r → radialTip (shiftW W (s : ℝ).toNNReal) r ∈ D) := by
  set s' : ℝ≥0 := (s : ℝ).toNNReal
  set W' := shiftW W s'
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hW'c : ContinuousOn (fun r : ℝ => W' r.toNNReal) (Icc 0 (τ : ℝ)) :=
    (continuous_toNNReal_comp (continuous_shiftW hW s')).continuousOn
  have hpi := Real.pi_pos
  obtain ⟨x, hx1, hx2, hxv⟩ := exists_rat_avoids
    (show W s' - π - π / 8 < W s' - π + π / 8 by linarith) (by linarith) (V s')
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
  obtain ⟨A, C, u, hwin, hc0, η, hη, hηc, hηH⟩ := htr s τ x hs hτ hxv θ hθ0 hpole hsep
  intro r hr
  exact ⟨hwin.diskGenerated_of_window hc0 hη hηc hτ0 hr,
    fun hr0 => RadialChordal.IsWindow.radialTip_mem_D hwin hc0 hη hηc hηH hr0 hr⟩

end IGBlueprint.Lib.N29_1
