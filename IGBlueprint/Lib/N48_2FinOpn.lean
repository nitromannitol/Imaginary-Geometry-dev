import IGBlueprint.Lib.N48_2FinIvl

/-!
# Node 48.2: the values of a conformal map near a point of the line

Let `b` be conformal from the half-plane into itself with a bank at the real point `x`. `cover_fin`: if `b` has a finite boundary value `y`
at `x`, then `b` takes all values near `y` near `x`. `cover_inf`: if `b` goes to infinity at `x`, then `b` takes all large values near `x`.
`along_of`: `b` does not go to infinity on an interval, if there are points outside each disk of radius `ρ` around the points of the interval
at which `b` is arbitrarily large.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Two Bank trn)
open IGBlueprint.Lib.N30_2Fin (cay cayInv cay_cayInv cayInv_cay)

variable {b : ℂ → ℂ} {x y ρ : ℝ}

theorem cay_ne_one {w : ℂ} (hw : 0 ≤ w.im) : 1 - Complex.I * w ≠ 0 := N30_2Fin.cay_den hw

theorem cover_fin (hd : DifferentiableOn ℂ b H) (hi : InjOn b H) (hm : MapsTo b H H) (hB : Bank H b x)
    (hy : Tendsto b (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ))) (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ v ∈ H, ‖v - y‖ < δ → ∃ w ∈ H, ‖w - x‖ < ρ ∧ b w = v := by
  have t : Two H id b := ⟨conf_id, hd, hi, hm⟩
  obtain ⟨-, h1, h2⟩ := t.val_spec hB
  have hc : ContinuousAt cay (y : ℂ) := (N30_2Fin.differentiableAt_cay (by simp)).continuousAt
  have := N43_5Fin.Two.neBot x
  have h3 : t.val x = cay y := by
    refine tendsto_nhds_unique h1 ((hc.tendsto.comp hy).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw using (trn_id b (hm hw)).symm
  obtain ⟨δ, hδ, h4⟩ := h2 ρ hρ
  rw [h3] at h4
  obtain ⟨δ', hδ', h5⟩ := Metric.continuousAt_iff.1 hc δ hδ
  refine ⟨δ', hδ', fun v hv hvy => ?_⟩
  obtain ⟨w, ⟨hw, hwx⟩, he⟩ := h4 ⟨h5 (by rwa [dist_eq_norm]), mem_ball_zero_iff.2 (N30_2Fin.norm_cay_lt hv)⟩
  refine ⟨w, hw, by rwa [mem_ball_iff_norm] at hwx, ?_⟩
  rw [trn_id b (hm hw)] at he
  exact N30_2Fin.injOn_cay (hm hw) hv he

theorem cay_far {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℝ, 0 < M ∧ ∀ v ∈ H, M < ‖v‖ → ‖cay v - (-1)‖ < δ := by
  refine ⟨2 / δ + 1, by positivity, fun v hv hM => ?_⟩
  have h0 := cay_ne_one (le_of_lt hv)
  have h1 : cay v - (-1) = 2 / (1 - Complex.I * v) := by unfold cay; field_simp; ring
  have h2 : ‖v‖ - 1 ≤ ‖1 - Complex.I * v‖ := by
    have h3 := norm_sub_norm_le (Complex.I * v) 1
    rw [norm_mul, Complex.norm_I, one_mul, norm_one, norm_sub_rev] at h3
    exact h3
  have h3 : 2 / δ < ‖1 - Complex.I * v‖ := by linarith
  have h4 : 0 < 2 / δ := by positivity
  rw [h1, norm_div, Complex.norm_ofNat, div_lt_iff₀ (h4.trans h3)]
  rw [div_lt_iff₀ hδ] at h3
  linarith

theorem cover_inf (hd : DifferentiableOn ℂ b H) (hi : InjOn b H) (hm : MapsTo b H H) (hB : Bank H b x)
    (hy : Tendsto (fun w => ‖b w‖) (𝓝[H] (x : ℂ)) atTop) (hρ : 0 < ρ) :
    ∃ M : ℝ, ∀ v ∈ H, M < ‖v‖ → ∃ w ∈ H, ‖w - x‖ < ρ ∧ b w = v := by
  have t : Two H id b := ⟨conf_id, hd, hi, hm⟩
  obtain ⟨-, h1, h2⟩ := t.val_spec hB
  have := N43_5Fin.Two.neBot x
  have h3 : t.val x = -1 := by
    refine tendsto_nhds_unique h1 (Metric.tendsto_nhds.2 fun δ hδ => ?_)
    obtain ⟨M, -, hM⟩ := cay_far hδ
    filter_upwards [self_mem_nhdsWithin, hy.eventually_gt_atTop M] with w hw h4
    rw [trn_id b (hm hw), dist_eq_norm]
    exact hM _ (hm hw) h4
  obtain ⟨δ, hδ, h4⟩ := h2 ρ hρ
  rw [h3] at h4
  obtain ⟨M, -, hM⟩ := cay_far hδ
  refine ⟨M, fun v hv hvM => ?_⟩
  obtain ⟨w, ⟨hw, hwx⟩, he⟩ := h4 ⟨by rw [mem_ball_iff_norm]; exact hM v hv hvM, mem_ball_zero_iff.2 (N30_2Fin.norm_cay_lt hv)⟩
  refine ⟨w, hw, by rwa [mem_ball_iff_norm] at hwx, ?_⟩
  rw [trn_id b (hm hw)] at he
  exact N30_2Fin.injOn_cay (hm hw) hv he

theorem along_of {I : Set ℝ} (hd : DifferentiableOn ℂ b H) (hi : InjOn b H) (hm : MapsTo b H H) (hB : ∀ x ∈ I, Bank H b x)
    (hf : ∀ x ∈ I, ∃ ρ > 0, ∀ M : ℝ, ∃ v ∈ H, M < ‖v‖ ∧ ∀ w ∈ H, ‖w - x‖ < ρ → b w ≠ v) : Along b I := by
  refine ⟨hd, hi, hm, hB, fun x hx h => ?_⟩
  obtain ⟨ρ, hρ, h1⟩ := hf x hx
  obtain ⟨M, hM⟩ := cover_inf hd hi hm (hB x hx) h hρ
  obtain ⟨v, hv, h2, h3⟩ := h1 M
  obtain ⟨w, hw, h4, h5⟩ := hM v hv h2
  exact h3 w hw h4 h5

end IGBlueprint.Lib.N48_2Fin
