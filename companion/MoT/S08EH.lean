import MoT.S08EF

/-!
# Piece 8e, part H: the wall incident to the closing point

`Cut.chart_of`: the chart `F` in the current disk is determined by `Φ_{-v} ∘ F = exp ∘ Ψ`.
`Chart.closing_low`, `Chart.closing_up`: just before `v₁` a point of the future arc is the image of exactly one boundary point of the strip.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real NNReal

namespace MoT.S08E
open Anc7 Anc8 S08C S08D

variable {a : PlaneRay} {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} {v : ℝ} {F : ℂ → ℂ}

theorem Cut.chart_of (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v)
    (hF : ∀ z ∈ S, F z ∈ D ∧ rayChart a (-v) (F z) = Complex.exp (Ψ z)) : Chart a Ψ v F := by
  obtain ⟨G, h1, h2, h3, h4⟩ := C.exists_F
  have h : EqOn F G S := fun z hz => by
    refine inj_D C.ext (hF z hz).1 (h3 hz) ?_
    have h5 := (hF z hz).2
    rw [Cut.rayChart_eq] at h5
    have h6 : value (a.inv v (pt (F z))) = E Ψ z := by
      rw [E, Complex.exp_neg, ← h5, inv_inv]
    rw [h4 z hz, ← h6]
    cases h7 : a.inv v (pt (F z)) with
    | none =>
      rw [h7] at h6
      exact absurd h6.symm (Complex.exp_ne_zero _)
    | some p => rfl
  exact ⟨h1.congr h, h2.congr h.symm, h3.congr h.symm, fun z hz => by rw [h hz]; exact h4 z hz⟩

namespace Chart
variable (B : Chart a Ψ v F) (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v)
include B C

/-- A limit of the chart along a filter where the component goes to `a.η r`, `r ≠ τ`, is not the point of the future arc at time `τ`. -/
theorem not_tip {τ r : ℝ} (hτ : τ ∈ Ioo v (max s₁ u₁)) (hr : r < max s₁ u₁) (hne : r ≠ τ) {𝓛 : Filter ℂ} [𝓛.NeBot] (hS : S ∈ 𝓛)
    (hE : Tendsto (E Ψ) 𝓛 (𝓝 (a.η r))) (hF : Tendsto F 𝓛 (𝓝 ((a.inward v).tip (τ - v).toNNReal))) : False := by
  have hc : ContinuousAt (fun ζ => a.inv v (pt ζ)) ((a.inward v).tip (τ - v).toNNReal) :=
    (C.ext.1.2.2.2.1.continuousAt (IsOpen.mem_nhds C.ext.1.1.1 (mem_image_of_mem pt (C.tip_mem hτ)))).comp OnePoint.continuous_coe.continuousAt
  have h1 := hc.tendsto.comp hF
  rw [C.inv_tip hτ.1.le] at h1
  have h2 : Tendsto (fun z => pt (E Ψ z)) 𝓛 (𝓝 (pt (a.η r))) := (OnePoint.continuous_coe.tendsto _).comp hE
  have h3 : a.η τ = a.η r := OnePoint.coe_injective
    (tendsto_nhds_unique (h1.congr' (mem_of_superset hS fun z hz => B.val z hz)) h2)
  have hg : τ ∈ Ioo (max s₀ u₀) (max s₁ u₁) := ⟨C.mem.1.trans hτ.1, hτ.2⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact C.fresh hg h h3.symm
  · exact C.fresh ⟨hg.1.trans h, hr⟩ h h3

/-- The ends of the strip do not go to the point of the future arc at a time after `min s₁ u₁`. -/
theorem ends_ne {τ : ℝ} (hτ : τ ∈ Ioo v (max s₁ u₁)) (hm : min s₁ u₁ < τ) :
    ¬ Tendsto F endPos (𝓝 ((a.inward v).tip (τ - v).toNNReal)) ∧ ¬ Tendsto F endNeg (𝓝 ((a.inward v).tip (τ - v).toNNReal)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := (start_lt C).1.trans hτ.1
    exact B.not_tip C hτ (h0.trans hτ.2) h0.ne S_mem_endPos C.E_pos h
  · have h1 : a.η s₁ = a.η (min s₁ u₁) := by
      rcases le_total s₁ u₁ with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]; exact (pair_eta C.exp C.cons.second).symm
    exact B.not_tip C hτ (hm.trans hτ.2) hm.ne S_mem_endNeg (h1 ▸ C.E_neg) h

/-- **The closing wall is the lower one.** -/
theorem closing_low (hlt : u₁ < s₁) {τ : ℝ} (hτ : τ ∈ Ioo (max v u₁) s₁) :
    Tendsto F (edge (x₁ τ) 0) (𝓝 ((a.inward v).tip (τ - v).toNNReal)) ∧
      (∀ X, Tendsto F (edge X 0) (𝓝 ((a.inward v).tip (τ - v).toNNReal)) → X = x₁ τ) ∧
      ∀ X, ¬ Tendsto F (edge X π) (𝓝 ((a.inward v).tip (τ - v).toNNReal)) := by
  have hv := (le_max_left _ _).trans_lt hτ.1
  have hu := (le_max_right _ _).trans_lt hτ.1
  have hmax : max s₁ u₁ = s₁ := max_eq_left hlt.le
  have hI : τ ∈ Ioo v (max s₁ u₁) := ⟨hv, by rw [hmax]; exact hτ.2⟩
  refine ⟨B.low_tip C ⟨(start_lt C).1.trans hv, hτ.2⟩ hv, fun X h => ?_, fun X h => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Runs.exists_eq C.ch.run₁ X
    by_contra hne
    exact B.not_tip C hI (by rw [hmax]; exact hs.2) (fun e => hne (by rw [e])) (S_mem_edge _ _) (C.E_low hs) h
  · obtain ⟨u, hu', rfl⟩ := Runs.exists_eq C.ch.run₂ X
    exact B.not_tip C hI (hu'.2.trans_le (le_max_right _ _)) (hu'.2.trans hu).ne (S_mem_edge _ _) (C.E_up hu') h

/-- **The closing wall is the upper one.** -/
theorem closing_up (hlt : s₁ < u₁) {τ : ℝ} (hτ : τ ∈ Ioo (max v s₁) u₁) :
    Tendsto F (edge (x₂ τ) π) (𝓝 ((a.inward v).tip (τ - v).toNNReal)) ∧
      (∀ X, Tendsto F (edge X π) (𝓝 ((a.inward v).tip (τ - v).toNNReal)) → X = x₂ τ) ∧
      ∀ X, ¬ Tendsto F (edge X 0) (𝓝 ((a.inward v).tip (τ - v).toNNReal)) := by
  have hv := (le_max_left _ _).trans_lt hτ.1
  have hu := (le_max_right _ _).trans_lt hτ.1
  have hmax : max s₁ u₁ = u₁ := max_eq_right hlt.le
  have hI : τ ∈ Ioo v (max s₁ u₁) := ⟨hv, by rw [hmax]; exact hτ.2⟩
  refine ⟨B.up_tip C ⟨(start_lt C).2.trans hv, hτ.2⟩ hv, fun X h => ?_, fun X h => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Runs.exists_eq C.ch.run₂ X
    by_contra hne
    exact B.not_tip C hI (by rw [hmax]; exact hs.2) (fun e => hne (by rw [e])) (S_mem_edge _ _) (C.E_up hs) h
  · obtain ⟨u, hu', rfl⟩ := Runs.exists_eq C.ch.run₁ X
    exact B.not_tip C hI (hu'.2.trans_le (le_max_left _ _)) (hu'.2.trans hu).ne (S_mem_edge _ _) (C.E_low hu') h

end Chart
end MoT.S08E
