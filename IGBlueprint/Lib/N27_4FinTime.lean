import IGBlueprint.Lib.N27_4FinPmap

/-!
# Node 27.4: two parametrisations of one line

`clock_of_trace`: a proper simple path that runs inside another one from the same start is an
increasing reparametrisation of it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

theorem far_embedding {X : ℝ≥0 → ℂ} (hX : Continuous X) (hXi : Function.Injective X)
    (hXf : Tendsto (fun s => ‖X s‖) atTop atTop) : Topology.IsClosedEmbedding X := by
  have h1 : IsProperMap X := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hX, ?_⟩
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded]
    exact hXf.mono_left cocompact_le_atTop
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hX hXi h1.isClosedMap

theorem clock_of_trace {X Y : ℝ≥0 → ℂ} (hX : Continuous X) (hXi : Function.Injective X)
    (hXf : Tendsto (fun s => ‖X s‖) atTop atTop) (hY : Continuous Y) (hYi : Function.Injective Y)
    (hYf : Tendsto (fun s => ‖Y s‖) atTop atTop) (h0 : Y 0 = X 0) (hsub : ∀ s, ∃ t, Y s = X t) :
    ∃ ρ : ℝ≥0 → ℝ≥0, StrictMono ρ ∧ ρ 0 = 0 ∧ Function.Surjective ρ ∧ ∀ s, Y s = X (ρ s) := by
  choose ρ hρ using hsub
  have hE := far_embedding hX hXi hXf
  have hc : Continuous ρ := by
    rw [hE.isEmbedding.continuous_iff]
    exact hY.congr hρ
  have hi : Function.Injective ρ := fun s t h => hYi (by rw [hρ s, hρ t, h])
  have hz : ρ 0 = 0 := hXi (by rw [← hρ, h0])
  have hm : StrictMono ρ := by
    rcases hc.strictMono_of_inj hi with h | h
    · exact h
    · have h1 := h (show (0 : ℝ≥0) < 1 from one_pos)
      rw [hz] at h1
      exact absurd h1 (not_lt.2 bot_le)
  refine ⟨ρ, hm, hz, fun t => ?_, hρ⟩
  obtain ⟨s, hs⟩ : ∃ s, t ≤ ρ s := by
    by_contra hcon
    push Not at hcon
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hX.continuousOn
    obtain ⟨s, hs⟩ := (hYf.eventually (eventually_gt_atTop C)).exists
    rw [hρ] at hs
    exact absurd (hC _ ⟨bot_le, (hcon s).le⟩) (not_le.2 hs)
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ s from bot_le) hc.continuousOn
    ⟨by rw [hz]; exact bot_le, hs⟩
  exact ⟨r, hr⟩

end IGBlueprint.Lib.N27_4Fin
