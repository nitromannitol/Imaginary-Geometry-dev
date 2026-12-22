import IGBlueprint.Lib.N25_6GroundedRepresentative
import IGBlueprint.Lib.N25_6TerminalMatchBanks
import IGBlueprint.Lib.N22_1SeamPlateau

/-! 27.1: a plateau around a compact cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6
open scoped N25Bank

theorem CutPlateau {U : Window} {K : Set ℂ} (hc : IsCompact K) (hk : K ⊆ points U) :
    ∃ ψ : ℂ → ℝ, plateau K U ψ 1 ∧
      (∀ p ∈ K, ∀ᶠ z in 𝓝 p, ψ z = 1) ∧ (∀ p ∉ points U, ∀ᶠ z in 𝓝 p, ψ z = 0) := by

  obtain ⟨b, hb, hbU⟩ := hc.exists_thickening_subset_open U.isOpen hk
  obtain ⟨ψ, hψ, h1, h0⟩ := N22_1.exists_seam_plateau (K := K) (L := K) hc subset_rfl (U := U)
    (a := b/4) (b := b/2) (by linarith) (by linarith)
    ((thickening_mono (by linarith) K).trans hbU)
  refine ⟨ψ, hψ, fun p hp => ?_, fun p hp => ?_⟩
  · filter_upwards [isOpen_thickening.mem_nhds
      (self_subset_thickening (by linarith : 0 < b/4) K hp)] with z hz
    exact h1 hz
  · have hpc : p ∉ cthickening (b/2) K := fun h =>
      hp (hbU (cthickening_subset_thickening' hb (by linarith) K h))
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hpc] with z hz
    exact h0 hz

end IGBlueprint.Lib.N27_1
