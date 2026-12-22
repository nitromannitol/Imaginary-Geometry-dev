import IGBlueprint.Lib.N43_3FinRsmBnk
import IGBlueprint.Lib.N43_3FinRsmLin

/-!
# Node 43.3: the part `MeanStep` of `RestartStep`

`mean_half`: for a flowing `k ≤ 8 / 3` and valid steps `b`, the law of the field given the complete ray `halfRay k θ b z` and
the boundary values of its mean. `meanStep : MeanStep` is the case of the left ray of the dual word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Rsm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin

/-- **The mean given a complete ray**, for all its angles. -/
theorem mean_half {k θ : ℝ} {b : Steps} {z : ℂ} (hk : flowing k) (hk' : k ≤ 8 / 3) (hb : b.valid) (hz : z ∈ H)
    (hθ : θ = π / 2) : ∃ M : HField → HField,
      GreenGiven b.law (readSigma b.law (halfRay k θ b z)) id M (fun h => H \ (halfPath k θ b z h).finiteTrace) ∧
      (∀ᵐ h ∂b.law, HarmonicDist (M h) (H \ (halfPath k θ b z h).finiteTrace)) ∧
      ∀ᵐ h ∂b.law, Rst.Post k b z (halfRay k θ b z h) (halfPath k θ b z h) (hvalue (M h)) := by
  obtain ⟨M, hg, hMh, hS, hC⟩ := exists_mean (θ := θ) hk hb hz
  have hco := ae_complement (θ := θ) hk hb hz
  have hh : ∀ᵐ h ∂b.law, HarmonicDist (M h) (H \ (halfPath k θ b z h).finiteTrace) := by
    filter_upwards [hMh, hco] with h h1 h2 using h2 ▸ h1
  refine ⟨M, N26_1Fin.greenGiven_congr hg (ae_of_all _ fun _ => rfl) hco, hh, ?_⟩
  filter_upwards [hh, ae_line hk hb hz hS, ae_grow hk hb hz hg hMh, ae_bank hk hk' hb hz hMh hC] with h h1 h2 h3 h4
  refine ⟨(N30_2Fin.HD.value (U := hWin) (N1_1.isOpen_H.sdiff (N9_8.isClosed_finiteTrace _)) sdiff_subset h1).1, h2, h3, ?_⟩
  subst hθ
  exact h4

end IGBlueprint.Lib.N43_3Fin.Rsm

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib

/-- **The law of the field given the ray and the boundary values of its mean** (43.3, the part `MeanStep`). -/
theorem meanStep : MeanStep := by
  intro K w z hK _ hz
  obtain ⟨h1, h2⟩ := N43_3Fin.dual_flowing hK
  exact Rsm.mean_half h1 (h2.trans (by norm_num)) (N43_3Fin.steps_valid K w) hz N43_3Fin.theta_left

end IGBlueprint.Lib.N43_3Fin.Rst
