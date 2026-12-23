import IGBlueprint.Lib.N79_1RulRayOne
import IGBlueprint.Lib.N79_1RulRaiTop

/-!
# `RayStep` from its parts

`rayStep_of`: `CarryStep`, `SidesStep` and `PickStep` give `RayStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Ray

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai

/-- **`RayStep` from its three parts.** -/
theorem rayStep_of (hC : CarryStep) (hS : SidesStep) (hP : PickStep) : Rai.RayStep := by
  intro p hp hL I hI hs hm second E hE M hM
  have hprob : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have key : ∀ᵐ h ∂I.gaussian p, ∀ D : Data, D.ok I → ∃ g : ℂ → ℝ, Sides p I (!second) (D.ray p I (!second) h) g ∧
      (line p I second h ∈ E → line p I second h ∈ Law.lands I second →
        Carries (off I (line p I second h)) (off I (D.ray p I (!second) h)) (hvalue (M h)) g) := by
    refine ae_all_iff.2 fun D => ?_
    by_cases hD : D.ok I
    · obtain ⟨N, h1, h2⟩ := hS p hp hL I hI hs hm second D hD
      filter_upwards [h2, carry_line hC hI hprob hM (Eventually.of_forall fun h => off_le I _) h1] with h h3 h4 _
      exact ⟨_, h3, h4⟩
    · exact Eventually.of_forall fun h h' => absurd h' hD
  have hln : NullMeasurableSet {h | line p I second h ∈ Law.lands I second} (I.gaussian p) :=
    (aemeasurable_line (hL I hI hs)).nullMeasurableSet_preimage (N1_1.measurable_finish (receiveStep I hI (!second)))
  have pick := (ae_restrict_iff'₀ hln).1 (hP p hp hL I hI hs hm second)
  have graph := (ae_restrict_iff'₀ hln).1 (N79_1RulHld.held_graph hI (hL I hI hs) (receiveStep I hI (!second)))
  filter_upwards [key, pick, graph] with h k1 k2 k3 hhE hhl t ht hst
  obtain ⟨D, hD, u, v, τ, h0, h1, h2, h3, hA⟩ := k2 hhl t ht hst
  obtain ⟨g, g1, g2⟩ := k1 D hD
  obtain ⟨n, hn⟩ := level_of_ray hI (N79_1RulOrd.graph_of hI.2.2.2.1 (k3 hhl)) h0 h3 hA (u' := (u + t) / 2) (v' := (t + v) / 2)
    (by linarith) (by linarith) (by linarith) g1 (g2 hhE hhl)
  exact ⟨_, _, n, by linarith, by linarith, by linarith, by linarith, hn⟩

end IGBlueprint.Lib.N79_1Rul.Ray
