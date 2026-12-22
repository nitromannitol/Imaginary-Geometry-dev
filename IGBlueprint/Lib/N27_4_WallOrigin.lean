import IGBlueprint.Lib.N27_4_SlitInverse

/-! The transition map of a cut tends to zero at the tip (Node 27.4, card 160). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem cutTransition_zero {a : Stage} (ha : InnerStage a) {s : ℝ≥0} (hs : 0 < s)
    {f : ℂ → ℂ} (hf : MapsTo f H (H \ fillH (a.track s))) {x : ℝ}
    (ht : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (a.η s))) :
    Tendsto (cutTransition a s f x) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
  obtain ⟨-, -, -, -, -, -, -, i8⟩ := slit_inverse ha hs
  have h1 : Tendsto (fun z : ℂ => z + (x : ℂ)) (𝓝[H] (0 : ℂ)) (𝓝[H] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz =>
      add_real_mem_H (x := x) hz⟩
    have h2 : Continuous fun z : ℂ => z + (x : ℂ) := continuous_id.add continuous_const
    have h3 := h2.tendsto (0 : ℂ)
    rw [zero_add] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℂ => f (z + (x : ℂ))) (𝓝[H] (0 : ℂ))
      (𝓝[H \ fillH (a.track s)] (a.η s)) :=
    tendsto_nhdsWithin_iff.2 ⟨ht.comp h1,
      eventually_mem_nhdsWithin.mono fun z hz => hf (add_real_mem_H (x := x) hz)⟩
  exact i8.comp h2

end IGBlueprint.Lib.N27_4
