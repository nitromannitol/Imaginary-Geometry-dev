import IGBlueprint.Lib.PrintedP4UnionMany
import IGBlueprint.Lib.PrintedP4BankedIn
import IGBlueprint.Lib.N43_4FinSlt

/-!
# A sampled ray has no time on the boundary

The passage of a ray is made of its live times, those before the exit from some window compactly inside the
half plane. So the ray's first point on the real line is not a point of the passage.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

/-- Every point of the passage of a sampled ray is in the open half plane. -/
theorem ray_sample_inside {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k θ : ℝ} {z : ℂ} (hk : flowing k)
    (b : Steps) (hb : b.valid) {h : Ω → HField} {γ : Ω → Ray}
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, ∀ r ∈ (Passage.ray hWin z (γ ω) k θ).I, (Passage.ray hWin z (γ ω) k θ).pos r ∈ H := by
  filter_upwards [ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
    (IGBlueprint.Lib.N28_4Fin.good hk) hk.2 (IGBlueprint.Lib.N43_1Fin.half_fits (k := k) hb) hγ] with ω hx r hr
  obtain ⟨n, h1, -, h2⟩ := hx.at_live hr
  have h3 := hx.walks.inside n r h1
  rw [← h2 r le_rfl] at h3
  rw [show (Passage.ray hWin z (γ ω) k θ).pos r = _ from hx.pos_eq hr]
  exact IGBlueprint.Lib.N25_1Fin.mem_around.1 h3

end IGBlueprint.PrintedIV
