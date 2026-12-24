import IGBlueprint.S28Graph
import IGBlueprint.S31InverseData

/-!
# Imaginary Geometry IV, Theorem 1.10, proper domain: the field determines the lines

The second direction of the printed sentence, by node 28.4. Any angle, any `κ`,
any domain and any mean for which `denseRays` holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint

theorem p6a_lines {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (k θ : ℝ) (h : Ω → Fld U) :
    ∀ (z : ℕ → ℂ) (γ : Ω → ℕ → Ray), denseRays P m k θ z h γ →
      Recovers P h (fun x => geometries U z (γ x)) := by
  exact fun z γ hd => (n28_4 k θ (Background.proper U m) P z h γ hd.2.2).1

end IGBlueprint
