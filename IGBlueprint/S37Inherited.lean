import IGBlueprint.Inherited
import IGBlueprint.Lib.N37_3Finish

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 37.3. Use l = −hL/λ−1, r = hR/λ−1. With previous jumps
transported to V−W on each side, the central two values in the
surviving chart are −λ,λ. -/
theorem n37_3 (d : RootData) (u : ℂ → ℝ) (hd : d.valid u) :
    d.graph u (d.version u) ∧
    ∀ (N : Nest) (e : RootData) (v : ℂ → ℝ), N.valid →
      N.outer.flat ⊆ d.I → N.outer.flat ⊆ e.I → e.valid v →
      d.k = e.k → d.l = e.l → d.r = e.r →
      ∃ G, atOpening N d.k d.word G ∧
        (∀ᵐ h ∂gffLaw hWin u, G (restrictField N.middle.inside h) =
          d.edge (d.version u h) N.inner) ∧
        ∀ᵐ h ∂gffLaw hWin v, G (restrictField N.middle.inside h) =
          e.edge (e.version v h) N.inner := by
  exact Lib.N37_3Ed.n37_3_of_core Lib.N37_3Cy.inherited_core d u hd

end IGBlueprint
