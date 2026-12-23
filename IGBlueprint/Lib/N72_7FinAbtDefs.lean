import IGBlueprint.Lib.N72_7FinAbvDefs
import IGBlueprint.Lib.N72_7FinAbtCht

/-!
# Node 72.7, `AbvTurn`: the parts

`F` is the lifted chart at a time `v` before the collision `T`; the access of the tip at `T` is the point `coverStep W v T (W T)` of the closed half-plane.
* `AbtNul`: the left wall of the new band is not on the line near its end. (Above the critical weight; at the critical weight it is false.)
* `AbtSheet`: if the tip lands at the boundary of the domain at the time `v`, then beyond all marks, on the sheet of the last mark.
* `AbtField`: on a free arc of that sheet the passage field with the argument `aa` has the boundary value `beta`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T rad)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N23_1Fin (coverStep)

/-- **The contacts with the line are thin.** Points of the open half-plane on the left wall come up to its end. -/
def AbtNul : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) →
  ∀ d : ConeCollision, d.record p x → glued d p x → N72_3Fin.Rec4.Rt p d → realPt 0 ∈ closure ((d.walls .left).trace ∩ half)

/-- **The sheet of the landing.** -/
def AbtSheet : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → ∀ v : ℚ≥0, (v : ℝ≥0) < T p r →
  (coverStep r.W v (T p r) (r.W (T p r))).im = 0 → (∀ i : (markedWord p).Idx, r.V i v ≤ (coverStep r.W v (T p r) (r.W (T p r))).re) ∧
    (coverStep r.W v (T p r) (r.W (T p r))).re ≤ r.W v + 2 * π

/-- **The boundary value.** -/
def AbtField : Prop := ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, ∀ (v : ℚ≥0) (y ρ : ℚ) (m : ℤ) (f : SphereMap), (v : ℝ≥0) < T p x.1 →
  Near p x v ((y : ℝ) + 2 * π * m) ρ f →
    (∀ θ ∈ Icc ((y : ℝ) + 2 * π * m - ρ) ((y : ℝ) + 2 * π * m + ρ), (∀ i : (markedWord p).Idx, x.1.V i v < θ) ∧ θ < x.1.W v + 2 * π) →
      boundaryValue (passageField p x f (aa x.1.W v ((y : ℝ) + 2 * π * m) ρ)) (Ioo (-(1 / 2)) (1 / 2)) (beta p)

end IGBlueprint.Lib.N72_7Fin.Abt
