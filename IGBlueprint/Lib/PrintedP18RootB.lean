import IGBlueprint.Lib.PrintedP18EndB
import IGBlueprint.Lib.PrintedP18Winding
import IGBlueprint.Lib.PrintedP18Whole
import IGBlueprint.Lib.PrintedP4Theorem18

/-!
# IG IV, Theorem 1.8: what is left

`theorem18_of_pieces` with the proved pieces put in: the law in the plane and in proper domains, and the last
sentence for lines from inside in every background. The hypotheses are the pieces which are not proved here.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.P18

/-- **Theorem 1.8 from the pieces which are left.** -/
theorem theorem18_of_rest {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (hlaw : CommutationHalfPlaneAnyOrderFor Gap)
    (h1 : InHalfPlane Gap LineGoesOn) (h2 : InHalfPlane Gap LineOnly) (h3 : LineToContact)
    (h4 : InHalfPlane Gap RayLastAway) (h5 : InHalfPlane Gap RayDoubleFlow)
    (h7 : InteriorDoubleFlow) :
    Theorem18For Gap :=
  theorem18_of_pieces hlaw P18Winding.windingPlane commutationInterior h1 h2 h3 h4 h5
    lastSentenceInteriorWhole h7

end IGBlueprint.PrintedIV.P18
