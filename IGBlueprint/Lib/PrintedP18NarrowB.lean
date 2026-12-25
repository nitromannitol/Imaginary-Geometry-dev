import IGBlueprint.Lib.PrintedP18RootB
import IGBlueprint.Lib.PrintedP18WindingH
import IGBlueprint.Lib.PrintedP18RayFinal
import IGBlueprint.Lib.PrintedP18DoubleFlow
import IGBlueprint.Lib.PrintedP4AnyRoot
import IGBlueprint.Lib.PrintedP4LineContact
import IGBlueprint.Lib.PrintedP4LineGoesOn
import IGBlueprint.Lib.PrintedP4LineOnly

/-!
# IG IV, Theorem 1.8 for gaps below `π`

`theorem18Narrow` proves the typed form `Theorem18For` when the gaps between the lines from the boundary are
below `π`, without a further hypothesis. The law is proved in the half plane and in simply connected domains for
lines from the boundary and from inside, in the plane, and for lines from inside in every proper domain; stops in
any order, with the integers of the bank values where the lines are not placed absolutely. The last sentence is
proved for lines from the boundary and from inside, tips on other lines included.

The header of `PrintedP18EndB` says where the typed form is less than the print. The print puts no condition on
the gaps.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.P18

/-- **Theorem 1.8 from the law in the half plane and two pieces on the last sentence**, for any condition on
the angles. -/
theorem theorem18_of_anyStops {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : CommutationHalfPlaneAnyStopsFor Gap)
    (h4 : InHalfPlane Gap RayLastAway) (h5 : InHalfPlane Gap RayDoubleFlow) : Theorem18For Gap := by
  have hl : LastSentenceLineFor Gap := lastSentenceLineFor_of_pieces (lineGoesOn H₀) (lineOnly H₀) lineToContact
  have hS : InHalfPlane Gap Last18 := fun p q N Ω _ P _ S hS =>
    ⟨hl p q N Ω P S hS, h4 p q N Ω P S hS, h5 p q N Ω P S hS⟩
  exact ⟨⟨P18Turn.lawIntegersH_of_anyStops H₀, P18Turn.domainAnyOrder_of_anyStops H₀,
    P18Winding.windingPlane, commutationInterior⟩, hS, inDomain_of_halfPlane hS,
    lastSentenceInteriorWhole, interiorDoubleFlow⟩

/-- **Theorem 1.8 for gaps below `π`**, in the typed form of `PrintedP18EndB`. -/
theorem theorem18Narrow : Theorem18Narrow :=
  theorem18_of_anyStops commutationHalfPlaneAnyStopsNarrow_holds
    (fun _ _ _ _ _ P _ S hS => rayLastAway P S hS) rayDoubleFlow_narrow

end IGBlueprint.PrintedIV.P18
