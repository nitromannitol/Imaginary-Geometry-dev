import IGBlueprint.Lib.PrintedIV1_1Unique
import IGBlueprint.Lib.PrintedIV1_1UniqueSame
import IGBlueprint.Lib.PrintedIV1_1UniqueMember

/-!
# Theorem 1.1 of Imaginary Geometry IV in a proper domain

The coupling named by `exitJoint` has the printed property, and two couplings with the printed
property give the same law to the path and the field.

The one input which is not proved here is the named hypothesis `LiftLawStmt`: at every stop some
number of full turns, added to the normalised lift, gives a path whose flow line boundary values
describe the law of the field, given that path.
-/

namespace IGBlueprint.PrintedIV

/-- Existence and uniqueness of the printed coupling up to an exit, from the first lift statement. -/
theorem printed_domain_of_lift_law (law : LiftLawStmt) : PrintedMemberStmt ∧ PrintedUniqueStmt :=
  ⟨printed_member, printed_unique law (Same.lift_same_of_law law)⟩

end IGBlueprint.PrintedIV
