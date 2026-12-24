import IGBlueprint.Lib.PrintedP1Domain
import IGBlueprint.Lib.PrintedIV1_1UniqueLaw

/-!
# Theorem 1.1 of Imaginary Geometry IV in a proper domain, without further inputs

In a proper domain, up to the exit from a window, there is a coupling with the printed
property, and two couplings with the printed property give the same law to the path and
the field.
-/

namespace IGBlueprint.PrintedIV

/-- **Theorem 1.1 in a proper domain**: existence and uniqueness of the printed coupling up
to an exit. -/
theorem printed_domain : PrintedMemberStmt ∧ PrintedUniqueStmt :=
  printed_domain_of_lift_law lift_law

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.printed_domain
