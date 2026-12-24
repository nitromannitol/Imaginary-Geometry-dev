import IGBlueprint.Lib.PrintedP4Theorem18
import IGBlueprint.Lib.P4R1DKnown
import IGBlueprint.Lib.PrintedP4R1DAny
import IGBlueprint.Lib.PrintedP4UnionValuesMany
import IGBlueprint.Lib.PrintedP4UnionRuns

/-!
# IG IV, Theorem 1.8, from two statements

`theorem_1_8_of_two` gives the theorem for interior starts and the case of starts on the real line and
inside, from two statements which are not proved here:

* `CoverShared`: every visit of a boundary line to the domain is joined by a ray from the dense list,
  which follows the line;
* `OneSidedEndsMany`: at all stops at once, the ends of the components of the complement of the traces
  are one-sided, except for finitely many.

The second case is `CommutationHalfPlaneNarrow`: for two or more boundary lines the gap of the angles
is less than π for every pair. Nothing is claimed for wider gaps.

`PrintedP4OneSided` and `PrintedP4OneSidedMany` are imported for the definitions in the statement
`OneSidedEndsMany`; the theorems there which are still typed with `sorry` are not used.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.PrintedIV

/-- **The mean is known to the record**, from the one-sided finiteness. -/
theorem union_mean_known_of_ends (hends : IGBlueprint.Lib.P4R1D.OneSidedEndsMany) : UnionMeanKnown :=
  union_mean_known_of_std
    (IGBlueprint.Lib.P4R1D.union_mean_known_std_of @union_law_many @union_values_many hends)

/-- **IG IV, Theorem 1.8**: interior starts, and boundary starts with narrow gaps between boundary
lines, from the covering of a boundary line by rays and the one-sided finiteness. -/
theorem theorem_1_8_of_two (hcov : CoverShared) (hends : IGBlueprint.Lib.P4R1D.OneSidedEndsMany) :
    CommutationInterior ∧ CommutationHalfPlaneNarrow :=
  theorem_1_8_of (union_mean_known_of_ends hends) @union_values_many union_follows_ray_many
    (union_follows_line_many_of hcov)

end IGBlueprint.PrintedIV
