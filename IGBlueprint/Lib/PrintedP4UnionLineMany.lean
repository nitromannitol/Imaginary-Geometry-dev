import IGBlueprint.Lib.PrintedP4UnionRuns
import IGBlueprint.Lib.PrintedP4CoverHolds

/-! IG IV, P4: the line form for runs of several lines, without the covering premise. -/

set_option autoImplicit false

namespace IGBlueprint.PrintedIV

/-- `UnionRunLineMany` holds, since `CoverShared` does. -/
theorem union_follows_line_many : UnionRunLineMany :=
  union_follows_line_many_of coverShared_holds

end IGBlueprint.PrintedIV
