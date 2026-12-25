import IGBlueprint.Lib.PrintedP17InteriorArcs
import IGBlueprint.Lib.PrintedP17BdrySep
import IGBlueprint.Lib.PrintedP17NoSep

/-!
# The interaction part of Theorem 1.7, its premises put in

`flow_line_interaction_end` has five premises. Each of them is a theorem of the imported files.
For two starts on the real line, at most one crossing is claimed only under `NarrowGap`.
-/

namespace IGBlueprint.PrintedIV.Domain

/-- The end statements of `PrintedP17End` hold, with no premise left. -/
theorem flow_line_interaction_holds :
    RuleEndHalfPlane ∧ RuleEndDomain ∧ RuleEndFree ∧ SegmentEndHalfPlane ∧ SegmentEndDomain :=
  flow_line_interaction_end interiorArcs boundaryNoSeparate interiorEveryPoint
    (interiorNoSeparate_of interiorEveryPoint) mixedNoSeparate

end IGBlueprint.PrintedIV.Domain
