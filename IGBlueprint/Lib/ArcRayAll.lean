import IGBlueprint.Lib.ArcRayA2
import IGBlueprint.Lib.ArcRayB
import IGBlueprint.Lib.ArcRayC
import IGBlueprint.Lib.ArcRayD

/-! # Every simple arc from 0 is an initial piece of a canonical ray

The pieces of `ArcRayA` to `ArcRayD` put together: `s6b` for an arc from 0, and `s6bLine` for a piece of a line
on which the line is injective. There is no hypothesis beyond those in the two statements. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.ArcRay

theorem s6b_both : S6b ∧ S6bLine :=
  S6b_of_groups nearId tipLimit transitions openedArc smallRight
    hulls accesses smallLeft clocks drive
    geometric (fun _ => passive) banks reading lineForm

/-- Every simple arc from 0 is an initial piece of a canonical ray with banks. -/
theorem s6b : S6b := s6b_both.1

/-- The same for a piece of a line on which the line is injective. -/
theorem s6bLine : S6bLine := s6b_both.2

end IGBlueprint.Lib.ArcRay
