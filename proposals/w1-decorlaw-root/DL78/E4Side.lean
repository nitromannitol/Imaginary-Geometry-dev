import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N74_1Cross
import IGBlueprint.Lib.N74_1Jordan
import IGBlueprint.Lib.N1_4
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N78_RcvSide

/-!
The boundary values of a disk chart along a free arc of a line.

`f` is an extended uniformization of the disc onto a component `U` of the complement of the trace of a curve `c` and a
closed set `B`; `J = (α, β)` is a time interval on which `c` is simple, visited once and off `B`; `c` ends at `pole`.
Then, for the circle map `F y = f (cpt y)`:
* at every `y` with `F y ∈ c.run '' J` the line time is a strictly monotone function of the angle (`up_or_down`);
* two angles with the same direction and the same value differ by full turns (`same_dir`);
* the angles of one direction are the turns of one arc of length at most a turn, which shows all of `J` (`one_arc`);
* a path in `U` which tends to a point of the free arc lands at an angle of the circle (`lands`).
All deterministic; the Jordan curve theorem is applied to the image of a chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.E4Side

open IGBlueprint.Lib.ArcNonconstancy






/-! ### Periodicity -/




/-! ### The chart on the closed disc -/

variable {f : SphereMap} {U : Region} {c : Curve} {B : Set Sph} {α β : ℝ}














/-! ### The line time -/


/-! ### The chord -/


/-! ### The line on the sides of the chord -/







/-! ### The line time is monotone -/





/-! ### One angle for each direction -/


/-! ### One arc -/



/-! ### The boundary and the landing -/





#print axioms one_arc
#print axioms lands

end IGBlueprint.E4Side
