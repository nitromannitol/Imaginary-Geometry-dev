import DL78.E4Side
import IGBlueprint.Lib.Koebe
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.TietzeExtension
import IGBlueprint.Lib.N78_RcvOri

/-!
The side from which a path arrives at a free arc of a line fixes the direction of the line at the circle of a disk chart.

`no_turn` is the angle count, `rect_log` the turning of a rectangle, `wrong_dir` the statement in a local chart `φ` of the
closed half disk at the point of arrival: the arriving path is on one real half line (in `U`), the tail of the line on the
other (not in `U`), the line before the point of arrival is in the open half disk. All deterministic.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.E4Orient

open IGBlueprint IGBlueprint.E4Side




/-! ### The turning of a rectangle -/








/-! ### The local chart at the point of arrival -/






variable {f : SphereMap} {U : Region} {c : Curve} {B : Set Sph} {α β : ℝ}


end IGBlueprint.E4Orient
