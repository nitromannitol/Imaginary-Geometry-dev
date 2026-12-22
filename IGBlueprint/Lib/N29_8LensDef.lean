import IGBlueprint.Lib.N29_7FinCell
import IGBlueprint.Lib.N29_7FinSwal

/-!
# Node 29.8: a lens closed off by a stopped ray (statement)

`LensOfStopped`: a lens whose walls are drawn by the ray up to the time `T`, with compact closure and with
its projection off the ray up to `T`, is a lens of the whole ray. Proved as `lens_of_stopped` in `N29_8Lens.lean`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Lens
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_5Fin

/-- **The rest of the ray cannot enter a closed lens.** `Below` says that the line of the ray lies below its
next sheet; it is the field `below` of `Clean`, and it follows from the two orders of the second line. -/
def LensOfStopped : Prop := ∀ (e : PlaneRay), Fine e → Below e.tipLog (deck 1 ∘ e.tipLog) →
  ∀ (p : Seed) (θ T : ℝ) (l : Lens), l.valid → IsCompact (closure (points l.dom)) →
    l.walls ((sheets p θ e.sequence 0).packedTo T) ((sheets p θ e.sequence 1).packedTo T) →
    Disjoint l.physical (Complex.exp '' ((sheets p θ e.sequence 0).pos '' Iic T)) →
    l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)

end IGBlueprint.Lib.N29_8Lens
