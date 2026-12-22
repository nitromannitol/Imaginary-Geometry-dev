import IGBlueprint.Lib.N5_4FinRight
import IGBlueprint.Lib.N5_4Transfer

/-!
# Node 5.4: positive probability of a prescribed approach

The assembly: `N5_4.n5_4_of_unforcedRight` reduces the node to words without weight at the origin
and to the right side; `unforcedRight` proves that case.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint

/-- **5.4.** Positive probability of a prescribed approach. -/
theorem n5_4 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.ready)
    (s : Side) (J : Set ℝ) (r : ℝ) (hJ : OpenReading w s J r) (hj : Disjoint J w.marks)
    (hr : r ∈ Ioo (crit k) (avoid k))
    (a : Curve) (ha : Crosscut half a) (h0 : a.start = pt 0) (h1 : a.finish ∈ realPt '' J)
    (T U : Region) (hT : IsOpen T) (ht : a.trace ⊆ T) (hU : U ∈ 𝓝 (pt 0)) :
    Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)} :=
  N5_4.n5_4_of_unforcedRight (fun _ hk => unforcedRight hk) k w hk hw s J r hJ hj hr a ha h0 h1
    T U hT ht hU

end IGBlueprint.Lib.N5_4Fin
