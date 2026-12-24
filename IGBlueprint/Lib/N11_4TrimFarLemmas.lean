/-
Two lemmas which part (C) of the common chart (`TrimFarSideStep`) needs and which stand alone.
-/
import IGBlueprint.Lib.N11_4TrimRegionFar

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

/-- A side of the line of a chart does not come back to a point across a point of an outside continuum which reaches the far end.
(The half circle from `u` to `v` closes up to a Jordan curve through `a (realPt u)`; it separates `a (realPt w)` from `a pole`.) -/
theorem chart_no_return {a : SphereMap} {V : Region} (ha : Extended a half V) {u w v : ℝ} (huw : u < w) (hwv : w < v)
    (huv : a (realPt u) = a (realPt v)) {A : Set Sph} (hA : IsPreconnected A) (hAV : Disjoint A V)
    (hwA : a (realPt w) ∈ A) (hpA : a pole ∈ A) (h0 : a (realPt u) ∉ A) : False := by
  sorry

/-- Near the levels of the end of `J`, a little before the labels, the two flanks are disjoint: a flank along the wall is not there,
and two flanks with labels are the two shields of a redrawing, which `Central.shields` separates. -/
theorem flank_sep {J : Junction} (hJ : J.OK) {κ : Shape} {D H : ℝ} (hH : H ≤ D + J.L) {c : Side → Curve}
    (hc : ∀ t, halfChord (c t)) (hf : ∀ t, J.flankOK (J.flank κ t) t D H (c t)) {q : Sph} (hq : ∀ t, q ∈ (c t).trace)
    (hqh : q ∈ half) (h1 : D - 10 * J.L ≤ J.e.sign * level q) (h2 : J.e.sign * level q ≤ D - 4 * J.L) : False := by
  sorry

end IGBlueprint.Lib.N11_4
