import IGBlueprint.Lib.N34_4Accum44
import IGBlueprint.Lib.N34_4CapOfGeom

/-! Node 34.4: `landing_late44` from the geometry chosen at the contact. The hypothesis
`late_geom` has the words of the open piece `late_geom44`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

theorem landing_late44_of
    (late_geom : ∀ {k d : ℝ} {e : Side} {a b : Passage} (_hS : Site44 k e a b d)
      (C : GateChart) (O : Window) (_hC : C.good O) {s t : ℝ} (_hq : (s,t) ∈ a.gateContacts b)
      (_hs : a.pos s ∈ points C.cap) {u v r : ℝ} (_hu : s < u) (_hv : t < v)
      (_hau : a.gateArc u) (_hbv : b.gateArc v) (_hr : 0 < r),
      ∃ g : LateData44, LateGeom44 C e a b s t u v r g)
    {k d : ℝ} {e : Side} {a b : Passage} (hS : Site44 k e a b d) :
    LandingLate44 k e a b d := by
  intro C O hC s t hq hs u v r hu hv hau hbv hr
  obtain ⟨g, hg⟩ := late_geom hS C O hC hq hs hu hv hau hbv hr
  exact cap_of_geom44 hull_compare44 hS C O hC hq hs hu hv hau hbv hr hg

end IGBlueprint.Lib.N34_4
