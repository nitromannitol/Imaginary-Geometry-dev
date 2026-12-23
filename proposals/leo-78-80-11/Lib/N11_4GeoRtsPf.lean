import IGBlueprint.Lib.N11_4GeoRts
import IGBlueprint.Lib.N11_4GeoRoutes

/-!
# Node 11.4: the statement on routes

`routesStep`: from `exists_routes` of the draft of the other group (`N11_4GeoRoutes`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA

theorem routesStep : RoutesStep := by
  intro ι _ e τ B T a U K h hsep
  obtain ⟨δ, hδ, H⟩ := N11_4Rs.exists_routes e τ B T a U K
    (fun k => ⟨(h k).emb, (h k).area, (h k).tube, (h k).first, (h k).later, (h k).chord, (h k).simple,
      (h k).passes, (h k).follows, (h k).crossing, (h k).member, (h k).closed⟩)
    (fun k k' hk => ⟨(hsep k k' hk).boxes, (hsep k k' hk).boxSet, (hsep k k' hk).boxChord,
      (hsep k k' hk).chordSet, (hsep k k' hk).chords⟩)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  obtain ⟨r, h1, h2⟩ := H y hy
  refine ⟨r, fun k => ?_, fun k k' hk => ?_⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h1 k
    exact ⟨c1, c2, c3, c4, c5, c6, c7⟩
  · unfold meetAtEnd
    rw [trace_movedTo, trace_movedTo, trace_movedTo]
    exact h2 k k' hk

end IGBlueprint.Lib.N11_4Geo
