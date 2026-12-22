import IGBlueprint.Lib.N27_4_InnerBuffer
import IGBlueprint.Lib.N4_1Seg

/-! Images of middle caps read by local coordinates (Node 27.4, card 170). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem middle_read {N M : Nest} (hN : N.valid) (hM : M.valid)
    {X Y : Launch} (hX : X.valid N) (hY : Y.valid M)
    (hs : capBody Y M.middle ⊆ middleRoom X N) :
    localCoord Y.embed '' points M.middle.inside ⊆
      localCoord X.embed '' points N.middle.inside := by
  have hmo := hN.2.2.2.2
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨e1, e2⟩ := N4_1.embed_pt hY (N4_1.middle_subset_outer hM hz)
  have h1 : pt (localCoord Y.embed z) ∈ capBody Y M.middle :=
    ⟨pt z, subset_closure ⟨z, hz, rfl⟩, e1⟩
  have h0 : pt (localCoord Y.embed z) ∈ half := ⟨_, e2, rfl⟩
  rcases hs h1 with h2 | ⟨⟨p, hp, h2⟩, h3⟩
  · exact absurd (subset_closure h0) h2
  · have h4 : p ∈ onSphere N.middle.inside := by
      by_contra h5
      have h6 : p ∈ frontier (onSphere N.middle.inside) := by
        rw [(N4_1.isOpen_onSphere _).frontier_eq]
        exact ⟨hp, h5⟩
      rw [N4_1.frontier_of_valid hN.2.1] at h6
      rcases h6 with h7 | ⟨x, hx, rfl⟩
      · exact h3 ⟨p, h7, h2⟩
      · have h8 : X.embed (realPt x) = realPt (X.wall x) :=
          hX.2.2.2.2.2.2.2.2.2 x ⟨hmo.1.le.trans hx.1, hx.2.trans hmo.2.1.le⟩
        rw [h8] at h2
        have h9 : ((X.wall x : ℝ) : ℂ) = localCoord Y.embed z := OnePoint.coe_injective h2
        have h10 : 0 < (localCoord Y.embed z).im := e2
        rw [← h9, Complex.ofReal_im] at h10
        exact lt_irrefl _ h10
    obtain ⟨w, hw, rfl⟩ := h4
    have h11 : pt (localCoord X.embed w) = pt (localCoord Y.embed z) :=
      (N4_1.embed_pt hX (N4_1.middle_subset_outer hN hw)).1.symm.trans h2
    exact ⟨w, hw, OnePoint.coe_injective h11⟩

end IGBlueprint.Lib.N27_4
