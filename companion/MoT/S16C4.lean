import MoT.S16C4C
import MoT.S16C4D
import MoT.S08S1

/-!
# Piece 16.C4: the incidences of the lifts of the slit

Text: `paper/parts/22-zip.tex`, lines 390 to 430 ("Every intervening contact is a limit of such endpoints") and 771 to 793 ("two nonadjacent
translates meeting at a point force every intervening translate through it"). Statement: `S16C4.incidences`.

Proof. The library compactifies the line of the ray with the clock `s ↦ log (s / (1 - s))`; this is the clock of `PlaneRay.path`. A cell between two
consecutive contacts of the line with its translate (the ends `0`, `∞` count as contacts) gives a piece with these times (part B); the domain determines
the times of a piece (13.C0). So the list `d` consists of all cells. Contacts are limits of ends of cells, because the times of points
visited once are dense (8.S1). The cases `W < k/2` and `W ≥ k/2` are not distinguished: in the second the only cell is the whole band.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc
open scoped Real

namespace MoT.S16C4

open MoT.S13C0 (OnceDense)

/-- **16.C4, the incidences.** For almost every ray: the pieces of the slit plane are all components, their order is the same on both banks, the
contacts of adjacent lifts are the pinch pairs with their limits, and nonadjacent lifts meet only through those between them. For `W ≥ k/2`
there is one piece and no contact. No length is used. -/
theorem incidences {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ d, IsSlitCut γ q d → Sk16.SlitGeometry (q.2 0) d := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hs : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := by
    have := (N73_1Fin.wp_law (ρ := W - 2) 0 hk (by linarith)).1
    unfold wpTrace; infer_instance
  have h := S08S1.ae_curve (μ := coneField γ W) (ae_clocked hk (by nlinarith [hγ.1, hγ.2]) hW)
  filter_upwards [ae_of_ae_map S08S1.meas_curve.aemeasurable h] with q ⟨⟨L, θ, K⟩, hc⟩ d hd
  exact K.geometry hc rfl hd

/-- Every component of the plane without the outward slit is a piece (the outward half of `S08S1B.comps_are_pieces`). -/
theorem comps_are_pieces {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∀ᵐ c ∂wpTrace k (w - 2) 0, ∀ U, IsComp (planeRegion \ c.trace) U → ∃ p, IsPiece planeRegion (slitWalls fun _ => c) p ∧ p.U = U := by
  filter_upwards [ae_clocked hk0 hk hw] with c ⟨⟨L, θ, K⟩, _⟩ U hU
  exact K.comp_piece (by rwa [union_self])

end MoT.S16C4
