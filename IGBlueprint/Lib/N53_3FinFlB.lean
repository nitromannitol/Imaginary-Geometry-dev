import IGBlueprint.Lib.N53_3FinFlA
import IGBlueprint.Lib.N53_3FinDefs
import IGBlueprint.Lib.N53_2FinCel

/-!
# Node 53.3: the two new sides of every marked cut

`flank_ae`: almost surely, for all cuts of all sections at once, the field of the cell in the half-plane of the cut has the two critical heights at the
two new sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib

/-- The label is cut off at the time of the cut, and not before. -/
theorem off_label {b : Curve} {t : ℝ} {q : ℂ} (hd : (b.part 0 t).detachedAt q) (hb : b.born ((b.part 0 t).atPoint q) t) :
    pt q ∉ b.survivor half pole t ∧ ∀ s ∈ Ico (0 : ℝ) t, pt q ∈ b.survivor half pole s := by
  constructor
  · intro h
    unfold Curve.survivor activeRegion at h
    split_ifs at h with h1
    · exact h
    · exact hd.2 h.2
  · intro s hs
    exact hb.2.2.2.2.2 s hs (mem_connectedComponentIn hd.1)

theorem flank_ae {K : ℝ} (G : HGraph) {p : Seed} (hK : narrow K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∀ (n : ℤ) (u : ℂ),
    N53_1Fin.valid G ⟨K, p, shift x.rep (n * p.r), u⟩ →
      let c : ThinCut := ⟨K, p, shift x.rep (n * p.r), u⟩
      Sides K (c.l.signedGap c.p c.h) c.cut (driver c) := by
  filter_upwards [N53_1Fin.cells_ae hK hp (side_ae hK)] with x h1 n u hv c
  obtain ⟨a1, a2, -, a4, a5, a6, a7, a8, -⟩ := hv
  obtain ⟨b1, b2⟩ := off_label a7 a8
  exact h1 n _ a1 a2 _ a5 _ a4 a6 b1 b2

end IGBlueprint.Lib.N53_3Fin
