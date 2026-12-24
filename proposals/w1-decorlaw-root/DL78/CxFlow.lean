import DL78.CxWords

/-! Piece 4 of `cross_exists`: the draw (prefix under success, then a fresh terminal flow line) has the chamber clauses.
The chambers before the terminal one are lenses of the held path, so this is `OrderedResampling` with the remark that
neither the data nor the test reads the moving path there. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_flow (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    let σ := onSuccess (S.R δ u D)
    let ρs := σ.map (cxW j)
    AEMeasurable (cxDraw p j σ) ρs ∧
    ∀ᵐ w ∂ρs, (∀ᵐ b ∂cxPre p j σ w, b.finish = (cxTerm p j w).1) ∧
      IsProbabilityMeasure (cxDraw p j σ w) ∧ FlowPart w.1 p w.2 (!j) (cxDraw p j σ w) := by
  sorry

end IGBlueprint.E3
