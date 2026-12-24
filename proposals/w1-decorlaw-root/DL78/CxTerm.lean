import DL78.CxWords

/-! Piece 1 of `cross_exists` (data only): on success there is a terminal chamber with a legal terminal word, chosen
measurably; its draw is a probability on curves from the entry. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_term (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    let σ := onSuccess (S.R δ u D)
    let ρs := σ.map (cxW j)
    AEMeasurable (fun w => (cxTerm p j w).1) ρs ∧ AEMeasurable (fun w => (cxTerm p j w).2) ρs ∧
    ∀ᵐ w ∂ρs, TermDraw p j w (cxTerm p j w) ∧ IsProbabilityMeasure (cxTerm p j w).2 ∧
      ∀ᵐ b ∂(cxTerm p j w).2, b.start = (cxTerm p j w).1 := by
  sorry

end IGBlueprint.E3
