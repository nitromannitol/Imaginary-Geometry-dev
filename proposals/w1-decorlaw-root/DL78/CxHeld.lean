import DL78.CxWords

/-! Piece 3 of `cross_exists` (data only): the held clauses of the cut on success, and the receiving set is Borel. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_held (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    let σ := onSuccess (S.R δ u D)
    let ρs := σ.map (cxW j)
    ∀ᵐ w ∂ρs, CutHeld p j w ∧ MeasurableSet (cxLands j w) := by
  sorry

end IGBlueprint.E3
