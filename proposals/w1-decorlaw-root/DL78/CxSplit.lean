import DL78.CxWords

/-! Piece 2 of `cross_exists` (one trial): on success the moving crossing passes the entry of the terminal chamber, is the
join of its two parts there, and ends on the receiver. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_split (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    let σ := onSuccess (S.R δ u D)
    let ρs := σ.map (cxW j)
    AEMeasurable (cxPref p j) σ ∧ AEMeasurable (cxRest p j) σ ∧
    ∀ᵐ x ∂σ, cxC j x = (cxPref p j x).join (cxRest p j x) ∧
      (cxPref p j x).finish = (cxTerm p j (cxW j x)).1 ∧ (cxRest p j x).start = (cxTerm p j (cxW j x)).1 ∧
      cxC j x ∈ cxLands j (cxW j x) := by
  sorry

end IGBlueprint.E3
