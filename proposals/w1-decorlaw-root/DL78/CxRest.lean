import DL78.CxWords
import IGBlueprint.Lib.N78_MvtTxt

/-! Piece 5 of `cross_exists`, the same path step (w1): given the data, the held crossing and the prefix, the rest of the
moving crossing is the flow line of the terminal word conditioned to end on the receiver; and the weights `1 / mass`
are integrable (they give back the law before the tests). Over `LinesValuedOnce`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_rest (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    let σ := onSuccess (S.R δ u D)
    let ρs := σ.map (cxW j)
    let F := fun w => (cxTerm p j w).2
    ∫⁻ w, (F w (cxLands j w))⁻¹ ∂ρs ≠ ⊤ ∧
    ∀ (A : Set (AnnularCut × Curve)) (B1 B2 : Set Curve), MeasurableSet A → MeasurableSet B1 → MeasurableSet B2 →
      σ {x | cxW j x ∈ A ∧ cxPref p j x ∈ B1 ∧ cxRest p j x ∈ B2} =
        ∫⁻ w in A, cxPre p j σ w B1 * (F w (B2 ∩ cxLands j w) / F w (cxLands j w)) ∂ρs := by
  sorry

end IGBlueprint.E3
