import DL78.CxWords
import IGBlueprint.Lib.N78_MvtTxt

/-! Part 1 of `cx_before` (local step, open). On success, given the data, the held crossing and the prefix, the rest of
the moving crossing has the law of the terminal flow line `F` conditioned to end on the receiver. The positivity of the
landing mass is part of the statement (`Given` asks for a probability). No statement about the law of the data.
Supplier: the local set of the stub, the lines and the prefix (`LinesValuedOnce` for the lines), its Markov property in
the terminal chamber, and "the moving line is the flow line of that field". -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_cond (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    let σ := onSuccess (S.R δ u D)
    let F := fun w => (cxTerm p j w).2
    Given σ (fun x => (cxW j x, cxPref p j x)) (cxRest p j)
      (fun z => (F z.1 (cxLands j z.1))⁻¹ • (F z.1).restrict (cxLands j z.1)) := by
  sorry

end IGBlueprint.E3
