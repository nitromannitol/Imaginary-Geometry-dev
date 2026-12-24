import DL78.CxWords
import IGBlueprint.Lib.N78_MvtTxt

/-! The same path step, before the landing test (w1): there is a finite measure `μ0` on (data, held) and a law `κp` of
the prefix such that on success the rest of the moving crossing has the terminal law `F`, restricted to the curves which
end on the receiver, and nothing is normalised. `cx_rest` follows from this by measure theory alone (CxRest.lean). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_before (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    let σ := onSuccess (S.R δ u D)
    let F := fun w => (cxTerm p j w).2
    ∃ (μ0 : Measure (AnnularCut × Curve)) (κp : Kernel (AnnularCut × Curve) Curve), IsFiniteMeasure μ0 ∧
      IsMarkovKernel κp ∧ AEMeasurable (fun w => F w (cxLands j w)) μ0 ∧
      ∀ (A : Set (AnnularCut × Curve)) (B1 B2 : Set Curve), MeasurableSet A → MeasurableSet B1 → MeasurableSet B2 →
        σ {x | cxW j x ∈ A ∧ cxPref p j x ∈ B1 ∧ cxRest p j x ∈ B2} = ∫⁻ w in A, κp w B1 * F w (B2 ∩ cxLands j w) ∂μ0 := by
  sorry

end IGBlueprint.E3
