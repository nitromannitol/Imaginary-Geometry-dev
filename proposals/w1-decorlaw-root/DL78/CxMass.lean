import DL78.CxWords
import IGBlueprint.Lib.N78_MvtTxt

/-! Part 2 of `cx_before` (global step, open). The weights `1 / mass of landing` are integrable against the law of
(data, held) on success: that law is the law before the landing test, weighted by the mass. Supplier: the experiment in
which the lines are drawn from the seeds before the landing test (its law of (data, held) is finite and gives
`rho_s(dw) = F(w)(lands) mu0(dw)`, so the integral is `mu0 {F(lands) > 0}`). That experiment is not yet typed. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_mass (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    let ρs := (onSuccess (S.R δ u D)).map (cxW j)
    ∫⁻ w, ((cxTerm p j w).2 (cxLands j w))⁻¹ ∂ρs ≠ ⊤ := by
  sorry

end IGBlueprint.E3
