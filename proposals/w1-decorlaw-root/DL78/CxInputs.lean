import DL78.CxEq

/-! `cross_exists`: the statements which the root takes as given. By w1. Words: group L's (`leo/78-80-11-pieces`, `8796e2a7`).

| hypothesis of the root | text | status |
|---|---|---|
| `WorldStepEq`, `ReadStepEq` | `CxEqDef.lean` | OPEN (ours; for `cx_cond`) |
| `StopStep` | `N78_MxfTxt` | proved, group L: `N78_Mxu.stopStep` (`N78_MxuFin`) |
| `ChordStepB` | `CxEqDef.lean`, the text of `N78_Mxw.ChordStepB` (`N78_MxwTxt`) | OPEN (group L) |
| `CxMassStep` | below; `E3.cx_mass_ofM` (`N78_MyvAsm`) after its four steps | from `WorldStepM` (group L, proved by their word, no theorem at `8796e2a7`), `StopStep`, `ChordStepB`, `ReadStepM` |
| `LinesValuedOnce` | `N78_MvtTxt` | proved, group L: `N78_Mvt.linesValuedOnce` (`N78_MvtFin`) |
| `TargetChange` | `N78_MxfTgt` | proved, group L: `E3.targetChange` (`N78_MylTxt`) |
| `CxHeldStep` | below; `E3.cx_held` (`CxHeld.lean`) | proved, c1 (`team/c1` `cec080325`), moved to `N78_MufWrd`; join compiled (`CxHeldAx.lean`) |
| `CxTermStep` | below; `E3.cx_term` (`N78_MxnEnd`) | proved, group L |
| `CxSplitStep` | below; `E3.cx_split` (`N78_Mxq`) | proved, group L |
| `CxFlowStep` | below; the text of `N78_Muf.CxFlow` (`N78_MufRoo`) | proved, group L: `N78_Mym.cxFlow` (`N78_MymFlo`) |

The joins to the proved theorems are in `CxRootJoin.lean`, compiled when group L's library is on main. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N78_Mxf IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

/-- The conclusion of `cx_mass_ofM`, with its binders after the four steps. -/
def CxMassStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair)
    (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) (hS : CxSplitOK p j (onSuccess (S.R δ u D))),
    let ρs := (onSuccess (S.R δ u D)).map (cxW j)
    ∫⁻ w, ((cxTerm p j w).2 (cxLands j w))⁻¹ ∂ρs ≠ ⊤

/-- The text of `E3.cx_held`. -/
def CxHeldStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool),
    CxHeldOK p j (onSuccess (S.R δ u D))

/-- The text of `E3.cx_term`. -/
def CxTermStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))),
    CxTermOK p j (onSuccess (S.R δ u D))

/-- The text of `E3.cx_split`. -/
def CxSplitStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))),
    CxSplitOK p j (onSuccess (S.R δ u D))

/-- The text of `N78_Muf.CxFlow`. -/
def CxFlowStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ J : Measure DirectedPair, J = P → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
    AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
      CxHeldOK p j (onSuccess (S.R δ u D)) → CxTermOK p j (onSuccess (S.R δ u D)) → CxSplitOK p j (onSuccess (S.R δ u D)) →
    let σ := onSuccess (S.R δ u D)
    let ρs := σ.map (cxW j)
    AEMeasurable (cxDraw p j σ) ρs ∧ ∀ᵐ w ∂ρs, (∀ᵐ b ∂cxPre p j σ w, b.finish = (cxTerm p j w).1) ∧
      IsProbabilityMeasure (cxDraw p j σ w) ∧ FlowPart w.1 p w.2 (!j) (cxDraw p j σ w)

end IGBlueprint.E3
