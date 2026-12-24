import IGBlueprint.Lib.N78_MzfFit

/-!
# Node 78.1, `cx_cond`: the final form of the two parts of the law side which the join uses

In the join the set of trials is cut down to the trials with a terminal draw, and this set is known to be conull only for the source at hand (`CxTermOK` speaks of one
source). So the covering is asked for one source: `CoverStepS` (it replaces `CoverStep` of `N78_MzfTxt`, which asks it only for the sets which are conull for all sources).
`CxJoinStepS` replaces `CxJoinStep`. **`cxCond_ofS`**: `cx_cond` from the six open parts `WorldEqStep`, `CoverStepS`, `SeenStep`, `BackStep`, `ReadJoinStepH`, `CxJoinStepS`
and the parts of `cx_mass`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy

attribute [-instance] IGBlueprint.curveTopology

/-- **Open** (law). A set of trials which holds almost every trial of the source holds, for almost every pair and almost every field with `both` whose seeds are on their
sides, a trial with the curves of the field whose rays land with gap zero. -/
def CoverStepS : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (S : Source p P e) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))),
    (∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) →
      ∀ᵐ x ∂P, SameLens e j (pr x j) → ∀ᵐ h ∂(movingWord p j).field p.q, both p e j x h → Sides p e j x h →
        ∃ (x' : DirectedPair) (γ : Ray × Ray), (x', γ) ∈ G ∧ Fits p e j x h x' γ ∧ GapZero e x' γ

/-- **Open** (assembly, measure). `cx_cond` from the experiment with equality. -/
def CxJoinStepS : Prop := WorldEqStep → CoverStepS → StopStep → N78_Mxw.ChordStepB → ReadEqStep → CxCond

/-- **The end: `cx_cond` from the open parts.** -/
theorem cxCond_ofS (hJ : CxJoinStepS) (hR : ReadJoinStepH) (hW : WorldEqStep) (hC : CoverStepS) (hS : SeenStep) (hB : BackStep)
    (hSt : StopStep) (hCh : N78_Mxw.ChordStepB) (hO : N78_Myu.ObsStepJ) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hCm : N78_Myu.ChamberStepJ)
    (hWd : ForPairs (N78_Myz.WordClaimC N78_Mzd.joinedH)) (hL : N78_Myu.LandStepJ) : CxCond :=
  hJ hW hC hSt hCh (hR hS hB hO hE hH hCm hWd hL)

end IGBlueprint.Lib.N78_Mzf
