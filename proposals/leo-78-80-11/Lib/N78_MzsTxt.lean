import IGBlueprint.Lib.N78_MzfCov
import IGBlueprint.Lib.N78_MufTri

/-!
# Node 78.1, `cx_cond`: the corrected text of the covering

**TEXT CHANGE.** `N78_Mzf.CoverStepS` fails when the two sides of the experiment are equal: `Sides` asks the two seeds on opposite sides of the boundary line, but then both
lenses of a trial are on one side of it, so the held seed has no lens. `CoverStepT` is the same text with the hypothesis `e.side false ≠ e.side true`.
`succ_zero`: with equal sides no trial succeeds, so the join loses nothing. **`cxCond_ofT`**: `N78_Mzf.cxCond_ofS` over the new text.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzs
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Mzf

attribute [-instance] IGBlueprint.curveTopology

/-- `N78_Mzf.CoverStepS` for two different sides. -/
def CoverStepT : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ e : Exp, e.side false ≠ e.side true →
    ∀ (S : Source p P e) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))), (∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) →
      ∀ᵐ x ∂P, SameLens e j (pr x j) → ∀ᵐ h ∂(movingWord p j).field p.q, both p e j x h → Sides p e j x h →
        ∃ (x' : DirectedPair) (γ : Ray × Ray), (x', γ) ∈ G ∧ Fits p e j x h x' γ ∧ GapZero e x' γ

/-- `N78_Mzf.CxJoinStepS` with the new text. -/
def CxJoinStepT : Prop := WorldEqStep → CoverStepT → StopStep → N78_Mxw.ChordStepB → ReadEqStep → CxCond

/-- **With equal sides no trial succeeds.** The join begins with this case. -/
theorem succ_zero {p : PairParameters} {J : Measure DirectedPair} {e : Exp} (S : Source p J e) (δ : Decor) (u D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (hs : e.side false = e.side true) :
    onSuccess (S.R δ u D) = 0 := by
  have ht : MeasurableSet {x : OuterTrial | x.test = true} := (comap_measurable fun x : OuterTrial =>
    (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test)).snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
  unfold onSuccess Source.R
  refine Measure.restrict_eq_zero.2 ?_
  rw [Measure.map_apply_of_aemeasurable htr ht]
  have e2 : S.trial δ u D ⁻¹' {x : OuterTrial | x.test = true} = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    have h : Succeeds e δ u D (S.X ω) (S.Γ ω) := (N78_Muf.test_iff _ _ _).1 hω
    exact h.1.2.2.2.1 hs
  rw [e2, measure_empty]

/-- **The end: `cx_cond` from the open parts**, with the corrected covering. -/
theorem cxCond_ofT (hJ : CxJoinStepT) (hR : ReadJoinStepH) (hW : WorldEqStep) (hC : CoverStepT) (hS : SeenStep) (hB : BackStep)
    (hSt : StopStep) (hCh : N78_Mxw.ChordStepB) (hO : N78_Myu.ObsStepJ) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hCm : N78_Myu.ChamberStepJ)
    (hWd : ForPairs (N78_Myz.WordClaimC N78_Mzd.joinedH)) (hL : N78_Myu.LandStepJ) : CxCond :=
  hJ hW hC hSt hCh (hR hS hB hO hE hH hCm hWd hL)

end IGBlueprint.Lib.N78_Mzs
