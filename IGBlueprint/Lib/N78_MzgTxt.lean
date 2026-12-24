import IGBlueprint.Lib.N78_MzdPar

/-!
# Node 78.1, `cx_mass`: TEXT CHANGE of `LineStep`

`LineStep` allows a continuation `Cn` which floats in the open half plane (this is possible where nothing merges). Then the removed set of the record is not attached to the outside, and the
comparison of two records at a bank (25.5) is not available. `LineStepB` asks for `Joined` in addition, the first half of the condition `joinedH`; this is enough for `WalkStepB`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzg
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz IGBlueprint.Lib.N78_Mzb
open IGBlueprint.Lib.N78_Mzd

attribute [-instance] IGBlueprint.curveTopology

/-- `N78_Mzd.LineStep` on the fields with `Joined`: where a chart of a component of the complement of the record runs along the boundary line `X`, with or without contacts with the walls, the
harmonic part has the value of this side of `X`, with one integer for the whole run. -/
def LineStepB : Prop := ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H → ∀ Cn : HField → Curve,
  Continued' p j σ zm zh Cn → ∀ S : Stop, S.good → ∀ g, RecValued p j σ zm zh Cn S g →
    ∀ᵐ h ∂(movingWord p j).field p.q, N78_Myu.Joined (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) zm 0 h) →
      let r := record p j σ zm zh Cn S h
      ∀ φ a, IsChart (recSet zm zh r) φ a → ∀ s t : ℝ, s < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) →
        ∀ τ, Along φ (graphPath p.q (movingWord p j) h) τ s t →
          (StrictMonoOn τ (Ioo s t) → ∃ k : ℤ, HasVal p.q (g r) φ a s t (-lam p.q - 2 * π * chi p.q * (k : ℝ))) ∧
          (StrictAntiOn τ (Ioo s t) → ∃ k : ℤ, HasVal p.q (g r) φ a s t (lam p.q - 2 * π * chi p.q * (k : ℝ)))

theorem lineStepB_of (h : LineStep) : LineStepB := fun p hp j σ zm zh hm hh Cn hCn S hS g hg => (h p hp j σ zm zh hm hh Cn hCn S hS g hg).mono fun _ a _ => a

/-- **Open** (plane, corners and ties): `N78_Mzd.WalkStep` from the corrected text. -/
def WalkStepB : Prop := LineStepB → EdgeMeanStepC joinedH

theorem walkStep_of (h : WalkStepB) : WalkStep := fun hL => h (lineStepB_of hL)

/-- **`ReadStepC joinedH`**, with the corrected `LineStepB`. -/
theorem readStepH_cutB (hO : N78_Myu.ObsStepJ) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hC : N78_Myu.ChamberStepJ) (hL : N78_Myu.LandStepJ)
    (h₁ : HeadWordStepB joined) (h₂ : EdgeWordStepC joined) (h₃ : LineStepB) (h₄ : WalkStepB) : ReadStepC joinedH :=
  readStepH_of hO hE hH hC hL h₁ h₂ (h₄ h₃)

end IGBlueprint.Lib.N78_Mzg
