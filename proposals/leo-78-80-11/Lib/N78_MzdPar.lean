import IGBlueprint.Lib.N78_MzdAsm

/-!
# Node 78.1, `cx_mass`: the cut of `EdgeMeanStepC`

`LineStep` (law, one field, no trial): the values on a side of the boundary line `X`, also where this side touches a wall. The ties of `RecValued` do not give this: they ask for runs in the
open half plane, and the contacts have no isolated points. `WalkStep` (plane, corners): from it and the ties, `EdgeMeanStepC joinedH`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzd
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz IGBlueprint.Lib.N78_Mzb

attribute [-instance] IGBlueprint.curveTopology

/-- **Open** (law, one field). Where a chart of a component of the complement of the record runs along the boundary line `X`, with or without contacts with the walls, the harmonic part has the
value of this side of `X`, with one integer for the whole run. -/
def LineStep : Prop := ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H → ∀ Cn : HField → Curve,
  Continued' p j σ zm zh Cn → ∀ S : Stop, S.good → ∀ g, RecValued p j σ zm zh Cn S g →
    ∀ᵐ h ∂(movingWord p j).field p.q, let r := record p j σ zm zh Cn S h
      ∀ φ a, IsChart (recSet zm zh r) φ a → ∀ s t : ℝ, s < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) →
        ∀ τ, Along φ (graphPath p.q (movingWord p j) h) τ s t →
          (StrictMonoOn τ (Ioo s t) → ∃ k : ℤ, HasVal p.q (g r) φ a s t (-lam p.q - 2 * π * chi p.q * (k : ℝ))) ∧
          (StrictAntiOn τ (Ioo s t) → ∃ k : ℤ, HasVal p.q (g r) φ a s t (lam p.q - 2 * π * chi p.q * (k : ℝ)))

/-- **Open** (plane, corners and ties). -/
def WalkStep : Prop := LineStep → EdgeMeanStepC joinedH

theorem edgeMeanStepC_of (hL : LineStep) (hW : WalkStep) : EdgeMeanStepC joinedH := hW hL

/-- **`ReadStepC joinedH`** from all parts which are open or proved. -/
theorem readStepH_cut (hO : N78_Myu.ObsStepJ) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hC : N78_Myu.ChamberStepJ) (hL : N78_Myu.LandStepJ)
    (h₁ : HeadWordStepB joined) (h₂ : EdgeWordStepC joined) (h₃ : LineStep) (h₄ : WalkStep) : ReadStepC joinedH :=
  readStepH_of hO hE hH hC hL h₁ h₂ (edgeMeanStepC_of h₃ h₄)

end IGBlueprint.Lib.N78_Mzd
