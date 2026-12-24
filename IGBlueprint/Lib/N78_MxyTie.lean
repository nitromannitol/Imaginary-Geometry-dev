import IGBlueprint.Lib.N78_Mxy

/-!
# Node 78.1, `cx_mass`, `ReadStepB`: the tie at a free tip

`RecValued` gives the values of `g` on the two sides of the stopped line with one integer for each side; no clause of `TiesOnce` says that at a tip off the
three lines the two integers are equal. `TieStep` says it. It is a statement about one law, without a trial. `WordStepT` is `WordStep` with
`TieStep` as a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxy
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf

attribute [-instance] IGBlueprint.curveTopology

/-- In every chart `F` at the point `tip` of the set `T`, for one argument `a`, the function `g` has the value `-λ` on the left of the point and `λ` on the right. -/
def TipTie (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (tip : Sph) : Prop :=
  ∀ F : SphereMap, F (pt 0) = tip → (∃ z₀ ∈ H \ T, Extended F half (pt '' connectedComponentIn (H \ T) z₀)) →
    ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε,
      Tendsto (fun u => g (localCoord F u) - chi q * a u) (𝓝[H] ((-t : ℝ) : ℂ)) (𝓝 (-lam q)) ∧
      Tendsto (fun u => g (localCoord F u) - chi q * a u) (𝓝[H] (t : ℂ)) (𝓝 (lam q))

/-- **Open** (law, one field). At a tip in the half plane and off the three lines the two sides of the stopped line are tied. -/
def TieStep : Prop := ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H → ∀ Cn : HField → Curve,
  Continued' p j σ zm zh Cn → ∀ S : Stop, S.good → ∀ g, RecValued p j σ zm zh Cn S g →
    ∀ᵐ h ∂(movingWord p j).field p.q, let r := record p j σ zm zh Cn S h
      r.2.finish ∈ half → r.2.finish ∉ threeTrace zm zh r.1 → TipTie p.q (recSet zm zh r) (g r) r.2.finish

/-- **Open** (boundary values): `WordStep` from the tie at the tip. -/
def WordStepT : Prop := TieStep → WordStep

/-- **`ReadStepB` from the seven parts.** -/
theorem readStep_tie (hO : ObsStep) (hE : EdgeStep) (hH : HeadStep) (hC : ChamberStep) (hT : TieStep) (hW : WordStepT) (hL : LandStep) :
    N78_Mxw.ReadStepB := readStep_of hO hE hH hC (hW hT) hL

end IGBlueprint.Lib.N78_Mxy
