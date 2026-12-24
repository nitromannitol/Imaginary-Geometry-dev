import IGBlueprint.Lib.N78_MzuFou
import IGBlueprint.Lib.N78_MylFlo
import IGBlueprint.Lib.N78_MylHld
import IGBlueprint.Lib.N78_MwdTop

/-!
# Node 78.1: the root of `cross_exists`

`cross_exists_ofC` has the words of `cross_exists` as conclusion and two hypotheses:

* `CxMass`, the text of `cx_mass`; from its open parts by `cxMass_open` (`N78_MzkAll`);
* `N78_Mzf.CxCond`, the text of `cx_cond`; from its open parts by `N78_Mzf.cxCond_ofS` (`N78_MzfCov`).

`CxSame` (the hypothesis of `cross_exists_of`, `N78_MylEnd`) is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

/-- **`cross_exists`** in the words of the other group, from exactly the open statements. -/
theorem cross_exists_ofC (hmass : CxMass) (hcond : N78_Mzf.CxCond)
    (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ) :
    ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          ∃ (ρ0 : Measure (AnnularCut × Curve)) (κ : AnnularCut × Curve → Measure Curve),
            IsFiniteMeasure ρ0 ∧ (∀ w, IsProbabilityMeasure (κ w)) ∧ AEMeasurable κ ρ0 ∧
            (∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
              (S.R δ u D) {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
                ∫⁻ w in A, κ w (B ∩ {B : Curve | B.finish ∈ w.1.receive (!j)}) ∂ρ0) ∧
            ∀ᵐ w ∂ρ0, CutHeld p j w ∧ FlowPart w.1 p w.2 (!j) (κ w) :=
  cross_exists_of_fourC (cxFlow_of N78_Mwd.twinStep) hmass cxHeld hcond p P hp hP u hu δ hm hf ht

/-- **`CrossLaw`** (`N78_1FinMov`, the words of `cross_law`) from the same open statements. -/
theorem crossLaw_ofC (hmass : CxMass) (hcond : N78_Mzf.CxCond) : CrossLaw :=
  crossLaw_of_exists fun p P => cross_exists_ofC p P hmass hcond

end IGBlueprint.E3
