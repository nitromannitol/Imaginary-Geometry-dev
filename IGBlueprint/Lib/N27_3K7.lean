import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N27_3K1Def
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N27_3K7Ae
import IGBlueprint.Lib.N27_3K7G
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N23_1Fin

/-!
# Node 27.3, piece K7: two passages of a family in a proper window agree a little longer

`persist_proper`: almost surely, if two rays of an ordinary family arrive at the same fresh point with matched
pasts, then their next arcs agree. Almost surely the codes of the two rays after cut times agree (`ae_codes`), and
for fine rays this gives the agreement of the arcs (`N27_3K7G.matchedOut_of_codes`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

theorem persist_proper {k : ℝ} (hk : flowing k) (hJ : IGBlueprint.Lib.N27_3K1.JointLawM k) (U : Window) (m : ℂ → ℝ) (hU : properData U m) :
    Persist k (.proper U m) := by
  intro Ω _ P z θ h γ hF
  have hrays := hF.2.2.2.2.1
  have hfine : ∀ᵐ x ∂P, ∀ i, Fine (around U (z i)) (γ x i) := ae_all_iff.2 fun i =>
    N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (good_flow hk)
      (show (Seed.flow k 0 0).q < 4 from hk.2) hF.2.1 (hrays i)
  filter_upwards [ae_codes hk hJ hU hF, hfine] with x h1 h2
  exact N27_3K7G.matchedOut_of_codes hU.2.2.2.1 (fun i => (hrays i).1) h2 h1

end IGBlueprint.Lib.N27_3K7
