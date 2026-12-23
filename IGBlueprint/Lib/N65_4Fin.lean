import IGBlueprint.Lib.N65_4FinT9
import IGBlueprint.Lib.N65_4FinIFin
import IGBlueprint.Lib.N65_4FinPAsm
import IGBlueprint.Lib.N65_4FinMe4
import IGBlueprint.Lib.N65_2Fin
import IGBlueprint.Lib.N65_3FinRoo

/-!
# Node 65.4: local marked graphs for the two complete banks

`n65_4_of`: the statement of the shared main, from 35.3, 47.2, 50.2 (first clause, `Used50_2`), 63.7, 65.1 in the strong form `N65_1Fin.Strong`, and 65.3. All steps are
proved: `rideStep`, `stemStep_of`, `realStep'_of`, `twinStep`, `measStep_of`, `endStep`, `rayStep`. 65.1 is used in the strong form because its cut has to come from a
countable family which is fixed before the sample; `N65_1Fin.open65_1_of_strong` gives the statement of the shared main from it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib

/-- The intrinsic banks are rooted. -/
theorem rooted_ae (hi : N66_3Fin.Inp) (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, Rooted (fusedAt K w g u) :=
  N65_3Fin.rootStep hi.h35 hi.h57 K w u hK hw hu

/-- Node 65.4 from the four inputs of 66.3, 65.1 and 65.3. -/
theorem statement_of_inp (hi : N66_3Fin.Inp) (h651 : N65_1Fin.Strong) (h653 : N65_3Fin.Statement) : Statement :=
  have hR := rideStep hi h651 h653
  statement'_of hi.h645 (N65_2Fin.n65_2_of hi.h35 hi.h47 N59_1Fin.n59_1 hi.h64 (N65_1Fin.open65_1_of_strong h651)) h653 (rooted_ae hi)
    (stemStep_of hi hR) hR (realStep'_of (lapRule'_of hi h651) hi.h645 (rooted_ae hi)) (measStep_of hi)

/-- **Node 65.4**, in the wording of the shared main. -/
theorem n65_4_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) (h651 : N65_1Fin.Strong)
    (h653 : N65_3Fin.Statement) : ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    (∃ G : Set HField, (∀ᵐ g ∂w.field K, g ∈ G) ∧
      (∀ g ∈ G, actualParentBanks (fusedAt K w g u)) ∧
      ∀ (U : Window) (s : Side), pt (-u⁻¹) ∈ onSphere U →
        let V := win (H ∩ points U)
        ∀ g ∈ G, ∀ h ∈ G,
          restrictField V (centeredOut (dual K) g) =
            restrictField V (centeredOut (dual K) h) →
          parentExitCode K w u s U g = parentExitCode K w u s U h) ∧
    ∀ (U : Window) s, pt (-u⁻¹) ∈ onSphere U →
      Recovers (w.field K) (fun g => restrictField (win (H ∩ points U)) (centeredOut (dual K) g))
        (parentExitCode K w u s U) :=
  statement_of_inp ⟨h35, h47, h50, h63⟩ h651 h653

example (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) (h651 : N65_1Fin.Strong)
    (h653 : N65_3Fin.Statement) : Statement := n65_4_of h35 h47 h50 h63 h651 h653

end IGBlueprint.Lib.N65_4Fin
