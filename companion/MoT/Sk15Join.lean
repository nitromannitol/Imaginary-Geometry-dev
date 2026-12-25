import MoT.S15B51K

/-!
# Section 15, the join: 15.1, 15.4, and the statements of `Anc_15_text`

Each result is a theorem with exactly the type of the numbered statement. In `Sk15JoinA`: `join_15_1`, `join_15_text_kernel`, 15.B1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk15

open MoT.Anc

/-- **Finitely many cuts**: exactly the statement of `anc_15_text_fan`. -/
theorem join_15_text_fan : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i),
    let P := rawDecorated γ (∑ i, w i) (fanLaw γ w)
    HasLawOn P (fun r i => sector γ i r) (Measure.pi fun i => wedge γ (w i)) ∧
    (∀ᵐ r ∂P, (∃ d : Fin (n + 1) → CutData, ∀ i, (d i).Of γ half (walls i) r) ∧
      ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) r) →
        ∀ i : Fin n, Matched γ (d i.castSucc) .right (d i.succ) .left) ∧
    Recovers P (fun r i => sector γ i r) (beads γ) := fun _ hγ n w hw => MoT.S15B51.text_fan hγ n w hw

end MoT.Sk15
