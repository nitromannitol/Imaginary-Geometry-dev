import IGBlueprint.Lib.N78_BdsPts

/-!
# 78.1, `boundary_steps`: `MidSeen` from `receiver_arc`

`ReceiverArc` is the statement of `receiver_arc` (`Receivers.lean`, other group) in its words. `midSeen_of` takes from it the middle of the receiver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Bds

open IGBlueprint IGBlueprint.E3

/-- The words of `receiver_arc`. -/
def ReceiverArc : Prop := ∀ (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (_ : Base e x γ) (j : Bool),
    let m := (line e x γ false, line e x γ true)
    ∃ a b : ℝ, a < b ∧ b - a < fullTurn ∧
      Datum.receiverSet e m j = ⋃ k : ℤ, Ioo (a + fullTurn * k) (b + fullTurn * k) ∧
      (∃ y ∈ Ioo a b, Datum.edge e m y = (Datum.lineOf m j).run (Datum.midTime e j)) ∧
      ∃ θ ∈ Ioo a b, Tendsto (fun t => InverseOn (Datum.bare e m).diskChart disc ((pr x j).run t))
        (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ)))

theorem midSeen_of (h : ReceiverArc) : MidSeen := by
  intro e x γ hB j
  obtain ⟨a, b, -, -, hR, ⟨y, hy, hye⟩, -⟩ := h e x γ hB j
  refine ⟨y, ?_, hye⟩
  have h1 : y ∈ ⋃ k : ℤ, Ioo (a + fullTurn * k) (b + fullTurn * k) := mem_iUnion.2 ⟨0, by simpa using hy⟩
  rw [← hR] at h1
  exact h1

end IGBlueprint.Lib.N78_Bds
