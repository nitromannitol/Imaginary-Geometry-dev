import IGBlueprint.Switches
import IGBlueprint.Lib.N40_1_ValidRun
import IGBlueprint.Lib.N40_1_StepTrace
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

theorem HeldPiece (k x α : ℝ) (b : Steps) (A : Set ℝ) (D : ChordDictionary)
    (hk : flowing k) (hb : b.valid) (ha : A.Countable) (hw : A ⊆ Ioo α (α+π))
    (hd : D.valid A) (p : List Switch) (i : Switch)
    (hp : (∀ j ∈ (p ++ [i]), j.1 ∈ A ∧ OwnTest.valid j.2)) :
    ∀ᵐ h ∂b.law, let c := SwitchState.start k b x h
    let d := c.run k p
    (∀ a j b, p = a ++ j::b → (c.run k a).available k j) → c.protects k (p ++ [i]) →
      (c.run k (p ++ [i])).past.trace ⊆ d.past.trace ∪
        {z | d.runs k i.1 ∧ z ∈ ((d.strand k i.1).path.map d.chart).trace} := by
  have hp' : ∀ j ∈ p, j.1 ∈ A ∧ OwnTest.valid j.2 :=
    fun j hj => hp j (List.mem_append_left _ hj)
  have hiA : i.1 ∈ A := (hp i (by simp)).1
  filter_upwards [ValidRun k x α b A D hk hb ha hw hd p i.1 hp' hiA] with h hv
  intro c d hpre _
  have hv' := hv hpre
  have h1 := (StepTrace d k i ⟨hv'.1,hv'.2⟩).1
  have hrun : c.run k (p ++ [i]) = SwitchState.step k d i := by
    simp [d, SwitchState.run, List.foldl_append]
  rw [hrun]
  exact h1

#print axioms HeldPiece
end IGBlueprint.Lib.N40_1
