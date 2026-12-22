import IGBlueprint.Switches
import IGBlueprint.Lib.N40_1_Program
import IGBlueprint.Lib.N40_1_StepTrace
import IGBlueprint.Lib.N40_1_ValidRun
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

theorem DictionaryHold (k x α : ℝ) (b : Steps) (A : Set ℝ) (D : ChordDictionary)
    (hk : flowing k) (hb : b.valid) (ha : A.Countable) (hw : A ⊆ Ioo α (α+π))
    (hd : D.valid A) (p : List Switch) (θ : ℝ)
    (hp : (∀ i ∈ p, i ∈ D.letters A)) (hθ : θ ∈ A) :
    ∀ᵐ h ∂b.law, let c := SwitchState.start k b x h
    let d := c.run k p
    (∀ a j b, p = a ++ j::b → (c.run k a).available k j) → d.past.trace ∪ {z | d.runs k θ ∧ z ∈ ((d.strand k θ).path.map d.chart).trace}
      ⊆ ordinaryRanges c k (D.programs A) := by
  have hp' : ∀ j ∈ p, j.1 ∈ A ∧ OwnTest.valid j.2 := by
    intro j hj
    obtain ⟨hjA,n,hn⟩ := hp j hj
    exact ⟨hjA,hn ▸ hd j.1 hjA n⟩
  filter_upwards [ValidRun k x α b A D hk hb ha hw hd p θ hp' hθ] with h hv
  intro c d hpre
  have hv' := hv hpre
  have h1 := (StepTrace d k (hold θ) ⟨hv'.1,hv'.2⟩).2 rfl
  have h2 := (Program c k D A p θ ⟨hp,hpre⟩ hθ).2.2
  change (SwitchState.step k d (hold θ)).past.trace ⊆ _ at h2
  rw [h1] at h2
  exact h2

#print axioms DictionaryHold
end IGBlueprint.Lib.N40_1
