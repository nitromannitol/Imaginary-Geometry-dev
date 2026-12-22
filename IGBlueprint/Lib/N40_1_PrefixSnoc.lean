import IGBlueprint.Lib.N40_1_KeepRead

/-! Availability of a word of switches, one instruction at a time. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

def Prefix40 (k : ℝ) (c : SwitchState) (p : List Switch) : Prop :=
  ∀ a j b, p = a ++ j::b → (c.run k a).available k j

theorem PrefixSnoc (k : ℝ) (c : SwitchState) (p : List Switch) (i : Switch) :
    (Prefix40 k c (p ++ [i]) ↔ Prefix40 k c p ∧ (c.run k p).available k i) ∧
    (Prefix40 k c (p ++ [i]) → (c.run k (p ++ [i])).done = false) := by
  have hiff : Prefix40 k c (p ++ [i]) ↔ Prefix40 k c p ∧ (c.run k p).available k i := by
    constructor
    · intro h
      refine ⟨fun a j b he => h a j (b ++ [i]) ?_,h p i [] rfl⟩
      rw [he]
      simp
    · rintro ⟨hp,hi⟩ a j b he
      induction b using List.reverseRecOn with
      | nil =>
        obtain ⟨h1,h2⟩ := List.append_inj' he rfl
        obtain rfl : i = j := by simpa using h2
        subst h1
        exact hi
      | append_singleton b l _ =>
        have he' : p ++ [i] = (a ++ j::b) ++ [l] := by
          rw [he]
          simp
        obtain ⟨h1,-⟩ := List.append_inj' he' rfl
        exact hp a j b h1
  refine ⟨hiff,fun h => ?_⟩
  have hav := (hiff.1 h).2
  have hrun : c.run k (p ++ [i]) = SwitchState.step k (c.run k p) i := by
    unfold SwitchState.run
    rw [List.foldl_append]
    rfl
  rw [hrun,step_of_available k (c.run k p) i hav]

end IGBlueprint.Lib.N40_1
