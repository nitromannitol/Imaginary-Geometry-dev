import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-! Protection of a long program restricts to the programs that stop at one of its angles. -/

theorem Shorter (c : SwitchState) (k : ℝ) (a b : List Switch) (i : Switch)
    (hp : c.protects k (a ++ i :: b)) :
    c.protects k (a ++ [i]) ∧ c.protects k (a ++ [hold i.1]) := by
  have key : ∀ j : Switch, j.1 = i.1 → c.protects k (a ++ [j]) := by
    intro j hj u l v e
    rcases List.eq_nil_or_concat v with hv | ⟨w, m, hv⟩
    · rw [hv] at e
      obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      have ejl : j = l := (List.cons.inj e2).1
      intro d hd
      have hA := hp a i b rfl
      rw [e1, ← hj, ejl] at hA
      exact hA hd
    · have e' : a ++ [j] = (u ++ l :: w) ++ [m] := by
        rw [e, hv]
        simp
      obtain ⟨e1, _⟩ := List.append_inj' e' rfl
      exact hp u l (w ++ i :: b) (by rw [e1]; simp)
  exact ⟨key i rfl, key (hold i.1) rfl⟩

end IGBlueprint.Lib.N40_1
