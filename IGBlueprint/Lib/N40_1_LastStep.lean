import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1Sampler

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-- A finished state ignores every further instruction. -/
theorem run_of_done (c : SwitchState) (k : ℝ) (hc : c.done = true) (p : List Switch) :
    c.run k p = c := by
  induction p with
  | nil => rfl
  | cons i v ih =>
    have hstep : SwitchState.step k c i = c := by
      have hn : ¬c.runs k i.1 := by
        intro h
        rw [h.1] at hc
        exact Bool.false_ne_true hc
      simp only [SwitchState.step, if_neg hn]
      rcases c with ⟨⟨chart, w, h, past, done⟩, last, record⟩
      cases hc
      rfl
    change SwitchState.run (SwitchState.step k c i) k v = c
    rw [hstep]
    exact ih

/-- An unavailable first instruction which is interior finishes the state. -/
theorem step_done_of_not_available (c : SwitchState) (k : ℝ) (i : Switch)
    (hint : c.runs k i.1 → i.2 c.record (c.strand k i.1) < (c.strand k i.1).life → c.available k i)
    (hna : ¬c.available k i) : (SwitchState.step k c i).done = true := by
  by_cases hr : c.runs k i.1
  · have hle : (c.strand k i.1).life ≤ i.2 c.record (c.strand k i.1) :=
      not_lt.1 fun h => hna (hint hr h)
    simp only [SwitchState.step, if_pos hr, SwitchState.advance]
    split
    · rfl
    · simpa using hle
  · simp only [SwitchState.step, if_neg hr]

/-- Every interior program is, as far as its run goes, an available history
followed by one final instruction. -/
theorem LastStep (c : SwitchState) (k : ℝ) (p : List Switch) (hn : p ≠ []) (hp : c.interior k p) :
    ∃ u i v, p = u ++ i::v ∧ (∀ a j b, u = a ++ j::b → (c.run k a).available k j) ∧
      c.run k p = c.run k (u ++ [i]) := by
  induction p generalizing c with
  | nil => exact absurd rfl hn
  | cons i v ih =>
    have nil_ok : ∀ (d : SwitchState) (a : List Switch) (j : Switch) (b : List Switch),
        ([] : List Switch) = a ++ j::b → (d.run k a).available k j := by
      intro d a j b h
      simp at h
    by_cases hv : v = []
    · subst hv
      exact ⟨[], i, [], rfl, nil_ok c, rfl⟩
    by_cases hav : c.available k i
    · have hint : (SwitchState.step k c i).interior k v := by
        intro u j w he hw
        exact hp (i::u) j w (by rw [he, List.cons_append]) hw
      obtain ⟨u, j, w, he, hu, hrun⟩ := ih (SwitchState.step k c i) hv hint
      refine ⟨i::u, j, w, by rw [he, List.cons_append], ?_, ?_⟩
      · intro a l b h
        cases a with
        | nil =>
          rw [List.nil_append, List.cons.injEq] at h
          exact h.1 ▸ hav
        | cons x a =>
          rw [List.cons_append, List.cons.injEq] at h
          rw [← h.1]
          exact hu a l b h.2
      · exact hrun
    · have hdone : (SwitchState.step k c i).done = true :=
        step_done_of_not_available c k i (hp [] i v rfl hv) hav
      exact ⟨[], i, v, rfl, nil_ok c, run_of_done _ k hdone v⟩

end IGBlueprint.Lib.N40_1
