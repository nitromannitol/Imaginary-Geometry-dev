import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Group.Nat

/-! An active piece that reaches an unused threshold is followed by a
boundary advance. A natural-number rank need only decrease after at most
two instructions. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N42_1Termination

/-- A deterministic iteration terminates if at every nonterminal state
it terminates or strictly decreases a natural-number rank within at most
two steps. -/
theorem terminates_of_two_step_decrease {S : Type*} (f : S → S) (ended : S → Prop) (rank : S → ℕ)
    (h : ∀ s, ¬ ended s → ended (f s) ∨ rank (f s) < rank s ∨ ended (f (f s)) ∨ rank (f (f s)) < rank s)
    (s : S) : ∃ n : ℕ, n ≤ 2*(rank s+1) ∧ ended (f^[n] s) := by
  classical
  have hex (r : ℕ) : ∀ s, rank s = r → ∃ n : ℕ, n ≤ 2*(r+1) ∧ ended (f^[n] s) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro s hrs
      by_cases he : ended s
      · exact ⟨0,Nat.zero_le _,he⟩
      rcases h s he with h1|h2|h3|h4
      · exact ⟨1,by omega,h1⟩
      · obtain ⟨n,hn,hend⟩ := ih (rank (f s)) (by simpa [hrs] using h2) (f s) rfl
        refine ⟨n+1,by omega,?_⟩
        rw [Function.iterate_succ_apply]
        exact hend
      · exact ⟨2,by omega,h3⟩
      · obtain ⟨n,hn,hend⟩ := ih (rank (f (f s))) (by simpa [hrs] using h4) (f (f s)) rfl
        refine ⟨n+2,by omega,?_⟩
        rw [show n + 2 = (n+1)+1 from rfl,Function.iterate_succ_apply,Function.iterate_succ_apply]
        exact hend
  exact hex (rank s) s rfl

end IGBlueprint.Lib.N42_1Termination

#print axioms IGBlueprint.Lib.N42_1Termination.terminates_of_two_step_decrease
