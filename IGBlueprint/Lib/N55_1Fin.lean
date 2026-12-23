import IGBlueprint.Lib.N55_1FinAsm
import IGBlueprint.Lib.N55_1FinCnt
import IGBlueprint.Lib.N55_1FinCts
import IGBlueprint.Lib.N55_1FinMov
import IGBlueprint.Lib.N53_5FinTrc

/-!
# Node 55.1: exact whole-plane levels on the two counterflow banks

`n55_1_law`: the node from the law of the projected strip path alone. `n55_1_of`: the node from 53.5; only its second clause is used.
`n55_1_of_clauses`: the node from the first clause of 46.3 and the last clause of 53.4.
The inputs 46.1, 48.6 and 53.1 are not used.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **55.1 from the law of the projection.** -/
theorem n55_1_law (h : TraceLaw) : Shared55_1 :=
  n55_1_of_steps viewStep contactStep missStep countStep moveStep h

/-- **55.1 from 53.5**, of which only the second clause is used. -/
theorem n55_1_of (h : N53_5Fin.Shared53_5) : Shared55_1 :=
  n55_1_law fun K p hp => (h K p hp).2.1

/-- **55.1 from one clause of 46.3 and one clause of 53.4.** The other inputs of 53.5 (40.4 and 42.2) are not needed. -/
theorem n55_1_of_clauses (h46 : ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K → inwardGraph K p (highStrip K p))
    (h53 : ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → conicalTraceLaw K p (lowStrip K p)) : Shared55_1 :=
  n55_1_law fun K p hp => by
    rcases lt_or_ge K 8 with h | h
    · have e : conicalPath K p = lowStrip K p := funext fun _ => ite_eq_left h
      rw [e]; exact h53 K p ⟨hp.1, h⟩ hp
    · have e : conicalPath K p = highStrip K p := funext fun _ => ite_eq_right (not_lt.2 h)
      rw [e]; exact N53_5Fin.traceStep K p h hp (h46 K p h hp)

end IGBlueprint.Lib.N55_1Fin
