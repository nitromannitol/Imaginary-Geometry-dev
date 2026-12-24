import IGBlueprint.Lib.N53_5FinBnd
import IGBlueprint.Lib.N53_5FinFrt
import IGBlueprint.Lib.N53_5FinTrc

/-!
# Node 53.5: whole conical duality and range

`n53_5_of_clauses`: the node from the clauses of the inputs which are used: 42.4, the first clause of 46.3 and the last two of 53.4.
`n53_5_of`: from the shared statements of 40.4, 42.2, 46.3 and 53.4.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N53_5Fin

/-- **53.5 from the clauses which are used.** -/
theorem n53_5_of_clauses (h42 : N42_4Fin.Stm42_4)
    (h46 : ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K → inwardGraph K p (highStrip K p))
    (h53 : ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → inwardGraph K p (lowStrip K p) ∧ conicalTraceLaw K p (lowStrip K p)) :
    Shared53_5 :=
  n53_5_of_steps kerStep frontStep traceStep boundStep wallStep h42 h46 h53

/-- **53.5 from 42.4, 46.3 and 53.4.** -/
theorem n53_5_of_word (h42 : N42_4Fin.Stm42_4) (h46 : N46_3Fin.Stm46_3) (h53 : N53_4Fin.Shared53_4) : Shared53_5 :=
  n53_5_of_clauses h42 (fun K p hK hp => (h46 K p hK hp).1) fun K p hK hp => (h53 K p hK hp).2

/-- **53.5. Whole conical duality and range.** -/
theorem n53_5_of (h404 : N40_4Fin.Stm40_4) (h422 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Stm46_3) (h53 : N53_4Fin.Shared53_4) :
    Shared53_5 :=
  n53_5_of_word (N42_4Fin.n42_4_of h404 h422) h46 h53

end IGBlueprint.Lib.N53_5Fin
