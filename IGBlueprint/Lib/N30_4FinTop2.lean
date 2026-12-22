import IGBlueprint.Lib.N30_4FinTop
import IGBlueprint.Lib.N30_4FinIniTurn
import IGBlueprint.Lib.N30_4FinIni
import IGBlueprint.Lib.N30_4FinMix
import IGBlueprint.Lib.N30_4FinMixC
import IGBlueprint.Lib.N30_4FinCap
import IGBlueprint.Lib.N30_4FinCod
import IGBlueprint.Lib.N30_4FinFld
import IGBlueprint.Lib.N30_4FinEne
import IGBlueprint.Lib.N30_4FinBan
import IGBlueprint.Lib.N30_3FinClosed

/-!
# Node 30.4 from the two steps which remain

The assembly of `N30_4FinTop.lean` with the proved steps and with `outgoing_of_reg` in place of `outgoing_of`. The hypotheses
which remain are `OneMoreJoin` and `CurrentStarts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin N25_1Fin N30_2Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}

/-- **The continuation clauses** from the continuation at the current cuts. -/
theorem resumes_of (hS : ∀ m, CurrentStarts d m) (hr : r.legal P) (hc : r.compact P) (ho : d.ordinary) :
    r.resumes P := by
  have hfit := fit_of_legal hr hc
  have hC : CapVersion d.p.q (capGraph d.p.q) := Classical.epsilon_spec (capExists d.p.q ⟨hr.1.1.1, hr.1.2.1⟩)
  have h1 := N30_4FinFld.field_read d m ho P r hfit
  refine ⟨hC, Recovers.trans (Recovers.pair ⟨h1.1, Prod.fst, measurable_fst, ae_of_all _ fun _ => rfl⟩ h1)
    (N30_4FinCod.codeRead d m ho P r hfit), ?_⟩
  filter_upwards [ae_reg hfit, hS m hC ho P r hfit, time_starts hC (hS 1) ho hr.1, initialReads d ho P r.h r.γ hr.1]
    with x hx h2 h3 h4 i
  refine ⟨fun h5 h6 => initial_of hx h5 h6 ho (h4 i), fun s hs h5 => outgoing_of_reg hr.1.1 hx hs ?_⟩
  rcases h5 with h5 | ⟨q, rfl⟩
  · exact h2 i s hs h5
  · exact h3 i q hs.1

/-- **Node 30.4 from `OneMoreJoin` and `CurrentStarts`.** -/
theorem n30_4_of_two (hJ : OneMoreJoin d) (hS : ∀ m, CurrentStarts d m) (hr : r.legal P) (hc : r.compact P) :
    (∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧
      (r.geometric P → r.compactLaw P M)) ∧
    (d.ordinary → r.resumes P) :=
  ⟨marked_part N30_3Fin.n30_3 mixtureOf energyOf (banks_of d m) hJ conicalLaw hr hc, resumes_of hS hr hc⟩

end IGBlueprint.Lib.N30_4Fin
