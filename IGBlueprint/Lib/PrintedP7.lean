import IGBlueprint.Lib.PrintedP7Energy

/-!
# P7: one mean with all three properties

`complete_lines_of`: the marked mean has the bank values, the energy clause and the mixture, given that on the whole
plane it has no additive constant against the mean with the bank values. That premise is the only input left here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.PrintedP7
open IGBlueprint IGBlueprint.PrintedIV

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- **P7, with the constant of the plane as a premise.** -/
theorem complete_lines_of
    (hconst : ∀ (P : Measure Ω) (r : SurveyRun d m Ω), r.legal P → d.b.U = ⊤ → ∀ M B : Ω → Fld d.b.U,
      r.marked P M → BankMean P r B →
      (∀ᵐ x ∂P.restrict r.positive, ∀ φ : Test d.b.U, mass φ = 0 → M x φ = B x φ) →
      ∀ᵐ x ∂P.restrict r.positive, M x = B x)
    (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (he : r.escapes P) :
    ∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M := by
  obtain ⟨M, B, hM, hB, h0, h1⟩ := two_means_of P r hr he
  have hMB : ∀ᵐ x ∂P.restrict r.positive, M x = B x := by
    by_cases hU : d.b.U = ⊤
    · exact hconst P r hr hU M B hM hB h0
    · exact h1 hU
  refine ⟨M, hM, ?_, N30_5Fin.mixtureFull P r M hr.1 hM⟩
  unfold SurveyRun.prescriptions
  by_cases hU : d.b.U = ⊤
  · filter_upwards [hMB, hB.banks] with x a1 a2
    refine ⟨fun h => absurd hU h, ?_⟩
    rw [a1]; exact a2
  · filter_upwards [hMB, hB.banks, energy_of hr.1 hM hU] with x a1 a2 a3
    refine ⟨fun _ => a3, ?_⟩
    rw [a1]; exact a2

end IGBlueprint.Lib.PrintedP7
