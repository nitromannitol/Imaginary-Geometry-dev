import IGBlueprint.Lib.PrintedP7M0

/-!
On the whole plane the mean observed from the record and the mean that carries the bank
values agree, not only on tests of mass zero.  The two noise clauses are enough: a test of
mass one with small variance off the explored set makes both centred fields small.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- On the whole plane there is one fixed sequence of tests of mass one such that, almost
surely, some of them have arbitrarily small variance off the explored set. -/
theorem plane_small_tests (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤) :
    ∃ T : ℕ → Test d.b.U, (∀ j, mass (T j) = 1) ∧
      ∀ᵐ x ∂P.restrict r.positive, ∀ δ : ℝ, 0 < δ →
        ∃ j, greenCov (points (r.complement x)) (T j) (T j) < δ := by
  sorry

/-- Two means which agree on tests of mass zero agree, when there are tests of mass one of
small variance. -/
theorem plane_constant_of_small (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P)
    (M B : Ω → Fld d.b.U) (hM : r.marked P M) (hB : BankMean P r B)
    (h0 : ∀ᵐ x ∂P.restrict r.positive, ∀ φ : Test d.b.U, mass φ = 0 → M x φ = B x φ)
    (T : ℕ → Test d.b.U) (hT : ∀ j, mass (T j) = 1)
    (hs : ∀ᵐ x ∂P.restrict r.positive, ∀ δ : ℝ, 0 < δ →
      ∃ j, greenCov (points (r.complement x)) (T j) (T j) < δ) :
    ∀ᵐ x ∂P.restrict r.positive, M x = B x := by
  sorry

/-- The additive constant vanishes on the whole plane. -/
theorem plane_constant_zero (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤)
    (M B : Ω → Fld d.b.U) (hM : r.marked P M) (hB : BankMean P r B)
    (h0 : ∀ᵐ x ∂P.restrict r.positive, ∀ φ : Test d.b.U, mass φ = 0 → M x φ = B x φ) :
    ∀ᵐ x ∂P.restrict r.positive, M x = B x := by
  obtain ⟨T, hT, hs⟩ := plane_small_tests P r hr hU
  exact plane_constant_of_small P r hr M B hM hB h0 T hT hs

end IGBlueprint.PrintedIV
