import IGBlueprint.Lib.PrintedP4Closed

/-!
# IG IV, Theorem 1.8 in the whole plane

The whole-plane case with ordinary lines of the interior statement: the escape condition holds, since
the domain is the whole plane.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

/-- **IG IV, Theorem 1.8 in the whole plane**, the field modulo `2πχ`, every line from a point of the plane.

Less than the printed theorem: the law is one Gaussian law given the paths with their relative integers,
and a mixture over the integers given the paths alone; boundary values are stated as odd reflection across
banks in charts at rational times; the continuation is the germ at current or rational times and, only when
no line is drawn completely, local joining by flow lines in rational discs. -/
def CommutationPlaneStmt : Prop :=
  ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω) (r : SurveyRun d m Ω),
    d.b = Background.plane (period d.p.q) → d.ordinary → r.legal P →
    ∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧ r.resumes P ∧
      (r.compact P → ∀ᵐ x ∂P, ∀ i s, tipFree r x i s → (r.current x i s ∨ ∃ q : ℚ, s = q) →
        outgoingFree r x i s ∧
        ∀ t, s < t → (∀ v ∈ Icc s t, tipFree r x i v) → followsNear r x i s t)

theorem commutationPlane : CommutationPlaneStmt := by
  intro n m Ω _ d P r hb hd hr
  obtain ⟨⟨M, hmk, hpr, hmix, -⟩, hres, hcom⟩ := theorem_1_8_holds.1 n m Ω d P r hr
  exact ⟨M, hmk, hpr, hmix, hres hd, fun hc => hcom hc hd⟩

end IGBlueprint.PrintedIV
