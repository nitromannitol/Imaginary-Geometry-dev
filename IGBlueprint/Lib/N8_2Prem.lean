import IGBlueprint.Updates

/-!
# Node 8.2: the word-level clause of 8.1 as an exact Lib premise (C1 board draft)

The frozen `n8_1` (S08) states its word-level clause with the S08 definitions `Moving`, `SplitAt`,
`AllowedSplits`, `JoinedStages`, `HighProb`, `Align` and `position`. A Lib module cannot import S08,
so `N81Words k` writes that clause with those definitions unfolded, word for word. No definition is
duplicated and no statement is changed. The n8_2 body in S08 instantiates it as `(n8_1 k hk).1`, by
definitional unfolding; audits/AuditN81Words.lean checks this against the frozen statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Prem

open IGBlueprint

/-- The word-level clause of the frozen `n8_1 k hk`, with the S08 definitions unfolded. -/
def N81Words (k : ℝ) : Prop :=
  ∀ (w : Word) (v : ℕ → Word),
    (w.ready ∧ (∀ n, (v n).ready) ∧
      (∀ n s, ((v n).atSide s).map Prod.snd = (w.atSide s).map Prod.snd) ∧
      (∀ n s i, ((w.atSide s).getD i (0,0)).1 = 0 ↔ (((v n).atSide s).getD i (0,0)).1 = 0) ∧
      ∀ s i, Tendsto (fun n => (((v n).atSide s).getD i (0,0)).1) atTop
        (𝓝 ((w.atSide s).getD i (0,0)).1)) →
    (∀ x, (x ≠ 0 ∧ ∃ s i j, ((w.atSide s).getD i (0,0)).1 = x ∧
        ((w.atSide s).getD j (0,0)).1 = x ∧
        ∃ n, (((v n).atSide s).getD i (0,0)).1 ≠ (((v n).atSide s).getD j (0,0)).1) →
      ∀ᵐ c ∂chordal k w, x ∉ c.realTrace) →
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      (∀ n, Coupling (J n) (stageLaw k w) (stageLaw k (v n))) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => J n {x | ¬ ∃ d : ℝ≥0, 0 < d ∧ |(d : ℝ) - 1| ≤ ε n ∧
          x.2.life = (d : ℝ≥0∞)^2 * x.1.life ∧
          ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ x.1.life →
            x.2.η (d^2*t) = (d : ℂ) * x.1.η t ∧ x.2.W (d^2*t) = d * x.1.W t}) atTop (𝓝 0)

end IGBlueprint.Lib.N8_2Prem
