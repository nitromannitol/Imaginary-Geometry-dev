import IGBlueprint.Lib.N7_4FinBB

/-!
# Node 7.4: the law of two cut lines from one point

`lawA`: the first line up to its exit from the ball of radius `R`, then the second line in the rest of the
domain, cut at the same exit. `lawB`: the same with the second line first. `Agr`: one function of the two cut
lines whose means give the pair in both orders.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (aff)

/-- The law of the two lines cut at the exit of the ball of radius `R`, the first line first. -/
def lawA (k : ℝ) (s : Side) (w : Word) (R : ℝ) (G : Curve × Curve → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ Y, G (N8_3Fin.cut R a.path,
      N8_3Fin.cut R (Y.map (a.zipChart (exT R a) ∘ aff 1 (flk s a (exT R a)))))
    ∂chordal k (sw k s (hh k s) w a (exT R a)) ∂stageLaw k w

/-- The law of the two lines cut at the exit of the ball of radius `R`, the second line first. -/
def lawB (k : ℝ) (s : Side) (w : Word) (R : ℝ) (G : Curve × Curve → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ b, ∫⁻ c, G (N8_3Fin.cut R (c.map (b.zipChart (exT R b) ∘ aff 1 (flk s.opp b (exT R b)))),
      N8_3Fin.cut R b.path)
    ∂chordal k (sw k s.opp (-hh k s) (oword k s w 0) b (exT R b)) ∂stageLaw k (oword k s w 0)

/-- The law `J` of the two lines in the order first line, second line, the kernel `J₂` for the other order, and
one function of the two cut lines whose means give both, for small radii. -/
def Agr (k : ℝ) (s : Side) (w : Word) (J : Measure (Curve × Curve)) (J₂ : Curve → Measure Curve) : Prop :=
  ∃ X : ℝ, 0 < X ∧ ∀ R, 0 < R → R < X →
    (∀ Ψ : Curve × Curve → ℝ≥0∞, Measurable Ψ → (∀ z, Ψ z ≤ 1) →
      ∃ K : Curve × Curve → ℝ≥0∞, Measurable K ∧ (∀ z, K z ≤ 1) ∧ ∫⁻ z, Ψ z ∂J = lawA k s w R K ∧
        lawB k s w R K ≤ ∫⁻ Y, ∫⁻ c, Ψ (c, Y) ∂J₂ Y ∂chordal k (oword k s w 0)) ∧
    ∃ K : Curve × Curve → ℝ≥0∞, Measurable K ∧ (∀ z, K z ≤ 1) ∧ 1 - J univ = lawA k s w R K ∧
      lawB k s w R K ≤ 1 - ∫⁻ Y, J₂ Y univ ∂chordal k (oword k s w 0)

end IGBlueprint.Lib.N7_4Fin
