import IGBlueprint.Updates

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §8. Motion and splitting of vertices. Use coincident marks in the limit
to encode a split with fixed increments summing to the original increment. -/

def position (w : Word) (s : Side) (i : ℕ) := ((w.atSide s).getD i (0,0)).1

def Moving (w : Word) (v : ℕ → Word) : Prop :=
  w.ready ∧ (∀ n, (v n).ready) ∧
  (∀ n s, ((v n).atSide s).map Prod.snd = (w.atSide s).map Prod.snd) ∧
  (∀ n s i, position w s i = 0 ↔ position (v n) s i = 0) ∧
  ∀ s i, Tendsto (fun n => position (v n) s i) atTop (𝓝 (position w s i))

def SplitAt (w : Word) (v : ℕ → Word) (x : ℝ) : Prop :=
  x ≠ 0 ∧ ∃ s i j, position w s i = x ∧ position w s j = x ∧
    ∃ n, position (v n) s i ≠ position (v n) s j

def AllowedSplits (k : ℝ) (w : Word) (v : ℕ → Word) : Prop :=
  ∀ x, SplitAt w v x → ∀ᵐ c ∂chordal k w, x ∉ c.realTrace

def Wall.moving (u : Wall) (v : ℕ → Wall) : Prop :=
  u.valid ∧ (∀ n, (v n).valid ∧ (v n).bottom = u.bottom ∧
    (v n).steps.map Prod.snd = u.steps.map Prod.snd) ∧
  ∀ i : ℕ, Tendsto (fun n => ((v n).steps.getD i (0,0)).1) atTop
    (𝓝 (u.steps.getD i (0,0)).1)

def HighProb {X : Type} [MeasurableSpace X] (P : ℕ → Measure X) (E : ℕ → X → Prop) : Prop :=
  Tendsto (fun n => P n {x | ¬ E n x}) atTop (𝓝 0)

def Align (ε : ℝ) (a b : Stage) : Prop :=
  ∃ d : ℝ≥0, 0 < d ∧ |(d : ℝ) - 1| ≤ ε ∧
    b.life = (d : ℝ≥0∞)^2 * a.life ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life →
      b.η (d^2*t) = (d : ℂ) * a.η t ∧ b.W (d^2*t) = d * a.W t

def JoinedStages (k : ℝ) (w : Word) (v : ℕ → Word) (J : ℕ → Measure (Stage × Stage)) : Prop :=
  ∀ n, Coupling (J n) (stageLaw k w) (stageLaw k (v n))

def Wall.shieldLimit (u : Wall) (v : ℕ → Wall) (k : ℝ) (s : Side) (c : Curve) : Prop :=
  WeakFor Curve.fd atTop (fun n => shieldLaw k s (v n) c) (shieldLaw k s u c)

def Word.lastLeft (w : Word) (L : ℝ) : Word :=
  ⟨w.left ++ [(-L,-2 - w.total .left)], w.right⟩

def Beyond (w : Word) (B : ℝ) : Prop := ∀ x ∈ w.marks, |x| < B

def CommonCut (B L : ℝ) (a b : Stage) : Prop :=
  ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < b.life ∧
    (∀ u, u ≤ t → a.η u = b.η u ∧ a.W u = b.W u) ∧
    (∀ u : ℝ≥0, t ≤ u → B < ‖a.η u‖ ∧ B < ‖b.η u‖) ∧
    (b.life < ⊤ → ∃ x : ℝ, x ≤ -L ∧ b.endPoint = realPt x)

end IGBlueprint
