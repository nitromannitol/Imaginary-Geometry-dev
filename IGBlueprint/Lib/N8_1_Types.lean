import IGBlueprint.Updates
import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.Koebe
import IGBlueprint.S04Path
import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N2_7Life
import IGBlueprint.Lib.N4_4
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N4_5ObservableMean
import IGBlueprint.Lib.N4_5ZK
import IGBlueprint.Lib.N6_3Box
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N61_1S
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N62_4ProbeEvent
import InteractingSLE.Spec.Supplement.GW4LeafConn
import IGBlueprint.Lib.N8_2PassPrem

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint InteractingSLE IGBlueprint.Lib

def position (w : Word) (s : Side) (i : ℕ) := ((w.atSide s).getD i (0, 0)).1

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

def WallMoving (u : Wall) (v : ℕ → Wall) : Prop :=
  u.valid ∧ (∀ n, (v n).valid ∧ (v n).bottom = u.bottom ∧
    (v n).steps.map Prod.snd = u.steps.map Prod.snd) ∧
  ∀ i : ℕ, Tendsto (fun n => ((v n).steps.getD i (0, 0)).1) atTop
    (𝓝 (u.steps.getD i (0, 0)).1)

def HighProb {X : Type} [MeasurableSpace X] (P : ℕ → Measure X) (E : ℕ → X → Prop) : Prop :=
  Tendsto (fun n => P n {x | ¬ E n x}) atTop (𝓝 0)

def Align (ε : ℝ) (a b : Stage) : Prop :=
  ∃ d : ℝ≥0, 0 < d ∧ |(d : ℝ) - 1| ≤ ε ∧
    b.life = (d : ℝ≥0∞) ^ 2 * a.life ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life →
      b.η (d ^ 2 * t) = (d : ℂ) * a.η t ∧ b.W (d ^ 2 * t) = d * a.W t

def JoinedStages (k : ℝ) (w : Word) (v : ℕ → Word) (J : ℕ → Measure (Stage × Stage)) : Prop :=
  ∀ n, Coupling (J n) (stageLaw k w) (stageLaw k (v n))

def ShieldLimit (u : Wall) (v : ℕ → Wall) (k : ℝ) (s : Side) (c : Curve) : Prop :=
  WeakFor Curve.fd atTop (fun n => shieldLaw k s (v n) c) (shieldLaw k s u c)

def AlignAt (w v_n : Word) (ε : ℝ) (a b : Stage) : Prop :=
  ∃ d : ℝ≥0, 0 < d ∧ |(d : ℝ) - 1| ≤ ε ∧
    ((d : ℝ) = 1 ∨ ∃ s i, position w s i ≠ 0 ∧ (d : ℝ) = position v_n s i / position w s i) ∧
    b.life = (d : ℝ≥0∞) ^ 2 * a.life ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life →
      b.η (d ^ 2 * t) = (d : ℂ) * a.η t ∧ b.W (d ^ 2 * t) = d * a.W t) ∧
    (∀ s i, position w s i ≠ 0 → a.path.finish = realPt (position w s i) →
      position v_n s i = (d : ℝ) * position w s i)
end IGBlueprint.Lib.N8_1StageAlign
