import IGBlueprint.S08Data
import IGBlueprint.Updates
import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N8_2ArcMeas
import IGBlueprint.Lib.N42_1ChartRead

/-!
# Node 8.4: the interfaces of the four pieces

`SmallFirst`, `UpMatch`, `DownLimit`, word for word as in the root check of node 8.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N8_2Arc
open IGBlueprint.Lib.N42_1ChartRead (K)

namespace IGBlueprint.Lib.N8_4

abbrev View := C(K,Sph) × Wall
abbrev Samples := Curve × (ℕ → Curve)

def SmallFirst (k : ℝ) : Prop :=
  ∀ (w : Wall) (a : ℕ → ℝ), w.valid → w.bottom < 0 →
    (∀ n, 0 < a n ∧ ∀ i, a n < w.pos i) → Tendsto a atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => stageLaw k (passWord k .left (w.changeBottom (a n)))
        {x | ¬ (x.life < ⊤ ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ x.life → ‖x.η t‖ < ε)})
        atTop (𝓝 0)

def OpensAtBottom (y : View) (v : ℕ → View) : Prop :=
  y.2.valid ∧ y.2.bottom < 0 ∧ (∀ r, 0 ≤ r → y.2.val r ≤ 0) ∧
  (∀ j, y.2.diff j ≠ 0) ∧
  Tendsto (fun n => (v n).1) atTop (𝓝 y.1) ∧
  ∃ (a : ℕ → ℝ) (w : ℕ → Wall),
    y.2.moving w ∧ Tendsto a atTop (𝓝 0) ∧
    (∀ n, 0 < a n ∧ ∀ i, a n < (w n).pos i) ∧
    ∀ᶠ n in atTop, (v n).2 = (⟨0,(a n,y.2.bottom) :: (w n).steps⟩ : Wall)

def UpMatch (k : ℝ) : Prop :=
  ∀ (w : Wall) (a : ℕ → ℝ), w.valid → w.bottom < 0 →
    (∀ n, 0 < a n ∧ ∀ i, a n < w.pos i) → Tendsto a atTop (𝓝 0) →
    ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ (ψ : ℕ → ℕ) (P : Measure Samples), StrictMono ψ ∧ IsProbabilityMeasure P ∧
      P.map Prod.fst = passLaw k .left w ∧
      (∀ n, P.map (fun z => z.2 n) =
        passLaw k .left (w.changeBottom (a (φ (ψ n))))) ∧
      ∀ᵐ z ∂P, OpensAtBottom (obs w z.1)
        (fun n => obs (w.changeBottom (a (φ (ψ n)))) (z.2 n))

def DownLimit (k : ℝ) : Prop :=
  ∀ (y : View) (v : ℕ → View), OpensAtBottom y v →
    WeakFor Curve.fd atTop (fun n => downKer k (v n)) (downKer k y)

end IGBlueprint.Lib.N8_4
