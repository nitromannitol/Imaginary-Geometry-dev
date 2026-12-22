import IGBlueprint.Lib.N29_8TestDefs

/-! The transit curve with its canonical time, and the countably many eligible
cuts of the selected branch (node 29.8). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_8

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The transit curve with its canonical time: half capacity plus largest modulus. -/
def Transit (Q : Measure Ω) (c : Ω → Curve) (X : Ω → HalfPath) (W : Ω → ℝ≥0 → ℝ) : Prop :=
  (∀ t, Measurable fun x => (X x).η t) ∧
  ∀ᵐ x ∂Q, (X x).valid ∧ Function.Injective (X x).η ∧ (X x).driven (W x) ∧
    (∀ t, W x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t)) ∧
    c x = completedTrace (X x).η ⊤ ∧
    ∀ t : ℝ≥0, (t : ℝ) = ((X x).cap t : ℝ) + sSup ((fun z => ‖z‖) '' (X x).track t)

/-- The countably many eligible cuts: at level `n`, cut `k` is eligible on `E n k`,
has curve time `R n k` and record `G n k`; later cuts have later times and know
the earlier ones; the eligible times become dense. -/
def Cuts (Q : Measure Ω) (p : Seed) (d : ℝ) (Y : Ω → HField) (X : Ω → HalfPath)
    (W : Ω → ℝ≥0 → ℝ) (E : ℕ → ℕ → Set Ω) (R : ℕ → ℕ → Ω → ℝ≥0)
    (G : ℕ → ℕ → MeasurableSpace Ω) : Prop :=
  (∀ n k, Tests Q p d Y X W (R n k) (E n k) (G n k)) ∧
  (∀ n k, Known Q (G n k) (E n k)) ∧
  (∀ n j k, j < k → (∀ᵐ x ∂Q, x ∈ E n j → x ∈ E n k → R n j x ≤ R n k x) ∧
    ∀ s : ℝ≥0, Known Q (G n k) (E n k ∩ E n j ∩ {x | s < R n j x})) ∧
  (∀ n k (s : ℝ≥0) (B : Set ℂ), MeasurableSet B →
    Known Q (G n k) (E n k ∩ {x | s ≤ R n k x ∧ (X x).η s ∈ B})) ∧
  ∀ᵐ x ∂Q, ∀ t ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop,
    ∃ k, x ∈ E n k ∧ t < R n k x ∧ R n k x < t + ε

end IGBlueprint.Lib.N29_8

end
