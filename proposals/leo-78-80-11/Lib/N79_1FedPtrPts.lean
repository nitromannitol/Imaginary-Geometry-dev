import IGBlueprint.Lib.N79_1FedRwfPts
import IGBlueprint.Lib.N79_1FedPteTxt

/-!
# `RawFlatS` of node 79.1: the texts of the parts with the side of the root

The parts `LinePart` and `EventPart` of `RawFlat`, each with one more clause.

* `LinePartS`: the root `-y` of the line of the constant data and the root 0 of the given line are on the same side of the contact, `0 < (Φ x₁).re * (x₁ + y)`.
* `EventPartS`: the good set with the clause `Door.Side` is an event.

The sign: the flat side of the door is mapped to `p.side.opp.ray`, and `p.side` is `right` for a wall of an angle `θ > 0`. So `θ > 0` gives `Φ x₁ < 0`, hence
`x₁ + y < 0`, which is `0 < (-θ) * (x₁ + y)`; the case `θ < 0` is mirrored.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtr

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd IGBlueprint.Lib.N79_1FedRwf
open IGBlueprint.Lib.N79_1FedPte (TurnGoodS)
open IGBlueprint.AnnularCut (halfDisc)

/-- **Part (one line in the half-plane), with the side of the root.** -/
def LinePartS : Prop := ∀ q : ℝ, flowing q → ∀ V, Reader V → ∀ w : Word, w.legal → ∀ (v : ℝ) (c ε : ℚ) (Φ : ℂ → ℂ) (a : ℂ → ℝ), Inner Φ a c ε →
  (∀ x : ℝ, |x + c| < 2 * (ε : ℝ) → (Φ x).re ≠ 0 ∧ ((Φ x).re ∉ w.marks → w.heights q (Φ x).re = v)) →
    ∀ᵐ k ∂paired q w, let g := coordField (halfDisc c ε) Φ a (chi q) k.2
      V c ε g = v ∧ ∀ σ ∈ Ioo (0:ℝ) 1, ∀ x₁ : ℝ, |x₁ + c| < ε → k.1.run σ = pt (Φ x₁) →
        ∃ y : ℚ, |(y : ℝ) - c| < ε ∧ ((flat v).word q (-(y : ℝ)) 0).ready ∧ 0 < (Φ x₁).re * (x₁ + y) ∧
          (flatLine q v c ε y g).trace ⊆ pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ ≤ ε} ∧
            ∃ O ∈ 𝓝 (Φ x₁), ∀ z ∈ O, pt z ∈ k.1.trace ↔ ∃ ζ : ℂ, 0 ≤ ζ.im ∧ ‖ζ + c‖ < 2 * ε ∧ pt ζ ∈ (flatLine q v c ε y g).trace ∧ z = Φ ζ

/-- `ValueGood`, and the root of the line in the door is on the side of the root of the wall. -/
def ValueGoodS (q : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (v : ℝ) (b : Steps) (x θ o ρ : ℝ) (d : Door) (h : HField) : Prop :=
  d.On (wallOf (b.line q x θ h) o ρ) o ρ → ∀ τ ∈ Ioo (0:ℝ) 1, d.At id (b.line q x 0 h) τ →
    ∃ n : ℤ, V d.c d.ε ((turn n d).read (chi q) h) = v ∧ ∃ y : ℚ, d.Fine q v y ∧ d.Side id (b.line q x 0 h) τ (-θ) y ∧
      ∃ O ∈ 𝓝 ((b.line q x 0 h).run τ), ∀ w ∈ O, w ∈ (b.line q x 0 h).trace ↔ w ∈ (turn n d).trail q v y ((turn n d).read (chi q) h)

theorem ValueGoodS.turn {q v x θ o ρ : ℝ} {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} {b : Steps} {d : Door} {h : HField}
    (H : ValueGoodS q V v b x θ o ρ d h) : TurnGoodS q V b x θ o ρ d h := fun h1 τ hτ h2 => by
  obtain ⟨n, e, y, h3, h5, h4⟩ := H h1 τ hτ h2
  exact ⟨n, y, by rw [e]; exact h3, h5, by rw [e]; exact h4⟩

/-- **Part (measurability), with the side of the root.** -/
def EventPartS : Prop := ∀ q : ℝ, flowing q → ∀ V, Reader V → ∀ (v : ℝ) (b : Steps), b.valid → ∀ (x θ : ℝ) (o ρ : ℚ) (d : Door) (μ : Measure HField) [IsFiniteMeasure μ],
  NullMeasurableSet {h | ValueGoodS q V v b x θ o ρ d h} μ

end IGBlueprint.Lib.N79_1FedPtr
