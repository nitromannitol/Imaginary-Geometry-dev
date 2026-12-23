import IGBlueprint.Lib.N79_1FedRwdPts
import IGBlueprint.Lib.N4_5I

/-!
# `RawFlat` of node 79.1: the texts of the parts

Let `c` be the wall line, `L` the line of angle 0, both moved to the root 0, and let `d` be a door at the wall `c ∩ (closed ball)`.

* `ChartPart` (complex analysis, no field, no `L`): the open door is in one pocket `p` of `c`, and `Φ = p.chart⁻¹ ∘ Θ` is a chart (`Inner`) from the half disc of the door
  into the half-plane, with its flat side on the shore of `c`. The field of the pocket, read by `Φ`, is the field of the door for one turn `n` of the door.
* `BranchPart` (plane topology, no field): where `L` is at the wall in the door, it is a contact of the branch `p.branch L` with the real line, and near it the two traces agree.
* `ArcPart`: the two lines have no common arc.
* `LinePart` (one line in the half-plane): read by an `Inner` chart at which the data are constant, a flow line is near each contact a line of the field with this constant.
* `EventPart` (measurability): for one door and one **fixed** value `v` of the constant the good set is an event. The value has to be fixed: `flatLine q v c ε y` is an
  arbitrary version for each `v`, so nothing is known of it as a function of `v` and the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedRwf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd
open IGBlueprint.AnnularCut (halfDisc)

/-- A chart from the half disc of radius `2ε` about `-c` into the half-plane. It is real on the real line, and `a` is the argument of `Φ'` which is 0 there. -/
structure Inner (Φ : ℂ → ℂ) (a : ℂ → ℝ) (c ε : ℝ) : Prop where
  pos : 0 < ε
  diff : DifferentiableOn ℂ Φ {ζ : ℂ | ‖ζ + c‖ < 2 * ε}
  inj : InjOn Φ {ζ : ℂ | ‖ζ + c‖ < 2 * ε}
  real : ∀ x : ℝ, |x + c| < 2 * ε → (Φ x).im = 0
  up : ∀ ζ : ℂ, ‖ζ + c‖ < 2 * ε → 0 < ζ.im → 0 < (Φ ζ).im
  lift : Lift (points (halfDisc c (2 * ε))) Φ a
  zero : ∀ x : ℝ, |x + c| < 2 * ε → Tendsto a (𝓝[points (halfDisc c (2 * ε))] (x : ℂ)) (𝓝 0)

/-- **Part (complex analysis).** -/
def ChartPart : Prop := ∀ c : Curve, N4_5I.Good c → ∀ (d : Door) (o ρ : ℝ), d.On (wallOf c o ρ) o ρ →
  ∃ p : Pocket, p.ofChord c ∧ ∃ (Φ : ℂ → ℂ) (a : ℂ → ℝ), Inner Φ a d.c d.ε ∧ (∀ x : ℝ, |x + d.c| < 2 * (d.ε : ℝ) → (Φ x).re ∈ p.side.opp.ray) ∧
    (∀ ζ ∈ d.low, p.chart (pt (Φ ζ)) = pt (d.Θ ζ)) ∧
      ∃ n : ℤ, ∀ (q : ℝ) (h : HField), coordField (halfDisc d.c d.ε) Φ a (chi q) (p.inPocket q h) = (turn n d).read (chi q) h

/-- `L` has no arc on `c`. -/
def Apart (L c : Curve) : Prop := ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ t ∈ Ioo u v, L.run t ∉ c.trace

/-- **Part (plane topology).** -/
def BranchPart : Prop := ∀ (c L : Curve) (s : Side), N4_5I.Good c → Pasted c L s → Apart L c → ∀ (d : Door) (o ρ : ℝ), d.On (wallOf c o ρ) o ρ →
  ∀ p : Pocket, p.ofChord c → ∀ (Φ : ℂ → ℂ) (a : ℂ → ℝ), Inner Φ a d.c d.ε → (∀ x : ℝ, |x + d.c| < 2 * (d.ε : ℝ) → (Φ x).re ∈ p.side.opp.ray) →
    (∀ ζ ∈ d.low, p.chart (pt (Φ ζ)) = pt (d.Θ ζ)) → ∀ τ ∈ Ioo (0:ℝ) 1, d.At id L τ →
      p.side = s ∧ ∃ x₁ : ℝ, |x₁ + d.c| < d.ε ∧ L.run τ = pt (d.Θ x₁) ∧ (∃ σ ∈ Ioo (0:ℝ) 1, (p.branch L).run σ = pt (Φ x₁)) ∧
        ∀ O' ∈ 𝓝 (Φ x₁), ∃ O ∈ 𝓝 (L.run τ), ∀ w ∈ O, w ∈ L.trace ↔ ∃ ζ ∈ d.low, Φ ζ ∈ O' ∧ pt (Φ ζ) ∈ (p.branch L).trace ∧ w = pt (d.Θ ζ)

/-- **Part: no common arc.** -/
def ArcPart : Prop := ∀ q : ℝ, flowing q → ∀ b : Steps, b.valid → Const b → ∀ x θ : ℝ, θ ≠ 0 → (b.word q x 0).ready → (b.word q x θ).ready →
  ∀ᵐ h ∂b.law, Apart (b.line q x 0 h) (b.line q x θ h)

/-- **Part (one line in the half-plane).** -/
def LinePart : Prop := ∀ q : ℝ, flowing q → ∀ V, Reader V → ∀ w : Word, w.legal → ∀ (v : ℝ) (c ε : ℚ) (Φ : ℂ → ℂ) (a : ℂ → ℝ), Inner Φ a c ε →
  (∀ x : ℝ, |x + c| < 2 * (ε : ℝ) → (Φ x).re ≠ 0 ∧ ((Φ x).re ∉ w.marks → w.heights q (Φ x).re = v)) →
    ∀ᵐ k ∂paired q w, let g := coordField (halfDisc c ε) Φ a (chi q) k.2
      V c ε g = v ∧ ∀ σ ∈ Ioo (0:ℝ) 1, ∀ x₁ : ℝ, |x₁ + c| < ε → k.1.run σ = pt (Φ x₁) →
        ∃ y : ℚ, |(y : ℝ) - c| < ε ∧ ((flat v).word q (-(y : ℝ)) 0).ready ∧ (flatLine q v c ε y g).trace ⊆ pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ ≤ ε} ∧
          ∃ O ∈ 𝓝 (Φ x₁), ∀ z ∈ O, pt z ∈ k.1.trace ↔ ∃ ζ : ℂ, 0 ≤ ζ.im ∧ ‖ζ + c‖ < 2 * ε ∧ pt ζ ∈ (flatLine q v c ε y g).trace ∧ z = Φ ζ

/-- `TurnGood`, where the constant read in the door is the given `v`. -/
def ValueGood (q : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (v : ℝ) (b : Steps) (x θ o ρ : ℝ) (d : Door) (h : HField) : Prop :=
  d.On (wallOf (b.line q x θ h) o ρ) o ρ → ∀ τ ∈ Ioo (0:ℝ) 1, d.At id (b.line q x 0 h) τ →
    ∃ n : ℤ, V d.c d.ε ((turn n d).read (chi q) h) = v ∧ ∃ y : ℚ, d.Fine q v y ∧
      ∃ O ∈ 𝓝 ((b.line q x 0 h).run τ), ∀ w ∈ O, w ∈ (b.line q x 0 h).trace ↔ w ∈ (turn n d).trail q v y ((turn n d).read (chi q) h)

theorem ValueGood.turn {q v x θ o ρ : ℝ} {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} {b : Steps} {d : Door} {h : HField}
    (H : ValueGood q V v b x θ o ρ d h) : TurnGood q V b x θ o ρ d h := fun h1 τ hτ h2 => by
  obtain ⟨n, e, y, h3, h4⟩ := H h1 τ hτ h2
  exact ⟨n, y, by rw [e]; exact h3, by rw [e]; exact h4⟩

/-- **Part (measurability).** -/
def EventPart : Prop := ∀ q : ℝ, flowing q → ∀ V, Reader V → ∀ (v : ℝ) (b : Steps), b.valid → ∀ (x θ : ℝ) (o ρ : ℚ) (d : Door) (μ : Measure HField) [IsFiniteMeasure μ],
  NullMeasurableSet {h | ValueGood q V v b x θ o ρ d h} μ

end IGBlueprint.Lib.N79_1FedRwf
