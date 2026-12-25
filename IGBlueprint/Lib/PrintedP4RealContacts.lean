import InteractingSLE.Frozen.Spec.IsFlowLine_stays_right_of_lt
import InteractingSLE.Frozen.Spec.IsFlowLine_merges_of_contact
import InteractingSLE.Frozen.Spec.IsFlowLine_crosses_of_lt_of_contact
import InteractingSLE.Frozen.Spec.IsFlowLine_start_or_terminal_of_contact_of_critical
import InteractingSLE.Frozen.Spec.IsFlowLine_first_or_terminal_of_contact_of_critical
import InteractingSLE.Frozen.Spec.IsFlowLine
import InteractingSLE.Frozen.Spec.IsGFFWithBoundaryData
import InteractingSLE.Frozen.Spec.IsPiecewiseConstantBoundaryData
import InteractingSLE.Frozen.Spec.IsFirstContact
import InteractingSLE.Frozen.Spec.CrossesFromRightAt
import InteractingSLE.Frozen.Spec.AgreeAsCurvesAfter
import InteractingSLE.Frozen.Spec.HasOrderedProperCompletions

/-!
# Theorem 1.7 of Imaginary Geometry IV for two lines from the real line, angle gap below `π`

`D = ℍ`, `κ ∈ (0, 4)`. `η₁` starts at `x₁` with angle `θ₁`, `η₂` at `x₂ ≤ x₁` with angle `θ₂`. The gap is
`g = θ₁ − θ₂ < π` and `θc = πκ/(4−κ)`. In the print's terms the height difference of a common point is
`χ(θ₂ − θ₁) = −χg` (lines from the real line have no winding to add). NOT CHECKED: that the print's
definition by a conformal map gives this number at a pinch point on the real line.

COMMON POINTS: everywhere in the closed half-plane, on the real line as in `ℍ`, at TIMES BEFORE BOTH
LIFETIMES. End points are left out on purpose: at a common end the printed range can fail. Example, by
hand, not typed: boundary data `λ·(−1, κ−1, κ/2−3)` on the intervals cut at `x₂ < x₃`, `x₁ ∈ (x₂, x₃)`,
`θ₂ = 0`, `θ₁ = −θc`; both lines end at `x₃` with height difference `θc·χ = 2λ − πχ`, the excluded end.

Every clause is a case of a frozen theorem of Imaginary Geometry I: `stays_right_of_lt`,
`merges_of_contact`, `crosses_of_lt_of_contact`, and at the critical gap
`start_or_terminal_of_contact_of_critical` and `first_or_terminal_of_contact_of_critical`; where `x₁ = x₂`
and `g > 0`, with the two lines in the other order.

Out of scope: gap `π` and above.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

universe u

namespace IGBlueprint.PrintedIV

open InteractingSLE

/-- The interaction of two lines from the real line at a gap below `π`, at every common point before both
lifetimes. -/
theorem contacts_of_two_boundary_lines {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4)
    (b : ℝ → ℝ) (jumps : Finset ℝ) (hb : IsPiecewiseConstantBoundaryData b jumps)
    {x₁ x₂ θ₁ θ₂ : ℝ} (hx : x₂ ≤ x₁) (hg : θ₁ < θ₂ + π)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens} (hh : IsGFFWithBoundaryData P h b jumps)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (hη₁ : IsFlowLine κ b jumps x₁ θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine κ b jumps x₂ θ₂ P h η₂ ζ₂) :
    -- `g ≤ −θc`: no common point but a common start
    (π * κ / (4 - κ) ≤ θ₂ - θ₁ → ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₁ ω → (t : ℝ≥0∞) < ζ₂ ω →
      η₁ ω s = η₂ ω t → x₁ = x₂ ∧ s = 0 ∧ t = 0) ∧
    -- `g < 0`: they may touch and never cross
    (θ₁ < θ₂ → ∀ᵐ ω ∂P, ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζ₁ ω → (c : ℝ≥0∞) < ζ₂ ω →
      HasOrderedProperCompletions (η₁ ω) a (η₂ ω) c) ∧
    -- `g = 0`: from a common point on they agree as curves, until one ends
    (θ₁ = θ₂ → ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₁ ω → (t : ℝ≥0∞) < ζ₂ ω → η₁ ω s = η₂ ω t →
      AgreeAsCurvesAfter (η₁ ω) (ζ₁ ω) s (η₂ ω) (ζ₂ ω) t) ∧
    -- `g > 0`, two starts: they cross at the first common point and do not stay together afterwards
    (x₂ < x₁ → θ₂ < θ₁ → ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₁ ω → (t : ℝ≥0∞) < ζ₂ ω →
      η₁ ω s = η₂ ω t →
      ∃ s₀ t₀ : ℝ≥0, IsFirstContact (η₁ ω) (ζ₁ ω) (η₂ ω) (ζ₂ ω) s₀ t₀ ∧
        CrossesFromRightAt (η₁ ω) (ζ₁ ω) s₀ (η₂ ω) (ζ₂ ω) t₀ ∧
        (∀ a a' : ℝ≥0, s₀ ≤ a → a < a' → (a' : ℝ≥0∞) ≤ ζ₁ ω →
          ¬ η₁ ω '' Set.Ioo a a' ⊆ η₂ ω '' {t : ℝ≥0 | t₀ ≤ t ∧ (t : ℝ≥0∞) < ζ₂ ω}) ∧
        ∀ c c' : ℝ≥0, t₀ ≤ c → c < c' → (c' : ℝ≥0∞) ≤ ζ₂ ω →
          ¬ η₂ ω '' Set.Ioo c c' ⊆ η₁ ω '' {s : ℝ≥0 | s₀ ≤ s ∧ (s : ℝ≥0∞) < ζ₁ ω}) ∧
    -- `g ≥ θc`, two starts: no common point after the first
    (x₂ < x₁ → π * κ / (4 - κ) ≤ θ₁ - θ₂ → ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₁ ω →
      (t : ℝ≥0∞) < ζ₂ ω → η₁ ω s = η₂ ω t →
      IsFirstContact (η₁ ω) (ζ₁ ω) (η₂ ω) (ζ₂ ω) s t) ∧
    -- `g > 0`, one start: the order of the angles again, so no crossing
    (x₁ = x₂ → θ₂ < θ₁ → ∀ᵐ ω ∂P, ∀ c a : ℝ≥0, (c : ℝ≥0∞) < ζ₂ ω → (a : ℝ≥0∞) < ζ₁ ω →
      HasOrderedProperCompletions (η₂ ω) c (η₁ ω) a) ∧
    -- `g ≥ θc`, one start: no common point but the start
    (x₁ = x₂ → π * κ / (4 - κ) ≤ θ₁ - θ₂ → ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₁ ω →
      (t : ℝ≥0∞) < ζ₂ ω → η₁ ω s = η₂ ω t → s = 0 ∧ t = 0) := by
  have hc : (0 : ℝ) < π * κ / (4 - κ) := div_pos (mul_pos Real.pi_pos hκ) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hcrit
    have hθ : θ₁ < θ₂ := by linarith
    filter_upwards [IsFlowLine.start_or_terminal_of_contact_of_critical hκ hκ4 b jumps hb hx hθ hh
      hη₁ hη₂ hcrit] with ω H s t hs ht he
    exact (H s t hs.le ht.le he).resolve_right fun h' => hs.ne h'.1
  · intro hθ
    exact (IsFlowLine.stays_right_of_lt hκ hκ4 b jumps hb hx hθ hh hη₁ hη₂).1
  · intro hθ
    subst hθ
    filter_upwards [IsFlowLine.merges_of_contact hκ hκ4 b jumps hb hx hh hη₁ hη₂] with ω H s t hs ht he
    exact H s t hs.le ht.le he
  · intro hx' hθ
    exact (IsFlowLine.crosses_of_lt_of_contact hκ hκ4 b jumps hb hx' hθ hg hh hη₁ hη₂).1
  · intro hx' hcrit
    have hθ : θ₂ < θ₁ := by linarith
    filter_upwards [IsFlowLine.first_or_terminal_of_contact_of_critical hκ hκ4 b jumps hb hx' hθ hg hh
      hη₁ hη₂ hcrit] with ω H s t hs ht he
    exact (H s t hs.le ht.le he).resolve_right fun h' => hs.ne h'.1
  · intro hxx hθ
    exact (IsFlowLine.stays_right_of_lt hκ hκ4 b jumps hb hxx.le hθ hh hη₂ hη₁).1
  · intro hxx hcrit
    have hθ : θ₂ < θ₁ := by linarith
    filter_upwards [IsFlowLine.start_or_terminal_of_contact_of_critical hκ hκ4 b jumps hb hxx.le hθ hh
      hη₂ hη₁ hcrit] with ω H s t hs ht he
    rcases H t s ht.le hs.le he.symm with ⟨_, h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h2, h1⟩
    · exact absurd h1 ht.ne

end IGBlueprint.PrintedIV
