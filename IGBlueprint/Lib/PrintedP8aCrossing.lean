/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
-/
import IGBlueprint.Lib.PrintedP8aBeside
import IGBlueprint.Lib.PrintedP8aAfter

/-!
# Two boundary flow lines which cross: the exceptional prime ends

`two_lines_finite_exceptional_ends` asks that the line which starts further to the left has the larger
or equal angle. The statement here is the same for lines which cross: the line on the left has the
smaller angle, and the angles differ by less than `π`, the range of the crossing theorem in
`InteractingSLE`. The case with the two lines exchanged follows by exchanging them.

The two alternatives speak only of the points of the traces in the closure of the component.

The proof splits the components by the sides of the two lines (`crossing_ends_of_sides`) and uses that
after their first common point the lines do not cross back (`lines_far_after`).

## Changes of statements

`EndsBetween` with the whole traces (`A ∩ ball p r ⊆ B` or `B ∩ ball p r ⊆ A`) is false for crossing
lines, as checked by hand: do not type it again. A crossing line may bounce off the other side of the
component. Only the traces inside `closure C` are to be compared, as below.

Example: `x < y` and `θ < φ < θ + π`, the second line `Y` crosses the first line `X` at
`X s₀ = Y t₀` and then bounces off `X` from the left. Let `C` be the component on the right of `X`
beyond `Y` up to time `t₀`. Every later bounce point `X r`, `r > s₀`, is on the frontier of `C`, and
near it neither trace lies inside the other, since `Y` leaves `X` on the other side. There are
infinitely many such points.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper renaming H → uhp
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open P8a

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Crossing lines.** Every component of the complement of the two traces which is not a component of
the complement of one of them has finitely many exceptional prime ends: at every other one the map has
a limit, near which one of the traces, as far as it lies in the closure of the component, is inside the
other one. -/
theorem crossing_lines_finite_exceptional_ends (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (η' : Ω → ℝ≥0 → ℂ) (ζ' : Ω → ℝ≥0∞)
    (hη' : InteractingSLE.IsFlowLine k b.value b.changes y φ P h η' ζ')
    (hxy : x < y) (hθφ : θ < φ) (hφθ : φ < θ + Real.pi) :
    ∀ᵐ ω ∂P,
      let A : Set ℂ := η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω}
      let B : Set ℂ := η' ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ' ω}
      ∀ z₀ ∈ H \ (A ∪ B),
        connectedComponentIn (H \ (A ∪ B)) z₀ ≠ connectedComponentIn (H \ A) z₀ →
        connectedComponentIn (H \ (A ∪ B)) z₀ ≠ connectedComponentIn (H \ B) z₀ →
        let C : Set ℂ := connectedComponentIn (H \ (A ∪ B)) z₀
        ∀ f : ℂ → ℂ, IsConformalBijection f (ball 0 1) C →
          ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
            ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
              ((p ∈ B ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, A ∩ closure C ∩ ball p r ⊆ B) ∨
                (p ∈ A ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, B ∩ closure C ∩ ball p r ⊆ A)) := by
  have hb' : InteractingSLE.IsPiecewiseConstantBoundaryData b.value b.changes := hb
  filter_upwards [ae_line P k x θ hk hk4 b hb h hh η ζ hη,
    ae_line P k y φ hk hk4 b hb h hh η' ζ' hη',
    InteractingSLE.AuditFix.crossesUponContact_holds hk hk4 b.value b.changes hb' hxy hθφ hφθ hh
      hη' hη,
    lines_far_after P k x y θ φ hk hk4 b hb h hh η ζ hη η' ζ' hη' hxy hθφ hφθ] with ω hL hL' hcon hfar
  intro A B z₀ hz₀ h1 h2 C f hf
  -- a line of zero lifetime is a point of the real line
  have hpoint : ∀ {T : Set ℂ} {w : ℝ}, T ⊆ {(w : ℂ)} → ∀ U : Set ℂ, H \ (T ∪ U) = H \ U := by
    intro T w hT U
    refine Subset.antisymm (sdiff_subset_sdiff_right subset_union_right)
      fun z hz => ⟨hz.1, fun hc => hc.elim (fun hc => ?_) hz.2⟩
    have h0 : (0 : ℝ) < z.im := hz.1
    rw [hT hc] at h0
    simp at h0
  by_cases hζ : 0 < ζ ω
  swap
  · have hA : A ⊆ {(x : ℂ)} := (trace_cases hL).1 hζ
    exact absurd (congrArg (fun X => connectedComponentIn X z₀) (hpoint hA B)) h2
  by_cases hζ' : 0 < ζ' ω
  swap
  · have hB : B ⊆ {(y : ℂ)} := (trace_cases hL').1 hζ'
    refine absurd (congrArg (fun X => connectedComponentIn X z₀) ?_) h1
    rw [union_comm]
    exact hpoint hB A
  have hX := goodLine hL hζ
  have hY := goodLine hL' hζ'
  by_cases hm : ∃ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ω ∧ (t : ℝ≥0∞) ≤ ζ' ω ∧ η ω s = η' ω t
  · obtain ⟨s, t, hs, ht, e⟩ := hm
    obtain ⟨t₀, s₀, hfc, -⟩ := hcon t s ht hs e.symm
    obtain ⟨⟨L₁, R₁, hS₁, hfar₁⟩, L₂, R₂, hS₂, hfar₂⟩ := hfar s₀ t₀ hfc
    obtain ⟨ht₀, hs₀, he, hmin⟩ := hfc
    exact crossing_ends_of_sides hX hY hs₀ ht₀ (Or.inr he.symm)
      (fun s t hs ht e => (hmin t s ht hs e.symm).symm) hS₁.symm hS₂ hfar₂ hfar₁ hz₀ h1 h2 hf
  · have hne : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ω → (t : ℝ≥0∞) ≤ ζ' ω → η ω s ≠ η' ω t :=
      fun s t hs ht e => hm ⟨s, t, hs, ht, e⟩
    obtain ⟨L₁, R₁, hS₁, hd₁⟩ := misses_of_merge hX hY
      (fun s t hs ht e => absurd e.symm (hne t s ht hs))
      (fun t s ht hs e => hne s t hs.le ht.le e.symm)
    obtain ⟨L₂, R₂, hS₂, hd₂⟩ := misses_of_merge hY hX
      (fun s t hs ht e => absurd e (hne s t hs ht))
      (fun t s ht hs e => hne t s ht.le hs.le e)
    exact crossing_ends_of_sides hX hY (s₀ := 0) (t₀ := 0) (by simp) (by simp) (Or.inl ⟨rfl, rfl⟩)
      (fun _ _ _ _ _ => ⟨zero_le, zero_le⟩) hS₁.symm hS₂
      (fun z hz => (disjoint_left.1 hd₂ hz.1 hz.2).elim)
      (fun z hz => (disjoint_left.1 hd₁ hz.1 hz.2).elim) hz₀ h1 h2 hf

end IGBlueprint.PrintedIV
