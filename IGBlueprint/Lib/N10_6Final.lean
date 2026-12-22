import IGBlueprint.Lib.N10_6Rates
import IGBlueprint.Lib.N10_6Join
import IGBlueprint.Lib.N10_6Boxes
import IGBlueprint.Lib.N10_6Restart
import IGBlueprint.Lib.N10_6Stop
import IGBlueprint.Lib.N10_6Tilt
import IGBlueprint.Lib.N10_6Width

/-!
# Node 10.6: the assembly

`fresh_comparison` is the statement of node 10.6. A balanced time exists apart from an event of
small probability (`width106`), it gives a cut at a positive live time (`stop106`), the rest of the
stage after the cut is a fresh sample given the stopped data (`restart106`), the grouped chord
replaces the word at small cost in total variation (`boxes106`), and `join106` couples the two.
The reversal cost is `tilt106`, and `rates106` chooses one prefactor and one exponent.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N10_6

open IGBlueprint IGBlueprint.Lib

/-- **Node 10.6.** The coupling of a stage after its balanced cut with a fresh sample of the
grouped law, and the cost of reversal. -/
theorem fresh_comparison (k : ℝ) (hk : ordinary k) (l r : List ℝ) :
    ∃ ε C c δ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ 0 < δ ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    -2 < w.total .right →
      ReverseCost k (w.total .left) (w.total .right) ε C δ ∧
      ∀ b R : ℝ, 0 < b → (∀ x ∈ w.marks, |x| ≤ b) → 2 ≤ R →
        FreshComparison k w b R ε (C*R^(-c)) := by
  obtain ⟨ε, C₀, c, he, hC₀, hc, hw⟩ := width106 k hk l r
  obtain ⟨A, hA, hs⟩ := stop106 k hk l r ε C₀ c he hC₀ hc hw
  obtain ⟨D, a, hD, ha, ht⟩ := boxes106 k hk l r ε he
  obtain ⟨B, δ, hB, hδ, hrev⟩ := tilt106 k hk l r ε
  obtain ⟨C, d, hC, hd, hBC, hcost⟩ := rates106 hA hB hD hc ha
  refine ⟨ε, C, d, δ, he, hC, hd, hδ, ?_⟩
  intro w hw₁ hw₂ hw₃ hw₄
  have h : Input106 k l r w := ⟨hw₁, hw₂, hw₃, hw₄⟩
  constructor
  · intro x y hxy v E p hE hp hprob
    exact (hrev w h x y hxy E p hE hp hprob).trans
      (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg hp δ))
  · intro b R hb hm hR
    have hr : Radius106 w b R := ⟨hb, hm, hR⟩
    obtain ⟨S, hS⟩ := hs w h b R hr
    exact join106 hk h hr hS (restart106 hk h hr hS)
      (hcost R hR).1 (ht w h b R hr) (hcost R hR).2

end IGBlueprint.Lib.N10_6
