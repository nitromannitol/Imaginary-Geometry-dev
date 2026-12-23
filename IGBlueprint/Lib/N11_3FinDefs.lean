import IGBlueprint.S11BoxData

/-! # Node 11.3: the two facts on chords used for the departures

`Markov`: after the first hit of a closed set, the rest follows a tube with a probability which is at least a constant
wherever the tube has room beyond the arc; the set must not contain the goal, since a chord which meets the set only at its
end has no cut at a finite time. `Reverse`: for a chord whose word has the weights `r` at the start and `-r` at
one mark on each side, the law of the reversed path and the law of the chord of the reversed data are comparable on the
paths which stay away from the marks. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint

def Markov : Prop := ∀ (k δ B : ℝ), ordinary k → 0 < δ → 0 < B → ∀ (N : ℕ) (r : Side → ℝ), (∀ s, -2 < r s) →
  ∃ p : ℝ, 0 < p ∧ ∀ (d : ChordData) (T : Tube) (Z : Set Sph), d.good → d.bounded N B → d.w.legal → T.valid → T.n ≤ N →
    IsClosed Z → d.goal ∉ Z → ∃ q : Curve → ℝ≥0∞, Measurable q ∧
      (∀ S, MeasurableSet S → ∫⁻ y in S, q y ∂((d.law k).map fun c => c.through Z) ≤
        d.law k {z | z.through Z ∈ S ∧ T.follows (z.after (z.through Z))}) ∧
      ∀ᵐ y ∂((d.law k).map fun c => c.through Z), y.finish ∈ Z → y.start ∉ Z → T.beyond d r δ y → ENNReal.ofReal p ≤ q y

def Reverse : Prop := ∀ (k δ : ℝ), ordinary k → 0 < δ → ∀ r : Side → ℝ, (∀ s, -2 < r s) →
  ∃ M : ℝ, 0 < M ∧ ∀ (d : ChordData) (b : Side → ℝ), d.good →
    (∀ s, b s ∈ Icc δ δ⁻¹ ∧ d.w.atSide s = [(0, r s), (s.sign * b s, -r s)]) → ∀ G : Set Curve, MeasurableSet G →
    (∀ c, halfChord c → c.Simple → c.map d.f ∈ G → ∀ s, Disjoint c.trace (sBall (realPt (s.sign * b s)) δ)) →
      (d.law k).restrict G ≤ ENNReal.ofReal (Real.exp M) • ((d.reverse.law k).map Curve.rev).restrict G ∧
      ((d.reverse.law k).map Curve.rev).restrict G ≤ ENNReal.ofReal (Real.exp M) • (d.law k).restrict G

end IGBlueprint.Lib.N11_3Fin
