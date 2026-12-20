import IGBlueprint.Lib.N35_2LastGapReturns
import IGBlueprint.Lib.N21_1PairWindowRestart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair

/-- The terminal angular gap of any nonempty legal radial word visits
the antipodal point at arbitrarily large radial times. -/
theorem ae_last_gap_antipodal {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) (hc : -2 < a.total) (hn : 0 < a.data.length) :
    ∀ᵐ r ∂radial q μ a, ∀ N : ℕ, ∃ t : ℝ≥0, (N:ℝ≥0) ≤ t ∧ r.gap a (lastLabel a hn) t = π := by
  obtain ⟨P,hP,F,X,hX,hXc,hLaw⟩ := exists_radialCode_experiment (μ := μ) hq ha.1 (legal_not_killed ha)
  letI : IsProbabilityMeasure P := hP
  let L := π*(∑ i : a.Idx, |a.ρ i|)
  let A := (2*π+|q*μ|+L+1)/Real.sqrt q
  have hpos : 0 < gaussianReal 0 1 (Ioi A) := by
    by_contra h
    have he := gaussianReal_absolutelyContinuous' 0 one_ne_zero (le_zero_iff.1 (le_of_not_gt h))
    rw [Real.volume_Ioi] at he
    exact ENNReal.top_ne_zero he
  have hneg : 0 < gaussianReal 0 1 (Iio (-A)) := by
    by_contra h
    have he := gaussianReal_absolutelyContinuous' 0 one_ne_zero (le_zero_iff.1 (le_of_not_gt h))
    rw [Real.volume_Iio] at he
    exact ENNReal.top_ne_zero he
  have hp := ae_unit_increment_frequent hX.2.2.1 measurableSet_Ioi hpos
  have hm := ae_unit_increment_frequent hX.2.2.1 measurableSet_Iio hneg
  rw [←hLaw]
  apply ae_radial_of_experiment hX.2.1 hXc
  filter_upwards [hp,hm,hX.2.2.2.2] with x hxplus hxminus hx
  have hlife := life_top_of_legal ha hx
  let j := lastLabel a hn
  exact midpoint_returns (m := q*μ) (L := L) hq hc (by dsimp [L]; positivity)
    (passive_gap_of_global hx hlife j).1
    (fun t => ((ordered_cut_iff a (X x) t).1 (hx.2 t (by simp [hlife])).1).2 j)
    (fun t => ((hx.2 t (by simp [hlife])).2.2.1 j).1)
    (last_gap_variation_bound hx hlife hn)
    (last_gap_equation hx (codeNoise_zero x) hlife j) hxplus hxminus

end IGBlueprint.Lib.N35_2
