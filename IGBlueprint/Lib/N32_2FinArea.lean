import IGBlueprint.Lib.N32_2FinAreaZero
import IGBlueprint.Lib.N32_2FinAreaScale
import IGBlueprint.Lib.N32_2FinAreaOrd

/-!
# Node 32.2, step 7: both sides of the origin have infinite area

`areaStep`: the step `AreaStep`. The points before `0` fill some ball (`near_lt`), and the law of the field is invariant under the
dilation by `2`, which preserves the dyadic points and carries the order along (`lt_dil`). So the points before `0` fill
balls of all radii (`area_top`). The same for the points after `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin

theorem dy_zero : (0 : ℂ) ∈ dyadicSeeds ⊤ := ⟨trivial, 0, 0, 0, by simp⟩

theorem dy_double : ∀ u ∈ dyadicSeeds ⊤, 2 * u ∈ dyadicSeeds ⊤ := by
  rintro _ ⟨-, j, a, b, rfl⟩
  exact ⟨trivial, j, 2 * a, 2 * b, by push_cast; ring⟩

theorem dy_half : ∀ u ∈ dyadicSeeds ⊤, u / 2 ∈ dyadicSeeds ⊤ := by
  rintro _ ⟨-, j, a, b, rfl⟩
  exact ⟨trivial, j + 1, a, b, by rw [pow_succ, div_div]⟩

/-- **Step `AreaStep`.** -/
theorem areaStep : AreaStep := by
  intro k hk F hF
  have : IsProbabilityMeasure (plaw (sd k)) := isProb_plaw (good hk)
  have hc : (dyadicSeeds ⊤).Countable := N31_2Fin.dy_countable
  have hW := worldStep hk hF _ hc
  have hs := lt_dil hk hF hc dy_double
  refine (area_top hc dense_dy dy_double dy_half (dilP_law hk (Real.log 2)) (P := fun u h => Lt (rays F (π / 2) h) u 0)
    (fun u hu => lt_meas hk hF hu dy_zero) ?_ ?_).and
    (area_top hc dense_dy dy_double dy_half (dilP_law hk (Real.log 2)) (P := fun u h => Lt (rays F (π / 2) h) 0 u)
    (fun u hu => lt_meas hk hF dy_zero hu) ?_ ?_)
  · filter_upwards [hs] with h hh u hu
    have := hh u hu 0 dy_zero
    rwa [mul_zero] at this
  · filter_upwards [hW] with h W using near_lt W dense_dy dy_zero
  · filter_upwards [hs] with h hh u hu
    have := hh 0 dy_zero u hu
    rwa [mul_zero] at this
  · filter_upwards [hW] with h W using near_gt W dense_dy dy_zero

end IGBlueprint.Lib.N32_2Fin
