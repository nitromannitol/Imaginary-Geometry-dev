import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1_CorrectShift
import IGBlueprint.Lib.N26_1ShiftInvariance

/-! Node 27.1, cards 281 and 282 and piece 1.08: the placement after an index shift. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open Q025


theorem ShiftFlank {b : PlaneRay} {s k : ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ} (hk : flowing k)
    (hc : IsClosed (b.trace s)) (hb : b.hasBanks (Seed.flow k 0 0) s)
    (hf : MapsTo f IGBlueprint.H (b.outside s)) (ha : bankFlank b s k f a) (j : ℤ) :
    bankFlank (b.addIndex j) s k f (fun z => a z + (j : ℝ)*fullTurn) := by
  obtain ⟨⟨hac, harg⟩, ⟨M, hM⟩, ht⟩ := ha
  have he := CorrectShift (a := a) hk hc hb hf j
  refine ⟨⟨hac.add continuousOn_const, fun z hz => ?_⟩, ⟨M, ?_⟩, ?_⟩
  · obtain ⟨h0, h1⟩ := harg z hz
    refine ⟨h0, ?_⟩
    rw [N26_1.cis_add_int_fullTurn]
    exact h1
  · filter_upwards [hM, self_mem_nhdsWithin] with z h1 h2
    have e := he h2
    simp only at e
    rw [e]
    exact h1
  · filter_upwards [ht] with t h1 h2
    exact (h1 h2).congr' (eventually_nhdsWithin_of_forall fun z hz => (he hz).symm)

namespace Q025

theorem shiftPlacement {b : PlaneRay} {t k : ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ} {e : Side} {y : ℝ}
    (hk : flowing k) (hc : IsClosed (b.trace t)) (hb : b.hasBanks (Seed.flow k 0 0) t)
    {n : ℤ} (hp : placedBank b t k e n y f a) (j : ℤ) :
    placedBank (b.addIndex j) t k e (n+j) y f (fun z => a z + (j : ℝ)*fullTurn) := by
  obtain ⟨hy, hd, hi, hm, hfl, ha, h0, hyy, hz, hy1, hs⟩ := hp
  have hout : MapsTo f IGBlueprint.H (b.outside t) := by
    intro z hz' hmem
    have h := hm hz'
    have hsub : points (bankWindow b t) ⊆ points (around hWin Complex.I) \ b.trace t :=
      interior_subset
    exact (hsub h).2 hmem
  refine ⟨hy, hd, hi, hm, ShiftFlank hk hc hb hout hfl j, ?_, h0, hyy, hz, hy1, hs⟩
  filter_upwards [ha] with u hu
  have h := hu.add_const ((j : ℝ)*fullTurn)
  rwa [Int.cast_add, add_mul]

end Q025

end IGBlueprint.Lib.N27_1
