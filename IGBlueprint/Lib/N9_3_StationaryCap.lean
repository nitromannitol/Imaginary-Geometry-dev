import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N3_2FreeLaw
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_PhysicalDisk
import IGBlueprint.Lib.N9_3_HitSet
import IGBlueprint.Lib.N9_3_UpdateRadius

set_option autoImplicit false

/-! 9.3/09. The uniform cap bound for stationary laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base

theorem StationaryCap (k : ℝ) (hk : ordinary k) (n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ q ∈ Ioo (0 : ℝ) (1/4),
    ∀ p : Profile, p.valid → p.one = none → p.bounded n B →
      ∀ μ, p.stationary k μ → ∀ x : ℝ, x ≠ 0 →
        μ.real (N9_2.approaches x (q^3)) ≤ C * q^a := by
  obtain ⟨C, a, hC, ha, hstrip⟩ := PhysicalDisk k B hk hB
  refine ⟨(2*(n:ℝ)+4)*C, a, by positivity, ha, fun q hq p hp ho hb μ hμ x hx => ?_⟩
  obtain ⟨J, hj, hJμ⟩ := hμ
  set s : Side := if x < 0 then Side.right else Side.left with hs
  have hxs : x ∈ s.opp.ray := by
    by_cases h : x < 0
    · rw [hs, if_pos h]
      show 0 < (-1:ℝ) * x
      linarith
    · rw [hs, if_neg h]
      show 0 < (1:ℝ) * x
      rw [one_mul]
      exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm hx)
  have ht : avoid k ≤ B := by
    have h := hk.2
    have : avoid k ≤ 0 := by unfold avoid; linarith
    linarith
  have h := UpdateRadius hk hC ha hstrip hq hxs hp ho hb ht hj
  have hA : MeasurableSet (N9_2.approaches x (q^3)) := HitSet x (q^3 * |x|)
  have hnew : AEMeasurable Update.new J := hj.2.2.2.2.2.1
  have e : μ (N9_2.approaches x (q^3)) = J {z | z.new ∈ N9_2.approaches x (q^3)} := by
    rw [← hJμ, Measure.map_apply_of_aemeasurable hnew hA]
    rfl
  have hq0 : 0 < q := hq.1
  have hqa : 0 ≤ q^a := Real.rpow_nonneg hq0.le _
  rw [measureReal_def, e]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

end IGBlueprint.Lib.N9_3
