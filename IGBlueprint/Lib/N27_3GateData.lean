import IGBlueprint.GateLines

/-!
The gate data with starts at `0` and `1`, in either order: four constant boundary values, two on
each side of each start, with cuts at `0`, `1/2` and `1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

def gateSteps (k a b : ℝ) : Steps :=
  ⟨fun t => if t < 0 then -lam k - a * chi k else if t < 1 / 2 then lam k - a * chi k
    else if t < 1 then -lam k - b * chi k else lam k - b * chi k, {0, 1 / 2, 1}⟩

def gateOf (k : ℝ) (sw : Bool) (α β : ℝ) : GatePair :=
  ⟨gateSteps k (bif sw then β else α) (bif sw then α else β),
    bif sw then 1 else 0, bif sw then 0 else 1, α, β⟩

theorem gateSteps_valid (k a b : ℝ) : (gateSteps k a b).valid := by
  intro y hy
  have h0 : y ≠ 0 := fun h => hy (by simp [gateSteps, h])
  have h1 : y ≠ 1 / 2 := fun h => hy (by simp [gateSteps, h])
  have h2 : y ≠ 1 := fun h => hy (by simp [gateSteps, h])
  have side : ∀ c : ℝ, y ≠ c → ∀ᶠ z in 𝓝 y, (z < c ↔ y < c) := by
    intro c hc
    rcases hc.lt_or_gt with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      exact iff_of_true hz h
    · filter_upwards [Ioi_mem_nhds h] with z hz
      exact iff_of_false (not_lt.2 (le_of_lt hz)) (not_lt.2 h.le)
  filter_upwards [side 0 h0, side (1 / 2) h1, side 1 h2] with z e0 e1 e2
  simp only [gateSteps, e0, e1, e2]

theorem gateSteps_near_zero (k a b u : ℝ) (hu : u ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    (gateSteps k a b).value (0 + u) = (if u < 0 then -lam k else lam k) - a * chi k := by
  have h2 : u < 1 / 2 := by linarith [hu.2]
  simp only [gateSteps, zero_add, h2, if_true]
  split_ifs <;> ring

theorem gateSteps_near_one (k a b u : ℝ) (hu : u ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    (gateSteps k a b).value (1 + u) = (if u < 0 then -lam k else lam k) - b * chi k := by
  have h0 : ¬1 + u < 0 := by linarith [hu.1]
  have h2 : ¬1 + u < 1 / 2 := by linarith [hu.1]
  have h1 : (1 + u < 1) = (u < 0) := propext (by constructor <;> intro h <;> linarith)
  simp only [gateSteps, h0, h2, h1, if_false]
  split_ifs <;> ring

theorem gateOf_valid (k : ℝ) (sw : Bool) (α β : ℝ) : (gateOf k sw α β).valid k := by
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨gateSteps_valid _ _ _, ?_, ?_, ?_⟩
  · cases sw <;> simp [gateOf]
  · refine ⟨1 / 4, h4, fun u hu _ => ?_⟩
    cases sw
    · exact gateSteps_near_zero k α β u hu
    · exact gateSteps_near_one k β α u hu
  · refine ⟨1 / 4, h4, fun u hu _ => ?_⟩
    cases sw
    · exact gateSteps_near_one k α β u hu
    · exact gateSteps_near_zero k β α u hu

end IGBlueprint.Lib.N27_3
