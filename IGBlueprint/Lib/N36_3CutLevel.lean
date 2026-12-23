import IGBlueprint.Lib.N36_3CutMatch
import IGBlueprint.Lib.StrongMarkovPrefix

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

variable (K : ℝ) (z : SeedList)

/-- The first time the gap of probe `0` is `b`. -/
def levelTime (h : HField) (b : ℝ) : ℝ≥0 :=
  sInf {s | gapAt (radialTarget K (cleWord K) (z 0) h) 2 s = b}

/-- An excursion which is late at the level `1/(n+1)` is late at any earlier cut time. -/
theorem late_lateAt {K : ℝ} {z : ℕ → ℂ} (hz : inHalf z) {h : HField}
    (hr : (radialTarget K (cleWord K) (z 0) h).life = ⊤ ∧
      (radialTarget K (cleWord K) (z 0) h).valid)
    {n : ℕ} {c : ℝ≥0} (hc0 : 0 < c) (hcn : c ≤ cutTime K z h n) {a : Excursion}
    (ha : Late K z h n a) : LateAt K z h c a := by
  have hu : z 0 ∈ H := hz.1.1 (mem_range_self _)
  have hF := path_trace hu hr.1 hr.2
  have e (t : ℝ≥0) : pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 t =
      seg (path (z 0) (radialTarget K (cleWord K) (z 0) h)) 0 t := by
    rw [pieceAt_eq K z (cleWord K) h ⟨0, 0, 0⟩ zero_le, NNReal.coe_zero]
  have h1 : (pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 c).Prefix
      (pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 (cutTime K z h n)) := by
    rw [e, e]
    exact seg_prefix hF.cont (NNReal.coe_pos.2 hc0) (NNReal.coe_le_coe.2 hcn)
      (hF.noPause le_rfl)
  exact StrongMarkov.prefix_trans h1 ha

end IGBlueprint.Lib.N36_3
