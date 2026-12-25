import MoT.S04B1M

/-!
# Piece 9b1, words: the two-sided path read from its last visit on

Text: `paper/parts/12-inward.tex`, lines 44 to 52. The first-hit chart is `firstHit v d` of `SrfRad` under `twoSided`; the path
`m + √v B + d x` is `S04L1.lin v d m`; its first hit of `b` is `QuantumZipper.Williams.hitLevel`; the time `sup {t ≥ 0 : X(-t) = m - b}` is
`S04B1.hitT v d (b - m)`.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal

namespace MoT.S09B1

/-- The path `u ↦ b + X(u - D')`, `u ≥ 0`, where `X` is the first-hit chart and `D' = sup {t ≥ 0 : X(-t) = m - b}`: what is seen of `X` from
`-D'` on, with the level `b` added again. Written with truncated subtraction (one of the two terms is always the value at time zero), so that
it is continuous for every sample; `radial_path` says that it is this path. -/
def shifted (v d m b : ℝ) (β : TwoSided) : HalfPath :=
  ⟨fun u => b + (√v * β.1 (u - S04B1.hitT v d (b - m) β) + d * (u - S04B1.hitT v d (b - m) β : ℝ≥0)) -
      condPos v d β.2.1 (S04B1.hitT v d (b - m) β - u), by
    have h1 := continuous_condPos v d β.2.1
    fun_prop⟩

/-- `shifted` is the path `b + X(· - D')`, for the samples which start at zero. -/
theorem shifted_apply_of_zero {v d : ℝ} {β : TwoSided} (h : β.1 0 = 0 ∧ condPos v d β.2.1 0 = 0) (m b : ℝ) (u : ℝ≥0) :
    shifted v d m b β u = b + firstHit v d β ((u : ℝ) - S04B1.hitT v d (b - m) β) := by
  set T := S04B1.hitT v d (b - m) β with hT
  have e : shifted v d m b β u = b + (√v * β.1 (u - T) + d * (u - T : ℝ≥0)) - condPos v d β.2.1 (T - u) := rfl
  rw [e]
  rcases le_total u T with hu | hu
  · have h1 : (u : ℝ) - T ≤ 0 := sub_nonpos.2 (NNReal.coe_le_coe.2 hu)
    rw [S04B1.firstHit_of_nonpos h h1, neg_sub, ← NNReal.sub_def, tsub_eq_zero_of_le hu, h.1]
    simp [sub_eq_add_neg]
  · have h1 : 0 ≤ (u : ℝ) - T := sub_nonneg.2 (NNReal.coe_le_coe.2 hu)
    rw [S04B1.firstHit_of_nonneg β h1, S04B1.driftPath, ← NNReal.sub_def, tsub_eq_zero_of_le hu, h.2]
    ring

end MoT.S09B1
