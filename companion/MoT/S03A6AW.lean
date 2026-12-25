import MoT.S03A1AH
import MoT.S03A1BE

/-!
# 3.A6a: two facts on the average `bulkBump`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint
open scoped Real

namespace MoT.S03A6A

open MoT.S03A1B MoT.S03A1A

theorem dns_bulk : Dns bulkBump :=
  ⟨isMoll_bulkBump.smooth.continuous, isMoll_bulkBump.nonneg, isMoll_bulkBump.mass, fun z hz => by
    by_contra h
    exact hz (isMoll_bulkBump.supp z (by linarith [not_le.1 h]))⟩

theorem bulk_near {s : ℝ} {t z : ℂ} (h : bulkBump (Real.exp s • (z - t)) ≠ 0) : ‖z - t‖ ≤ Real.exp (-s) := by
  have h1 : ‖Real.exp s • (z - t)‖ < 1 := by
    by_contra h2
    exact h (isMoll_bulkBump.supp _ (not_lt.1 h2))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le] at h1
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos s)]
  linarith

/-- The radius of the boxes of level `j`, and their indices. -/
def bx (δ : ℝ) (j : ℕ) : ℝ := δ * (1 / 2) ^ j
def ix (j : ℕ) : Finset ℤ := Finset.Icc (-(2 ^ j + 1)) (2 ^ j + 1)

theorem bx_pos {δ : ℝ} (h : 0 < δ) (j : ℕ) : 0 < bx δ j := by unfold bx; positivity

end MoT.S03A6A
