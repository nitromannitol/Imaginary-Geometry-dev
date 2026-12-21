import QuantumZipper.Proofs.Zipper.B5LocDet

/-!
# Node 8.2, row 18: the discarded hulls and the inverse displacements are `O(δ)`

IG.tex 3361-3370: "The discarded hulls have diameter `O(δ)` by the driver and height bounds. At
time `s` the inverse hull map moves points by at most the driver oscillation plus `4√s`."

In the downward comparison the driver stays in `[-δ, δ]` and the time is at most `δ²/16`. Then:

* `fwdHull_subset_small`: the hull lies in the closed ball of radius `2δ` (`δ + 3·(δ/4)`), by
  Leo's hull radius bound `CaraR.fwdHull_subset_closedBall` (Lawler, *Conformally Invariant
  Processes in the Plane*, Lemma 4.12);
* `norm_fwdMapInv_sub_small`: the inverse map moves every point of `ℍ` by at most `8δ`
  (`6δ + 6·(δ/4)`), by Leo's `B5.norm_fwdMapInv_sub_le` (same lemma, reverse flow).

The printed constant (oscillation plus `4√s`) differs from Leo's (`6M + 6√t`); only `O(δ)` is used.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace IGBlueprint.Lib.N8_2Hull

/-- Time at most `δ²/16` has square root at most `δ/4`. -/
theorem sqrt_le_quarter {δ t : ℝ} (hδ : 0 ≤ δ) (ht : t ≤ δ ^ 2 / 16) : Real.sqrt t ≤ δ / 4 := by
  have h : δ ^ 2 / 16 = (δ / 4) ^ 2 := by ring
  rw [h] at ht
  calc Real.sqrt t ≤ Real.sqrt ((δ / 4) ^ 2) := Real.sqrt_le_sqrt ht
    _ = δ / 4 := Real.sqrt_sq (by linarith)

/-- **The discarded hull has radius at most `2δ`.** -/
theorem fwdHull_subset_small {W : ℝ → ℝ} (hW : Continuous W) {δ t : ℝ} (hδ : 0 ≤ δ)
    (ht : 0 < t) (ht' : t ≤ δ ^ 2 / 16) (hM : ∀ r ∈ Icc (0 : ℝ) t, |W r| ≤ δ) :
    QuantumZipper.fwdHull W t ⊆ Metric.closedBall 0 (2 * δ) := by
  refine (QuantumZipper.CaraR.fwdHull_subset_closedBall hW ht hM).trans
    (Metric.closedBall_subset_closedBall ?_)
  have := sqrt_le_quarter hδ ht'
  linarith

/-- **The inverse map moves points of `ℍ` by at most `8δ`.** -/
theorem norm_fwdMapInv_sub_small {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {δ t : ℝ}
    (hδ : 0 ≤ δ) (ht : 0 < t) (ht' : t ≤ δ ^ 2 / 16) (hM : ∀ r ∈ Icc (0 : ℝ) t, |W r| ≤ δ)
    {u : ℂ} (hu : u ∈ QuantumZipper.H) :
    ‖QuantumZipper.fwdMapInv W t u - u‖ ≤ 8 * δ := by
  have h1 := QuantumZipper.B5.norm_fwdMapInv_sub_le hW hW0 ht hM hu
  have h2 := sqrt_le_quarter hδ ht'
  linarith

end IGBlueprint.Lib.N8_2Hull
