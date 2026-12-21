import Mathlib.Algebra.BigOperators.Fin
import InteractingSLE.Frozen.Spec.IsIntegratedSLEPath
import InteractingSLE.Spec.ZhanGT4.D9Upper
import QuantumZipper.Proofs.Zipper.TipXE0Hcap
import IGBlueprint.Lib.N6_1Prog

/-!
# Node 8.2, row 10 inputs (b)-(c): far force points stay far, so dropping one costs little energy
(C1 board draft, not compiled)

IG.tex 3285-3300 (FarStage). In the frozen pathwise specification
`InteractingSLE.IsIntegratedSLEPath` a left force point satisfies
`vL i t = xL i + ∫₀ᵗ 2/(vL i - w)` with `vL i ≤ w` before the lifetime, so the integrand is
nonpositive and `vL i t ≤ xL i` (`vL_le_start`); symmetrically `xR i ≤ vR i t` (`start_le_vR`).
With the driver bounded by `M`, the gap to a far left mark is at least `-M - xL i` (`gapL_ge`), and
the Girsanov drift `ρ/(√a (w - v))` that removes that mark is bounded by
`|ρ| / (√a (-M - xL i))` (`abs_driftL_le`). The accumulated energy `N6_1.eAcc` of any drift bounded
by `K` up to time `t` is at most `t K²` (`eAcc_le_of_bound`), so with the 6.1 energy cut
(`N6_1.eCut`) the drift is uncut up to any time `t` with `t K² ≤ e`, and the density of the
removal has second moment at most `exp e` (`N6_1Gir.girsanov_energy`). As `|xL i| → ∞` the bound
`t |ρ|² / (a (-M - xL i)²)` tends to `0` (row 10 (c)).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2FarGap
open InteractingSLE

section Path

variable {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
  {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}

/-- Times of `[0, t]`, read through `toNNReal`, stay before the lifetime. -/
theorem toNNReal_lt {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) {s : ℝ} (hs : s ≤ t) :
    (s.toNNReal : ℝ≥0∞) < ζ :=
  lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs)) ht

/-- **A left force point never moves right of its start.** -/
theorem vL_le_start (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) (i : Fin nL) : vL i t ≤ xL i := by
  obtain ⟨-, -, -, -, -, -, -, hle, -, -, -, -, -, hvL, -⟩ := h
  rw [hvL t ht i]
  have hn : 0 ≤ ∫ s in (0 : ℝ)..t, -(2 / (vL i s.toNNReal - w s.toNNReal)) := by
    refine intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun s hs => ?_
    have h1 := hle s.toNNReal (toNNReal_lt ht hs.2) i
    exact neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))
  rw [intervalIntegral.integral_neg] at hn
  linarith

/-- **A right force point never moves left of its start.** -/
theorem start_le_vR (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) (i : Fin nR) : xR i ≤ vR i t := by
  obtain ⟨-, -, -, -, -, -, -, -, hge, -, -, -, -, -, hvR, -⟩ := h
  rw [hvR t ht i]
  have hn : 0 ≤ ∫ s in (0 : ℝ)..t, 2 / (vR i s.toNNReal - w s.toNNReal) := by
    refine intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun s hs => ?_
    have h1 := hge s.toNNReal (toNNReal_lt ht hs.2) i
    exact div_nonneg (by norm_num) (by linarith)
  linarith

/-- **The gap to a far left mark**, while the driver is bounded by `M`. -/
theorem gapL_ge (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) (i : Fin nL) {M : ℝ} (hM : |w t| ≤ M) :
    -M - xL i ≤ w t - vL i t := by
  have h1 := vL_le_start h ht i
  have h2 := (abs_le.1 hM).1
  linarith

/-- **The gap to a far right mark**, while the driver is bounded by `M`. -/
theorem gapR_ge (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) (i : Fin nR) {M : ℝ} (hM : |w t| ≤ M) :
    xR i - M ≤ vR i t - w t := by
  have h1 := start_le_vR h ht i
  have h2 := (abs_le.1 hM).2
  linarith

/-- **The removal drift of a far left mark is small.** -/
theorem abs_driftL_le (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) (i : Fin nL) {M : ℝ} (hM : |w t| ≤ M) (hfar : M < -xL i)
    (ha : 0 < a) :
    |ρL i / (Real.sqrt a * (w t - vL i t))| ≤ |ρL i| / (Real.sqrt a * (-M - xL i)) := by
  have hg := gapL_ge h ht i hM
  have hpos : 0 < -M - xL i := by linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hden : 0 < Real.sqrt a * (-M - xL i) := mul_pos hsa hpos
  have hle : Real.sqrt a * (-M - xL i) ≤ Real.sqrt a * (w t - vL i t) :=
    mul_le_mul_of_nonneg_left hg hsa.le
  rw [abs_div, abs_of_pos (lt_of_lt_of_le hden hle)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hden hle

/-- **The removal drift of a far right mark is small.** -/
theorem abs_driftR_le (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) (i : Fin nR) {M : ℝ} (hM : |w t| ≤ M) (hfar : M < xR i)
    (ha : 0 < a) :
    |ρR i / (Real.sqrt a * (w t - vR i t))| ≤ |ρR i| / (Real.sqrt a * (xR i - M)) := by
  have hg := gapR_ge h ht i hM
  have hpos : 0 < xR i - M := by linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hden : 0 < Real.sqrt a * (xR i - M) := mul_pos hsa hpos
  have hle : Real.sqrt a * (xR i - M) ≤ Real.sqrt a * (vR i t - w t) :=
    mul_le_mul_of_nonneg_left hg hsa.le
  have he : |Real.sqrt a * (w t - vR i t)| = Real.sqrt a * (vR i t - w t) := by
    rw [abs_mul, abs_of_pos hsa, abs_sub_comm,
      abs_of_pos (show (0 : ℝ) < vR i t - w t by linarith)]
  rw [abs_div, he]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hden hle

end Path

section Energy

variable {Ω : Type*}

/-- **The accumulated energy of a bounded drift.** -/
theorem eAcc_le_of_bound {θ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} {K : ℝ}
    (hK : ∀ u : ℝ≥0, u ≤ t → |θ u ω| ≤ K) :
    N6_1.eAcc θ t ω ≤ ENNReal.ofReal (t * K ^ 2) := by
  unfold N6_1.eAcc
  calc ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (θ u.toNNReal ω ^ 2)
      ≤ ∫⁻ _ in Ioc (0 : ℝ) t, ENNReal.ofReal (K ^ 2) := by
        refine setLIntegral_mono measurable_const fun u hu => ?_
        apply ENNReal.ofReal_le_ofReal
        have h := hK u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
        calc θ u.toNNReal ω ^ 2 = |θ u.toNNReal ω| ^ 2 := (sq_abs _).symm
          _ ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = ENNReal.ofReal (K ^ 2) * volume (Ioc (0 : ℝ) t) := setLIntegral_const _ _
    _ = ENNReal.ofReal (t * K ^ 2) := by
        rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (sq_nonneg K)]
        congr 1
        ring

/-- **The energy cut does not act** while the accumulated energy stays below the cut level. -/
theorem eCut_eq_of_bound {θ : ℝ≥0 → Ω → ℝ} {G : Set Ω} {e : ℝ} {t : ℝ≥0} {ω : Ω} {K : ℝ}
    (hω : ω ∈ G) (hK : ∀ u : ℝ≥0, u ≤ t → |θ u ω| ≤ K) (he : (t : ℝ) * K ^ 2 ≤ e) :
    N6_1.eCut e G θ t ω = θ t ω := by
  unfold N6_1.eCut
  rw [if_pos ⟨hω, (eAcc_le_of_bound hK).trans (ENNReal.ofReal_le_ofReal he)⟩]

end Energy

/-- **Row 10 (a): while the hull stays in `B̄(0, R)`** the elapsed capacity time is at most `R²/2`
(Leo's `TipXE.two_mul_le_sq_of_fwdHull_subset`) and the driver stays in `[-7R, 7R]` (Leo's
`ZhanGT4.abs_driver_sub_le`, centre `0`). -/
theorem driver_time_of_hull {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {τ R : ℝ}
    (hτ : 0 ≤ τ) (hR : 0 < R) (hK : QuantumZipper.fwdHull W τ ⊆ Metric.closedBall 0 R) :
    2 * τ ≤ R ^ 2 ∧ ∀ s ∈ Icc (0 : ℝ) τ, |W s| ≤ 7 * R := by
  refine ⟨QuantumZipper.TipXE.two_mul_le_sq_of_fwdHull_subset hW hW0 hτ hR hK, fun s hs => ?_⟩
  have hK' : QuantumZipper.fwdHull W τ ⊆ Metric.closedBall ((0 : ℝ) : ℂ) R := by
    rw [Complex.ofReal_zero]
    exact hK
  have h := InteractingSLE.ZhanGT4.abs_driver_sub_le hW hτ hR hK'
    (by rw [hW0, sub_zero, abs_zero]; exact hR.le) hs
  rwa [sub_zero] at h

section Combined

variable {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
  {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {Ω : Type*}

/-- **The energy of removing a left mark beyond the driver range** over `[0, t]`: with `|w| ≤ M` on
`[0, t]` and the mark left of `-M`, the removal drift has accumulated energy at most
`t (|ρ| / (√a (-M - xL i)))²`. With `t ≤ δ²/16`, `M = δ` and the marks at a fixed distance this is
`O(δ²)` (row 16, Girsanov drop at cost `O(δ)`). -/
theorem drift_energyL_le (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) (i : Fin nL) {M : ℝ} (hM : ∀ u : ℝ≥0, u ≤ t → |w u| ≤ M)
    (hfar : M < -xL i) (ha : 0 < a) {θ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hθ : ∀ u : ℝ≥0, u ≤ t → θ u ω = ρL i / (Real.sqrt a * (w u - vL i u))) :
    N6_1.eAcc θ t ω ≤ ENNReal.ofReal (t * (|ρL i| / (Real.sqrt a * (-M - xL i))) ^ 2) := by
  refine eAcc_le_of_bound fun u hu => ?_
  have hu' : (u : ℝ≥0∞) < ζ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht
  rw [hθ u hu]
  exact abs_driftL_le h hu' i (hM u hu) hfar ha

/-- **The energy of removing a right mark beyond the driver range** over `[0, t]`. -/
theorem drift_energyR_le (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) (i : Fin nR) {M : ℝ} (hM : ∀ u : ℝ≥0, u ≤ t → |w u| ≤ M)
    (hfar : M < xR i) (ha : 0 < a) {θ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hθ : ∀ u : ℝ≥0, u ≤ t → θ u ω = ρR i / (Real.sqrt a * (w u - vR i u))) :
    N6_1.eAcc θ t ω ≤ ENNReal.ofReal (t * (|ρR i| / (Real.sqrt a * (xR i - M))) ^ 2) := by
  refine eAcc_le_of_bound fun u hu => ?_
  have hu' : (u : ℝ≥0∞) < ζ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht
  rw [hθ u hu]
  exact abs_driftR_le h hu' i (hM u hu) hfar ha

/-- **The energy of removing a far left mark before the hull leaves `B̄(0, R)`** is at most
`(R²/2) (|ρ| / (√a (|x| - 7R)))²`, which tends to `0` as the mark recedes (row 10 (c)). Here `W` is
the real-indexed driver of the hull, agreeing with the path driver `w` on `ℝ≥0`, and `θ` is any
drift equal to the removal drift of the mark up to `τ`. -/
theorem far_drift_energy (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {W : ℝ → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) (hWw : ∀ s : ℝ≥0, W s = w s) {τ : ℝ≥0}
    (hτ : (τ : ℝ≥0∞) < ζ) {R : ℝ} (hR : 0 < R)
    (hK : QuantumZipper.fwdHull W τ ⊆ Metric.closedBall 0 R) (i : Fin nL)
    (hfar : 7 * R < -xL i) (ha : 0 < a) {θ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hθ : ∀ u : ℝ≥0, u ≤ τ → θ u ω = ρL i / (Real.sqrt a * (w u - vL i u))) :
    N6_1.eAcc θ τ ω ≤
      ENNReal.ofReal (R ^ 2 / 2 * (|ρL i| / (Real.sqrt a * (-(7 * R) - xL i))) ^ 2) := by
  obtain ⟨hT, hD⟩ := driver_time_of_hull hW hW0 τ.coe_nonneg hR hK
  have hbound : ∀ u : ℝ≥0, u ≤ τ →
      |θ u ω| ≤ |ρL i| / (Real.sqrt a * (-(7 * R) - xL i)) := by
    intro u hu
    have hu' : (u : ℝ≥0∞) < ζ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) hτ
    have hM : |w u| ≤ 7 * R := by
      rw [← hWw u]
      exact hD u ⟨u.coe_nonneg, NNReal.coe_le_coe.2 hu⟩
    rw [hθ u hu]
    exact abs_driftL_le h hu' i hM hfar ha
  refine (eAcc_le_of_bound hbound).trans (ENNReal.ofReal_le_ofReal ?_)
  have hτR : (τ : ℝ) ≤ R ^ 2 / 2 := by linarith
  exact mul_le_mul_of_nonneg_right hτR (sq_nonneg _)

end Combined

section Threshold

/-- **A non-colliding outermost left force point does not change the threshold condition** (TiltData
sub-item (L1)): the continuation threshold sums the weights of the force points at the driver, so a
last left point away from the driver contributes nothing. -/
theorem thresholdCondition_castSucc_iff {nL nR : ℕ} (ρL : Fin (nL + 1) → ℝ) (ρR : Fin nR → ℝ)
    (w : ℝ) (vL : Fin (nL + 1) → ℝ) (vR : Fin nR → ℝ) (hlast : vL (Fin.last nL) ≠ w) :
    ForceWord.ThresholdCondition ρL ρR w vL vR ↔
      ForceWord.ThresholdCondition (ρL ∘ Fin.castSucc) ρR w (vL ∘ Fin.castSucc) vR := by
  unfold ForceWord.ThresholdCondition
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_castSucc, if_neg hlast, add_zero]
  rfl

end Threshold

end IGBlueprint.Lib.N8_2FarGap
