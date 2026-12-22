import InteractingSLE.WangWu.SideValues
import InteractingSLE.Spec.Restart.FCDetAnnounce
import IGBlueprint.Lib.N10_6FinDet

/-!
# Node 10.6, part A: the driving noise read off the driver and the extreme images

On an integrated SLE path with infinite lifetime whose force points lie in `[-b, b]`,
`√κ B_t = W_t + (r/2) P_t - (l/2) Q_t + O(b)`, where `P` and `-Q` are the images of `±b` and
`l`, `r` are the total weights (`noise_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_6Fin

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
  {B : ℝ≥0 → ℝ}

theorem integral_force (w v : ℝ≥0 → ℝ) (ρ : ℝ) (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..t, ρ / (w s.toNNReal - v s.toNNReal) =
      -(ρ / 2) * ∫ s in (0 : ℝ)..t, 2 / (v s.toNNReal - w s.toNNReal) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  show ρ / (w s.toNNReal - v s.toNNReal) = -(ρ / 2) * (2 / (v s.toNNReal - w s.toNNReal))
  rw [← neg_sub (v s.toNNReal) (w s.toNNReal), div_neg]
  ring

theorem right_near (hw : Continuous w) (hp : IsIntegratedSLEPath a xL xR ρL ρR w vL vR B ⊤)
    {b : ℝ} (hR : ∀ i, xR i ≤ b) (i : Fin nR) (t : ℝ≥0) :
    |vR i t - xR i - rightImg (Ito.rpath w) b t| ≤ b := by
  have hrw : Continuous (Ito.rpath w) := hw.comp continuous_real_toNNReal
  have h0 : Ito.rpath w 0 = 0 := by simp [Ito.rpath, hp.1]
  have hx : 0 ≤ xR i := by
    have h1 := hp.2.2.2.2.2.2.2.2.1 0 (by simp) i
    rwa [hp.1, hp.2.2.1] at h1
  have hv := WangWu.vR_eq_rightImg hp hw (t := t) (by simp) i
  have h1 := InteractingSLE.Restart.FCDet.rightImg_sub_anti hrw (hR i) le_rfl t.coe_nonneg
  rw [rightImg_zero hrw h0 hx, rightImg_zero hrw h0 (hx.trans (hR i))] at h1
  have h2 := rightImg_mono_index hrw t.coe_nonneg (hR i)
  rw [hv, abs_le]
  constructor <;> linarith

theorem left_near (hw : Continuous w) (hp : IsIntegratedSLEPath a xL xR ρL ρR w vL vR B ⊤)
    {b : ℝ} (hL : ∀ i, -b ≤ xL i) (i : Fin nL) (t : ℝ≥0) :
    |vL i t - xL i + rightImg (fun s => -Ito.rpath w s) b t| ≤ b := by
  have hrw : Continuous (fun s => -Ito.rpath w s) := (hw.comp continuous_real_toNNReal).neg
  have h0 : (fun s => -Ito.rpath w s) 0 = 0 := by simp [Ito.rpath, hp.1]
  have hx : 0 ≤ -xL i := by
    have h1 := hp.2.2.2.2.2.2.2.1 0 (by simp) i
    rw [hp.1, hp.2.1] at h1
    linarith
  have hv := WangWu.vL_eq_neg_rightImg hp hw (t := t) (by simp) i
  have hL' : -xL i ≤ b := by linarith [hL i]
  have h1 := InteractingSLE.Restart.FCDet.rightImg_sub_anti hrw hL' le_rfl t.coe_nonneg
  rw [rightImg_zero hrw h0 hx, rightImg_zero hrw h0 (hx.trans hL')] at h1
  have h2 := rightImg_mono_index hrw t.coe_nonneg hL'
  rw [hv, abs_le]
  constructor <;> linarith

/-- **The driving noise from the driver and the two extreme images.** -/
theorem noise_eq (hw : Continuous w) (hp : IsIntegratedSLEPath a xL xR ρL ρR w vL vR B ⊤)
    {b : ℝ} (hb : 0 ≤ b) (hL : ∀ i, -b ≤ xL i) (hR : ∀ i, xR i ≤ b) (t : ℝ≥0) :
    |Real.sqrt a * B t - (Ito.rpath w t + (∑ i, ρR i) / 2 * rightImg (Ito.rpath w) b t -
      (∑ i, ρL i) / 2 * rightImg (fun s => -Ito.rpath w s) b t)| ≤
      (∑ i, |ρL i| + ∑ i, |ρR i|) * b := by
  have hWt : Ito.rpath w t = w t := by simp [Ito.rpath]
  have h1 := hp.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by simp)
  have hvL := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by simp)
  have hvR := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by simp)
  have eL : ∀ i, ∫ s in (0 : ℝ)..t, ρL i / (w s.toNNReal - vL i s.toNNReal) =
      -(ρL i / 2) * (vL i t - xL i) := fun i => by
    rw [integral_force, hvL i]; ring
  have eR : ∀ i, ∫ s in (0 : ℝ)..t, ρR i / (w s.toNNReal - vR i s.toNNReal) =
      -(ρR i / 2) * (vR i t - xR i) := fun i => by
    rw [integral_force, hvR i]; ring
  simp_rw [eL, eR] at h1
  set P := rightImg (Ito.rpath w) b t
  set Q := rightImg (fun s => -Ito.rpath w s) b t
  have key : Real.sqrt a * B t - (Ito.rpath w t + (∑ i, ρR i) / 2 * P - (∑ i, ρL i) / 2 * Q) =
      ∑ i, ρL i / 2 * (vL i t - xL i + Q) + ∑ i, ρR i / 2 * (vR i t - xR i - P) := by
    have e1 : ∑ i, ρL i / 2 * (vL i t - xL i + Q) =
        -(∑ i, -(ρL i / 2) * (vL i t - xL i)) + (∑ i, ρL i) / 2 * Q := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, ρR i / 2 * (vR i t - xR i - P) =
        -(∑ i, -(ρR i / 2) * (vR i t - xR i)) - (∑ i, ρR i) / 2 * P := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, hWt]
    linarith
  rw [key, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_div, abs_two]
    have := left_near hw hp hL i t
    nlinarith [abs_nonneg (ρL i), mul_le_mul_of_nonneg_left this (abs_nonneg (ρL i)),
      mul_nonneg (abs_nonneg (ρL i)) hb]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_div, abs_two]
    have := right_near hw hp hR i t
    nlinarith [abs_nonneg (ρR i), mul_le_mul_of_nonneg_left this (abs_nonneg (ρR i)),
      mul_nonneg (abs_nonneg (ρR i)) hb]

end IGBlueprint.Lib.N10_6Fin
