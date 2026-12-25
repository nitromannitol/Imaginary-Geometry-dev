import IGBlueprint.Lib.P17ManyTerm
import IGBlueprint.Lib.P17ManyEstimateStmt

/-!
# One path: the value of the martingale when `y` is near

At a time at which all force points below `y` have met the driver and the distance of `y` is at most
`(y - x) exp (- ∫ 2 / Z²)`, the martingale of the estimate is at least `(y - x) ^ (- a)` times a constant which does not
depend on `x`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

variable {nL nR : ℕ}

/-- The power of the distance of `y`; `r` is the sum of the weights at the points in `[0, y]`. -/
noncomputable def powerY (κ r : ℝ) : ℝ := (κ - 8 - 2 * r) / κ

/-- The drift of the distance of `y` which comes from the force points different from `y`. -/
noncomputable def further (xR : Fin nR → ℝ) (y : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (w : ℝ) (vL : Fin nL → ℝ)
    (vR : Fin nR → ℝ) : ℝ :=
  (∑ i, ρL i * (vL i - w)⁻¹) + ∑ i with xR i ≠ y, ρR i * (vR i - w)⁻¹

theorem exists_lower {κ y : ℝ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (hκ : 0 < κ) (hy : 0 < y) (h1 : -2 < ∑ i with xR i < y, ρR i) (h2 : κ / 2 - 4 < ∑ i with xR i ≤ y, ρR i)
    (hord : IsOrderedForceWord xL xR) (N : ℕ) (hN : 1 ≤ N) :
    ∃ K : ℝ, ∀ x ∈ Ioo (0 : ℝ) y, ∀ {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞},
      IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ζ → ∀ T : ℝ≥0, (T : ℝ≥0∞) < ζ → ∀ Z : ℝ → ℝ,
      IsPosSol (fun u : ℝ => w u.toNNReal) y T Z → (T : ℝ) ≤ N → (∀ r ≤ T, |w r| ≤ N) →
      (∀ i, y < xR i → (N : ℝ)⁻¹ ≤ vR i T - w T - Z T) → (∀ i, xR i < y → vR i T = w T) →
      Z T ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..T, 2 / Z s ^ 2) →
      (y - x) ^ (-exponent κ (∑ i with xR i < y, ρR i) ((∑ i with xR i ≤ y, ρR i) - ∑ i with xR i < y, ρR i)) * Real.exp (-K) ≤
        Real.exp (∫ s in (0 : ℝ)..T,
          (-2 * exponent κ (∑ i with xR i < y, ρR i) ((∑ i with xR i ≤ y, ρR i) - ∑ i with xR i < y, ρR i) * (Z s)⁻¹ ^ 2 -
            powerY κ (∑ i with xR i ≤ y, ρR i) * ((Z s)⁻¹ *
              further xR y ρL ρR (w s.toNNReal) (fun i => vL i s.toNNReal) (fun i => vR i s.toNNReal)))) *
        Z T ^ powerY κ (∑ i with xR i ≤ y, ρR i) := by
  obtain ⟨-, hL0, -, hR0⟩ := hord
  set r1 : ℝ := ∑ i with xR i < y, ρR i with hr1
  set r2 : ℝ := ∑ i with xR i ≤ y, ρR i with hr2
  set α : ℝ := exponent κ r1 (r2 - r1) with hα
  set p : ℝ := powerY κ r2 with hp
  have hα0 : 0 < α := exponent_pos hκ h1 (by linarith)
  have hpα : p + p * r1 / 2 = -α := by
    rw [hp, hα, powerY, exponent]
    field_simp
    ring
  set KL : Fin nL → ℝ := fun i => |Real.log (y - xL i)| + (|Real.log (y - xL i)| +
    |Real.log (max 1 y + max 1 (-xL i) + 4 * N + 4 * N)|) with hKL
  set KR : Fin nR → ℝ := fun i => |(Real.log |y - xR i|)| + (|Real.log (N : ℝ)⁻¹| + |(Real.log |y - xR i|)|) with hKR
  refine ⟨(∑ i, |p| * (|ρL i| * KL i)) + ∑ i, |p| * (|ρR i| * KR i), ?_⟩
  intro x hx w vL vR b ζ hpath T hTζ Z hZ hTN hwN hfar hnear hZT
  obtain ⟨hw0, -, -, hwc, hvLc, hvRc, -, hLw, hwR, -, hiL, hiR, -, hvLeq, hvReq, hzL, hzR, -⟩ := hpath
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hm : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hto : ∀ {r : ℝ}, r ≤ T → r.toNNReal ≤ T := fun hr => Real.toNNReal_le_iff_le_coe.2 hr
  have hlt : ∀ {r : ℝ}, r ≤ T → ((r.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ := fun hr =>
    (ENNReal.coe_le_coe.2 (hto hr)).trans_lt hTζ
  have hN0 : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hN)
  have hyx : 0 < y - x := sub_pos.2 hx.2
  have hZ0 : ∀ r ∈ Icc (0 : ℝ) T, 0 < Z r := fun r hr => (hZ.2 r hr).1
  have hZi : ContinuousOn (fun s => (Z s)⁻¹) (Icc (0 : ℝ) T) := hZ.1.inv₀ fun r hr => (hZ0 r hr).ne'
  have hZi' : ContinuousOn (fun s => (Z s)⁻¹) (uIcc (0 : ℝ) T) := by rwa [uIcc_of_le hT]
  have rowZ : ManyRow (fun u : ℝ => w u.toNNReal) Z y T := by
    refine ⟨hZ.1, hZi'.intervalIntegrable, fun r hr => ?_, ae_of_all _ fun s hs => (hZ0 s (Ioc_subset_Icc_self hs)).ne'⟩
    have h3 := (hZ.2 r hr).2
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at h3
    exact h3
  have rowL : ∀ i, ManyRow (fun u : ℝ => w u.toNNReal) (fun u : ℝ => vL i u.toNNReal - w u.toNNReal) (xL i) T := fun i =>
    manyRow_of hTζ hwc (hvLc i) (hiL T hTζ i) (fun r hr => hvLeq r hr i) (hzL i)
  have rowR : ∀ i, ManyRow (fun u : ℝ => w u.toNNReal) (fun u : ℝ => vR i u.toNNReal - w u.toNNReal) (xR i) T := fun i =>
    manyRow_of hTζ hwc (hvRc i) (hiR T hTζ i) (fun r hr => hvReq r hr i) (hzR i)
  set fL : Fin nL → ℝ → ℝ := fun i s => (Z s)⁻¹ * (vL i s.toNNReal - w s.toNNReal)⁻¹ with hfL
  set fR : Fin nR → ℝ → ℝ := fun i s => (Z s)⁻¹ * (vR i s.toNNReal - w s.toNNReal)⁻¹ with hfR
  have iL : ∀ i, IntervalIntegrable (fL i) volume 0 T := fun i => (rowL i).int.continuousOn_mul hZi'
  have iR : ∀ i, IntervalIntegrable (fR i) volume 0 T := fun i => (rowR i).int.continuousOn_mul hZi'
  have hV0 : (fun u : ℝ => w u.toNNReal) 0 = 0 := by simp [hw0]
  have hVN : ∀ r ∈ Icc (0 : ℝ) T, |(fun u : ℝ => w u.toNNReal) r| ≤ N := fun r hr => hwN _ (hto hr.2)
  -- the terms on the left
  have bL : ∀ i, p * (ρL i * ∫ s in (0 : ℝ)..T, fL i s) ≤ |p| * (|ρL i| * KL i) := fun i =>
    manyTerm_bound (manyRow_left hT (rowL i) rowZ hV0 hVN (hL0 i) hy
      (fun r hr => sub_nonpos.2 (hLw _ (hlt hr.2) i)) hZ0 (by linarith))
  -- the terms on the right
  have bR : ∀ i, xR i ≠ y → p * (ρR i * ∫ s in (0 : ℝ)..T, fR i s) ≤
      |p| * (|ρR i| * KR i) - if xR i < y then p / 2 * Real.log (Z T) * ρR i else 0 := by
    intro i hi
    rcases lt_or_gt_of_ne hi with h | h
    · have h3 := manyRow_near hT (rowR i) rowZ h hZ0 (by simp [hnear i h])
      have h4 : |2 * (Real.log (y - xR i) / 2)| ≤ KR i := by
        have e : 2 * (Real.log (y - xR i) / 2) = Real.log |y - xR i| := by rw [Real.log_abs]; ring
        rw [e]
        exact le_add_of_nonneg_right (by positivity)
      have h5 := manyTerm_bound (p := p) (r := ρR i) h4
      have h6 : ∫ s in (0 : ℝ)..T, fR i s = Real.log (y - xR i) / 2 - Real.log (Z T) / 2 := by
        have h7 : 2 * ∫ s in (0 : ℝ)..T, fR i s = Real.log (y - xR i) - Real.log (Z T) := h3
        linarith
      rw [if_pos h, h6]
      have e : p * (ρR i * (Real.log (y - xR i) / 2 - Real.log (Z T) / 2)) =
          p * (ρR i * (Real.log (y - xR i) / 2)) - p / 2 * Real.log (Z T) * ρR i := by ring
      rw [e]
      linarith
    · rw [if_neg (not_lt.2 h.le), sub_zero]
      refine manyTerm_bound ?_
      have h3 := manyRow_far hT (rowR i) rowZ h (fun r hr => sub_nonneg.2 (hwR _ (hlt hr.2) i)) hZ0 hN0
        (by simpa using hfar i h)
      have e : |y - xR i| = xR i - y := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)]
      simp only [hKR, e]
      exact h3
  have sL : p * ∑ i, ρL i * ∫ s in (0 : ℝ)..T, fL i s ≤ ∑ i, |p| * (|ρL i| * KL i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => bL i
  have sR : p * ∑ i with xR i ≠ y, ρR i * ∫ s in (0 : ℝ)..T, fR i s ≤
      (∑ i, |p| * (|ρR i| * KR i)) - p / 2 * Real.log (Z T) * r1 := by
    have e1 : ∑ i with xR i ≠ y, (if xR i < y then p / 2 * Real.log (Z T) * ρR i else 0) =
        p / 2 * Real.log (Z T) * r1 := by
      rw [hr1, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : xR i < y
      · simp [h, h.ne]
      · simp [h]
    have e2 : ∑ i with xR i ≠ y, |p| * (|ρR i| * KR i) ≤ ∑ i, |p| * (|ρR i| * KR i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => by
        simp only [hKR]
        positivity
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => bR i (Finset.mem_filter.1 hi).2).trans ?_
    rw [Finset.sum_sub_distrib, e1]
    linarith
  -- the exponent as a sum
  have iZ : IntervalIntegrable (fun s => (Z s)⁻¹ ^ 2) volume 0 T := (hZi'.pow 2).intervalIntegrable
  obtain ⟨jL, eL⟩ := manyTerm_sum Finset.univ ρL fL iL
  obtain ⟨jR, eR⟩ := manyTerm_sum (Finset.univ.filter fun i => xR i ≠ y) ρR fR iR
  have hE : (∫ s in (0 : ℝ)..T, (-2 * α * (Z s)⁻¹ ^ 2 - p * ((Z s)⁻¹ *
        further xR y ρL ρR (w s.toNNReal) (fun i => vL i s.toNNReal) (fun i => vR i s.toNNReal)))) =
      -2 * α * (∫ s in (0 : ℝ)..T, (Z s)⁻¹ ^ 2) - p * ((∑ i, ρL i * ∫ s in (0 : ℝ)..T, fL i s) +
        ∑ i with xR i ≠ y, ρR i * ∫ s in (0 : ℝ)..T, fR i s) := by
    rw [← eL, ← eR, ← intervalIntegral.integral_add jL jR, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (iZ.const_mul _) ((jL.add jR).const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have e1 : (Z s)⁻¹ * ∑ i, ρL i * (vL i s.toNNReal - w s.toNNReal)⁻¹ = ∑ i, ρL i * fL i s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [hfL]; ring
    have e2 : (Z s)⁻¹ * ∑ i with xR i ≠ y, ρR i * (vR i s.toNNReal - w s.toNNReal)⁻¹ =
        ∑ i with xR i ≠ y, ρR i * fR i s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [hfR]; ring
    simp only [further, mul_add, ← e1, ← e2]
  have hA : ∫ s in (0 : ℝ)..T, 2 / Z s ^ 2 = 2 * ∫ s in (0 : ℝ)..T, (Z s)⁻¹ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by simp only [div_eq_mul_inv, inv_pow]
  have hlog : Real.log (Z T) ≤ Real.log (y - x) - 2 * ∫ s in (0 : ℝ)..T, (Z s)⁻¹ ^ 2 := by
    have h3 := Real.log_le_log (hZ0 T hm) hZT
    rw [Real.log_mul hyx.ne' (Real.exp_pos _).ne', Real.log_exp, hA] at h3
    linarith
  have h7 := mul_le_mul_of_nonneg_left hlog hα0.le
  have h8 : p * Real.log (Z T) + p / 2 * Real.log (Z T) * r1 = -α * Real.log (Z T) := by
    rw [← hpα]
    ring
  rw [hE, Real.rpow_def_of_pos hyx, Real.rpow_def_of_pos (hZ0 T hm), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  rw [mul_add p]
  linarith

end IGBlueprint.Lib.BoundaryPoint.Many
