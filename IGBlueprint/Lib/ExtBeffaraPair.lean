import IGBlueprint.Lib.ExtBeffaraMoment
import QuantumZipper.Proofs.Zipper.PStarAreaCoord
import InteractingSLE.SLE8.SpaceFilling.Moment

/-!
# The deterministic pair bound

If the tips at times `t₁` and `t₁ + s` are at distance at most `K`, the product of the two weights is
at most `K^a` times a product of two weights that live on disjoint time intervals.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtBeffara

open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
  UnzipInvariance

/-- **Koebe separation.** -/
theorem koebe_sep {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hinj : InjOn f {z : ℂ | 0 < z.im}) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : w.im / 2 ≤ dist z w) : w.im * ‖deriv f w‖ ≤ 96 * ‖f z - f w‖ := by
  have hsub : ball w (w.im / 2) ⊆ {z : ℂ | 0 < z.im} := fun u hu => by
    have h1 : |u.im - w.im| ≤ dist u w := by
      rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have h2 := (abs_le.1 h1).1
    have h3 := mem_ball.1 hu
    show 0 < u.im
    linarith
  have hK := CA.Koebe.ball_subset_image_koebe (hd.mono hsub) (hinj.mono hsub)
  by_contra hlt
  push Not at hlt
  have hmem : f z ∈ ball (f w) (CA.Koebe.koebeCovConst * (w.im / 2) * ‖deriv f w‖) := by
    rw [mem_ball, dist_eq_norm, CA.Koebe.koebeCovConst]; linarith
  obtain ⟨u, hu, huz⟩ := hK hmem
  have := hinj (hsub hu) hz huz
  subst this
  exact absurd (mem_ball.1 hu) (not_lt.2 h)

/-- The Koebe estimate in the form used for pairs of times. -/
theorem koebe_pair {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hinj : InjOn f {z : ℂ | 0 < z.im}) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) {K : ℝ}
    (h1 : ‖f z - f w‖ ≤ K) (h2 : z.im * ‖deriv f z‖ ≤ K) :
    w.im * ‖deriv f w‖ ≤ (96 + 2 * koebeStepConst ^ 2) * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans h1
  rcases le_or_gt (w.im / 2) (dist z w) with h | h
  · have := koebe_sep hd hinj hz hw h
    nlinarith [mul_nonneg (sq_nonneg koebeStepConst) hK]
  · have h3 := (deriv_ratio_le_two hd hinj hw h.le (u := z) (by rw [dist_self]; linarith)).2
    have h4 : |z.im - w.im| ≤ dist z w := by
      rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have h5 : w.im ≤ 2 * z.im := by have := (abs_le.1 h4).1; linarith
    calc w.im * ‖deriv f w‖ ≤ (2 * z.im) * (koebeStepConst ^ 2 * ‖deriv f z‖) :=
          mul_le_mul h5 h3 (norm_nonneg _) (by linarith)
      _ = 2 * koebeStepConst ^ 2 * (z.im * ‖deriv f z‖) := by ring
      _ ≤ 2 * koebeStepConst ^ 2 * K := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by nlinarith

/-- The decoupled pair weight. -/
def pairW (Λ δ a : ℝ) (W : ℝ → ℝ) (y t s : ℝ) : ℝ≥0∞ :=
  dens Λ δ a (shiftDrive W t) y s *
    ENNReal.ofReal ((fwdMapInv (shiftDrive W t) s (y * Complex.I)).im ^ (-a)) * dens Λ δ a W y t

theorem shiftDrive_shiftDrive (W : ℝ → ℝ) (s t : ℝ) :
    shiftDrive (shiftDrive W s) t = shiftDrive W (s + t) := by
  funext r; simp [shiftDrive, add_assoc]

/-- The good event restricts to the shifted driver. -/
theorem Good.shift {Λ δ : ℝ} {W : ℝ → ℝ} {y t s : ℝ} (ht : 0 ≤ t) (h : Good Λ δ W y (t + s)) :
    Good Λ δ (shiftDrive W t) y s := by
  intro u hu
  have := h u ⟨hu.1, by linarith [hu.2]⟩
  unfold orb at this ⊢
  rwa [shiftDrive_shiftDrive, ← add_sub_assoc]

/-- The constant of the pair bound. -/
def pairC : ℝ := 96 + 2 * koebeStepConst ^ 2

theorem pairC_pos : 0 < pairC := by unfold pairC; positivity

/-- **Pair bound.** -/
theorem dens_mul_dens_le {Λ δ a : ℝ} (ha : 0 ≤ a) {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {y t s K : ℝ} (hy : 0 < y) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h1 : ‖fwdMapInv W t (y * Complex.I) - fwdMapInv W (t + s) (y * Complex.I)‖ ≤ K)
    (h2 : y * ‖deriv (fwdMapInv W t) (y * Complex.I)‖ ≤ K) :
    dens Λ δ a W y (t + s) * dens Λ δ a W y t ≤
      ENNReal.ofReal ((pairC * K) ^ a) * pairW Λ δ a W y t s := by
  unfold pairW
  rw [← mul_assoc]
  gcongr
  have hK : 0 ≤ K := (norm_nonneg _).trans h1
  by_cases hG : Good Λ δ W y (t + s)
  swap
  · rw [dens, if_neg hG]; exact zero_le
  rw [dens, if_pos hG, dens, if_pos (hG.shift ht), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg pairC_pos.le hK) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hz : (y : ℂ) * Complex.I ∈ H := mulI_mem hy
  have hWs := continuous_shiftDrive hW t
  have hWs0 := shiftDrive_zero W t
  set w := fwdMapInv (shiftDrive W t) s (y * Complex.I) with hw
  have hwH : w ∈ H := fwdMapInv_mem_H hWs hWs0 hs hz
  have hder : deriv (fwdMapInv W (t + s)) (y * Complex.I) =
      deriv (fwdMapInv W t) w * deriv (fwdMapInv (shiftDrive W t) s) (y * Complex.I) := by
    have he : fwdMapInv W (t + s) =ᶠ[𝓝 ((y : ℂ) * Complex.I)]
        fwdMapInv W t ∘ fwdMapInv (shiftDrive W t) s :=
      eventually_of_mem (isOpen_H.mem_nhds hz) fun u hu => fwdMapInv_add_shift hW hW0 ht hs hu
    rw [he.deriv_eq]
    exact deriv_comp _ (differentiableAt_fwdMapInv hW hW0 ht hwH)
      (differentiableAt_fwdMapInv hWs hWs0 hs hz)
  have hkey : w.im * ‖deriv (fwdMapInv W t) w‖ ≤ pairC * K := by
    refine koebe_pair (differentiableOn_fwdMapInv hW hW0 ht) (injOn_fwdMapInv hW hW0 ht)
      (z := y * Complex.I) hz hwH ?_ (by simpa using h2)
    rwa [hw, ← fwdMapInv_add_shift hW hW0 ht hs hz]
  have hw0 : 0 < w.im := hwH
  rw [hder, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  set D := ‖deriv (fwdMapInv (shiftDrive W t) s) (y * Complex.I)‖
  have h3 : ‖deriv (fwdMapInv W t) w‖ ^ a =
      (w.im * ‖deriv (fwdMapInv W t) w‖) ^ a * w.im ^ (-a) := by
    rw [Real.mul_rpow hw0.le (norm_nonneg _), Real.rpow_neg hw0.le]
    have := (Real.rpow_pos_of_pos hw0 a).ne'
    field_simp
  rw [h3]
  have h4 := Real.rpow_le_rpow (by positivity) hkey ha
  have h5 : 0 ≤ w.im ^ (-a) * D ^ a := by positivity
  calc _ = (w.im * ‖deriv (fwdMapInv W t) w‖) ^ a * (w.im ^ (-a) * D ^ a) := by ring
    _ ≤ (pairC * K) ^ a * (w.im ^ (-a) * D ^ a) := mul_le_mul_of_nonneg_right h4 h5
    _ = _ := by ring

/-- On the diagonal the pair weight is the weight times `y^{-a}`. -/
theorem pairW_zero_le {Λ δ a : ℝ} {W : ℝ → ℝ} (hW : Continuous W) {y t : ℝ} (hy : 0 < y) :
    pairW Λ δ a W y t 0 ≤ ENNReal.ofReal (y ^ (-a)) * dens Λ δ a W y t := by
  unfold pairW
  gcongr
  have hWs := continuous_shiftDrive hW t
  have hWs0 := shiftDrive_zero W t
  have hz : (y : ℂ) * Complex.I ∈ H := mulI_mem hy
  have hid : ∀ u ∈ H, fwdMapInv (shiftDrive W t) 0 u = u := fun u hu =>
    E6.fwdMapInv_zero_eq_self hWs hWs0 hu
  have hder : deriv (fwdMapInv (shiftDrive W t) 0) (y * Complex.I) = 1 := by
    have he : fwdMapInv (shiftDrive W t) 0 =ᶠ[𝓝 ((y : ℂ) * Complex.I)] id :=
      eventually_of_mem (isOpen_H.mem_nhds hz) fun u hu => hid u hu
    rw [he.deriv_eq, deriv_id]
  have h1 : dens Λ δ a (shiftDrive W t) y 0 ≤ 1 := by
    unfold dens
    split_ifs
    · rw [hder]; simp
    · exact zero_le_one
  rw [hid _ hz]
  calc _ ≤ 1 * ENNReal.ofReal (((y : ℂ) * Complex.I).im ^ (-a)) := by gcongr
    _ = _ := by simp

/-- The derivative at height `y` is controlled by a vertical increment. -/
theorem im_mul_norm_deriv_le {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {y t : ℝ} (hy : 0 < y)
    (ht : 0 ≤ t) : y * ‖deriv (fwdMapInv W t) (y * Complex.I)‖ ≤
      96 * ‖fwdMapInv W t ((y / 2 : ℝ) * Complex.I) - fwdMapInv W t (y * Complex.I)‖ := by
  have hz : (y : ℂ) * Complex.I ∈ H := mulI_mem hy
  have hz2 : ((y / 2 : ℝ) : ℂ) * Complex.I ∈ H := mulI_mem (by linarith)
  have h := koebe_sep (differentiableOn_fwdMapInv hW hW0 ht) (injOn_fwdMapInv hW hW0 ht) hz2 hz ?_
  · simpa using h
  · rw [dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have : y / 2 - y = -(y / 2) := by ring
    rw [this, abs_neg, abs_of_pos (by linarith)]
    simp

/-- On the good event, positions and derivatives are bounded at macroscopic times. -/
theorem Good.bounds {Λ δ : ℝ} (hΛ : 0 ≤ Λ) (hδ : δ < 1) {W : ℝ → ℝ} (hW : Continuous W)
    (hW0 : W 0 = 0) {y t : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (ht : t ∈ Icc (1 : ℝ) 2)
    (h : Good Λ δ W y t) :
    ‖fwdMapInv W t (y * Complex.I)‖ ≤ Λ * 3 ^ (1 - δ) ∧
      y * ‖deriv (fwdMapInv W t) (y * Complex.I)‖ ≤ 3 := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hz : (y : ℂ) * Complex.I ∈ H := mulI_mem hy
  have hV := SLE8.continuous_revDriver hW t
  have h1 := h t ⟨ht0, le_rfl⟩
  have hi : ((y : ℂ) * Complex.I).im = y := by simp
  rw [orb_eq hW hy ht0] at h1
  have h3 : (revMap (SLE8.revDriver W t) t (y * Complex.I)).im ≤ 3 := by
    refine (SLE8.im_revMap_mem_Icc hV hz ht0).2.trans ?_
    rw [Real.sqrt_le_left (by norm_num), hi]; nlinarith [ht.2]
  have h0 := TwoPoint.im_revMap_pos hV hz ht0
  constructor
  · rw [SLE8.fwdMapInv_eq_revMap_revDriver hW hW0 ht0 hz]
    refine h1.le.trans ?_
    have := Real.rpow_le_rpow h0.le h3 (show 0 ≤ 1 - δ by linarith)
    gcongr
  · rw [SLE8.norm_deriv_fwdMapInv_eq_norm_deriv_revFlow hW hW0 ht0 hz]
    have h4 := SLE8.norm_deriv_revFlow_le hV hz ht0
    rw [hi, le_div_iff₀ hy] at h4
    linarith

end IGBlueprint.Lib.ExtBeffara
