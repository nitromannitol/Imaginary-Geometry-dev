import IGBlueprint.Lib.N35_3FinRebMob
import IGBlueprint.Lib.N21_1DiskLogFlow

/-!
# Node 35.3: the moving automorphism seen from a second target

`W` is the driver of the branch to the first target and `a` the second target in its disk. At time `u` the second
target is at `pos W a u`; `ang W a θ u` is the lifted argument and `clk W a u` the logarithm of the conformal radius
ratio. These functions have explicit derivatives, polynomial in the image factor.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

namespace Reb

/-- The second target in the chart of the first branch. -/
def pos (W : Angle) (a : ℂ) (u : ℝ) : ℂ := radialMap W u.toNNReal a

/-- The logarithm of the derivative of the flow at the second target. -/
def ldr (W : Angle) (a : ℂ) (u : ℝ) : ℂ := ∫ v in (0:ℝ)..u, radialDerivFactor (radialImageFactor W v a)

def ang (W : Angle) (a : ℂ) (θ : ℝ) (u : ℝ) : ℝ := θ + (ldr W a u).im

def cen (W : Angle) (a : ℂ) (θ : ℝ) (u : ℝ) : ℂ := cis (-ang W a θ u) * pos W a u

/-- The time of the branch to the second target. -/
def clk (W : Angle) (a : ℂ) (u : ℝ) : ℝ :=
  (ldr W a u).re + Real.log (1 - ‖a‖^2) - Real.log (1 - ‖pos W a u‖^2)

variable {W : Angle} {a : ℂ} {T : ℝ≥0}

theorem wc (hW : Continuous W) (T : ℝ≥0) : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ)) :=
  (hW.comp continuous_real_toNNReal).continuousOn

theorem dom_le {t : ℝ≥0} (ha : a ∈ radialDomain W T) (ht : t ≤ T) : a ∈ radialDomain W t := by
  obtain ⟨y, hy⟩ := ha
  exact ⟨y, N21_3.diskSol_restrict hy ht⟩

theorem dom_D {z : ℂ} (hz : z ∈ radialDomain W T) : z ∈ D := by
  obtain ⟨y, hy⟩ := hz
  have h := hy.2.1 (left_mem_Icc.2 T.2)
  rwa [hy.1] at h

theorem pos_mem (ha : a ∈ radialDomain W T) {u : ℝ} (hu : u ≤ T) : pos W a u ∈ D :=
  radialMap_mem (dom_le ha (Real.toNNReal_le_iff_le_coe.2 hu))

theorem pos_zero (ha : a ∈ radialDomain W T) : pos W a 0 = a := by
  obtain ⟨y, hy⟩ := ha
  have h := N21_3.radialMap_toNNReal hy (left_mem_Icc.2 T.2)
  exact h.trans hy.1

theorem ldr_zero : ldr W a 0 = 0 := intervalIntegral.integral_same

theorem ang_zero (θ : ℝ) : ang W a θ 0 = θ := by rw [ang, ldr_zero, Complex.zero_im, add_zero]

theorem clk_zero (ha : a ∈ radialDomain W T) : clk W a 0 = 0 := by
  rw [clk, ldr_zero, pos_zero ha, Complex.zero_re]
  ring

theorem img_eq (u : ℝ) : radialImageFactor W u a = pos W a u * cis (-W u.toNNReal) := rfl

theorem contOn_pos (ha : a ∈ radialDomain W T) : ContinuousOn (pos W a) (Icc 0 (T:ℝ)) := by
  obtain ⟨y, hy⟩ := ha
  exact (diskSol_continuousOn hy).congr fun u hu => N21_3.radialMap_toNNReal hy hu

theorem contOn_img (hW : Continuous W) (ha : a ∈ radialDomain W T) :
    ContinuousOn (fun u => radialImageFactor W u a) (Icc 0 (T:ℝ)) :=
  (contOn_pos ha).mul (ccont.comp (hW.comp continuous_real_toNNReal).neg).continuousOn

theorem img_mem (ha : a ∈ radialDomain W T) {u : ℝ} (hu : u ∈ Icc 0 (T:ℝ)) :
    radialImageFactor W u a ∈ D := radialImageFactor_mem hu ha

theorem contOn_dfac (hW : Continuous W) (ha : a ∈ radialDomain W T) :
    ContinuousOn (fun u => radialDerivFactor (radialImageFactor W u a)) (Icc 0 (T:ℝ)) :=
  continuousOn_radialDerivFactor.comp (contOn_img hW ha) fun _ hu => img_mem ha hu

theorem int_dfac (hW : Continuous W) (ha : a ∈ radialDomain W T) :
    IntervalIntegrable (fun u => radialDerivFactor (radialImageFactor W u a)) volume 0 T :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (show (0:ℝ) ≤ T from T.2)]; exact contOn_dfac hW ha)

theorem contOn_ldr (hW : Continuous W) (ha : a ∈ radialDomain W T) :
    ContinuousOn (ldr W a) (Icc 0 (T:ℝ)) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (int_dfac hW ha) left_mem_uIcc
  rwa [uIcc_of_le (show (0:ℝ) ≤ T from T.2)] at h

theorem hasDerivAt_ldr (hW : Continuous W) (ha : a ∈ radialDomain W T) {u : ℝ} (hu : u ∈ Ioo 0 (T:ℝ)) :
    HasDerivAt (ldr W a) (radialDerivFactor (radialImageFactor W u a)) u := by
  have hc := contOn_dfac hW ha
  refine intervalIntegral.integral_hasDerivAt_right
    ((int_dfac hW ha).mono_set ?_) ⟨Icc 0 (T:ℝ), Icc_mem_nhds hu.1 hu.2,
      hc.aestronglyMeasurable measurableSet_Icc⟩ (hc.continuousAt (Icc_mem_nhds hu.1 hu.2))
  rw [uIcc_of_le hu.1.le, uIcc_of_le (show (0:ℝ) ≤ T from T.2)]
  exact Icc_subset_Icc le_rfl hu.2.le

theorem hasDerivAt_pos (ha : a ∈ radialDomain W T) {u : ℝ} (hu : u ∈ Ioo 0 (T:ℝ)) :
    HasDerivAt (pos W a) (pos W a u * radQ (radialImageFactor W u a)) u := by
  obtain ⟨y, hy⟩ := ha
  have hn := Icc_mem_nhds hu.1 hu.2
  have h := (hy.2.2 u (Ioo_subset_Icc_self hu)).hasDerivAt hn
  have e : pos W a u = y u := N21_3.radialMap_toNNReal hy (Ioo_subset_Icc_self hu)
  rw [img_eq, e]
  exact h.congr_of_eventuallyEq
    (Filter.eventually_of_mem hn fun v hv => N21_3.radialMap_toNNReal hy hv)

theorem one_sub_sq_pos (ha : a ∈ radialDomain W T) {u : ℝ} (hu : u ≤ T) : 0 < 1 - ‖pos W a u‖^2 := by
  have h := mem_D.1 (pos_mem ha hu)
  nlinarith [norm_nonneg (pos W a u)]

theorem contOn_ang (hW : Continuous W) (ha : a ∈ radialDomain W T) (θ : ℝ) :
    ContinuousOn (ang W a θ) (Icc 0 (T:ℝ)) :=
  continuousOn_const.add (Complex.continuous_im.comp_continuousOn (contOn_ldr hW ha))

theorem contOn_cen (hW : Continuous W) (ha : a ∈ radialDomain W T) (θ : ℝ) :
    ContinuousOn (cen W a θ) (Icc 0 (T:ℝ)) :=
  (ccont.comp_continuousOn (contOn_ang hW ha θ).neg).mul (contOn_pos ha)

theorem contOn_clk (hW : Continuous W) (ha : a ∈ radialDomain W T) :
    ContinuousOn (clk W a) (Icc 0 (T:ℝ)) := by
  refine ((Complex.continuous_re.comp_continuousOn (contOn_ldr hW ha)).add continuousOn_const).sub ?_
  exact ContinuousOn.log (continuousOn_const.sub ((contOn_pos ha).norm.pow 2))
    fun u hu => (one_sub_sq_pos ha hu.2).ne'

theorem cen_mem (ha : a ∈ radialDomain W T) (θ : ℝ) {u : ℝ} (hu : u ≤ T) : cen W a θ u ∈ D := by
  rw [mem_D, cen, ncis]
  exact mem_D.1 (pos_mem ha hu)

/-- The automorphism at time `u` sends the centre to the second target. -/
theorem mob_cen (θ u : ℝ) : cis (ang W a θ u) * cen W a θ u = pos W a u := by
  rw [cen, cneg, mul_inv_cancel_left₀ (cne _)]

theorem hasDerivAt_ang (hW : Continuous W) (ha : a ∈ radialDomain W T) (θ : ℝ) {u : ℝ}
    (hu : u ∈ Ioo 0 (T:ℝ)) :
    HasDerivAt (ang W a θ) (radialDerivFactor (radialImageFactor W u a)).im u :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_ldr hW ha hu)).const_add θ

theorem hasDerivAt_cen (hW : Continuous W) (ha : a ∈ radialDomain W T) (θ : ℝ) {u : ℝ}
    (hu : u ∈ Ioo 0 (T:ℝ)) :
    HasDerivAt (cen W a θ) (cen W a θ u * (radQ (radialImageFactor W u a) -
      Complex.I * (radialDerivFactor (radialImageFactor W u a)).im)) u := by
  refine ((hasDerivAt_cis (hasDerivAt_ang hW ha θ hu).neg).mul (hasDerivAt_pos ha hu)).congr_deriv ?_
  rw [cen, Pi.neg_apply]
  push_cast
  ring

/-- The rate of the clock: the square of the boundary derivative at the tip. -/
def rate (q : ℂ) : ℝ := (1 - ‖q‖^2)/Complex.normSq (1 - q)

theorem rate_pos {q : ℂ} (hq : q ∈ D) : 0 < rate q := by
  have h := mem_D.1 hq
  refine div_pos (by nlinarith [norm_nonneg q]) (Complex.normSq_pos.2 fun h0 => ?_)
  rw [← sub_eq_zero.1 h0, norm_one] at h
  exact lt_irrefl _ h

theorem re_rate {q : ℂ} (hq : 1 - q ≠ 0) (hn : 1 - ‖q‖^2 ≠ 0) :
    (radialDerivFactor q).re + 2*‖q‖^2/(1 - ‖q‖^2)*(radQ q).re = rate q ^ 2 := by
  have h0 : Complex.normSq (1-q) ≠ 0 := fun h => hq (Complex.normSq_eq_zero.1 h)
  have h1 : (radQ q).re = (1 - ‖q‖^2)/Complex.normSq (1-q) := by
    unfold radQ
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply q]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have h2 : (radialDerivFactor q).re = 2*((1-q.re)^2 - q.im^2)/Complex.normSq (1-q)^2 - 1 := by
    unfold radialDerivFactor
    rw [Complex.sub_re, Complex.div_re, map_pow]
    simp only [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [h1, h2, rate, mul_div_assoc', div_mul_cancel₀ _ hn, div_pow]
  have h3 : Complex.normSq (1-q) = (1-q.re)^2 + q.im^2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have h4 : ‖q‖^2 = q.re^2 + q.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h3] at h0 ⊢
  rw [h4]
  field_simp
  ring

theorem norm_img (u : ℝ) : ‖radialImageFactor W u a‖ = ‖pos W a u‖ := by
  rw [img_eq, norm_mul, IGBlueprint.Lib.norm_cis, mul_one]

theorem hasDerivAt_clk (hW : Continuous W) (ha : a ∈ radialDomain W T) {u : ℝ} (hu : u ∈ Ioo 0 (T:ℝ)) :
    HasDerivAt (clk W a) (rate (radialImageFactor W u a) ^ 2) u := by
  have hq := img_mem ha (Ioo_subset_Icc_self hu)
  have hp := one_sub_sq_pos ha hu.2.le
  have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_ldr hW ha hu)
  have h2 := (hasDerivAt_pos ha hu).norm_sq
  have h3 := (h2.const_sub 1).log hp.ne'
  refine ((h1.add_const (Real.log (1 - ‖a‖^2))).sub h3).congr_deriv ?_
  have h4 : (1:ℂ) - radialImageFactor W u a ≠ 0 := by
    have := sub_pos hq (d := 1) norm_one.le
    intro h0
    rw [mem_D, ← sub_eq_zero.1 h0, norm_one] at hq
    exact lt_irrefl _ hq
  rw [← re_rate h4 (by rw [norm_img]; exact hp.ne'), norm_img]
  have h5 : inner ℝ (pos W a u) (pos W a u * radQ (radialImageFactor W u a)) =
      ‖pos W a u‖^2 * (radQ (radialImageFactor W u a)).re := by
    rw [Complex.inner, mul_comm (pos W a u), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.re_mul_ofReal, mul_comm]
  rw [h5]
  change (radialDerivFactor (radialImageFactor W u a)).re - _ = _
  ring

end Reb

end IGBlueprint.Lib.N35_3
