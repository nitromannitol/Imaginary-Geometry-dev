import IGBlueprint.Lib.N33_1FinIMrk

/-!
# Node 33.1: the radial equation of a force point

`Mark.flow`: in the chordal time. `Mark.angle_eq`, `Mark.gap_int`: in the radial clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open scoped NNReal ENNReal Real Interval

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

variable {W V : ℝ → ℝ} {u : ℂ} {τ : ℝ} {b : Prop}

/-- Half of the angle between the force point and the tip. -/
def hg (W V : ℝ → ℝ) (u : ℂ) (r : ℝ) : ℝ :=
  (fwdMap W r u - ((V r - W r : ℝ) : ℂ)).arg - (fwdMap W r u).arg

/-- The algebra of the speed. -/
theorem speed_alg {z : ℂ} (hz : 0 < z.im) {y : ℝ} (hy : y ≠ 0) :
    2 * ((2 / z - (2 / y : ℝ)) / (z - y)).im + (2 / z ^ 2).im =
      4 * z.im ^ 2 / ‖z‖ ^ 4 * ((z.re ^ 2 + z.im ^ 2 - y * z.re) / (y * z.im)) := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have h1 : z - y ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have e : (2 / z - ((2 / y : ℝ) : ℂ)) / (z - y) = ((-2 / y : ℝ) : ℂ) * z⁻¹ := by
    push_cast; field_simp; ring
  have hn := (im_two_div_sq z hz).1
  rw [e, Complex.im_ofReal_mul, Complex.inv_im, Complex.normSq_apply, (im_two_div_sq z hz).2, norm_four]
  have : z.re * z.re + z.im * z.im ≠ 0 := by rwa [← pow_two, ← pow_two]
  field_simp
  ring

namespace Blow

variable (h : Blow W u τ)
include h

theorem dl_int {t : ℝ} (ht : 0 ≤ t) (htτ : t < τ) :
    dl W u t = dl W u 0 + ∫ r in (0 : ℝ)..t, -(2 / fwdMap W r u ^ 2).im := by
  have hc : ContinuousOn (fun r => -(2 / fwdMap W r u ^ 2).im) (Icc 0 t) :=
    (Complex.continuous_im.comp_continuousOn
      (continuousOn_const.div ((InteractingSLE.Ito.continuousOn_fwdMap_time' h.cont ht (h.live t ht htτ)).pow 2)
        fun v hv => pow_ne_zero _ (InteractingSLE.Ito.fwdMap_ne_zero h.cont ht (h.live t ht htτ) hv))).neg
  rw [InteractingSLE.Ito.integral_eq_sub_of_hasDerivWithinAt_Icc (fun r hr => h.dl_deriv' ht htτ hr) hc ht le_rfl]
  ring

/-- **The equation of a force point in the chordal time.** -/
theorem flow (hm : Mark W V b) {T : ℝ} (hT : 0 ≤ T) (hTτ : T < τ) :
    IntervalIntegrable (fun r => sp W u r * Real.cot (hg W V u r)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, an W V u t = an W V u 0 + ∫ r in (0 : ℝ)..t, sp W u r * Real.cot (hg W V u r) := by
  have hu := h.live T hT hTτ
  have hzc := InteractingSLE.Ito.continuousOn_fwdMap_time' h.cont hT hu
  have hz0 : ∀ r ∈ Icc 0 T, fwdMap W r u ≠ 0 := fun r hr => InteractingSLE.Ito.fwdMap_ne_zero h.cont hT hu hr
  have hzi : ∀ r ∈ Icc 0 T, 0 < (fwdMap W r u).im := fun r hr => InteractingSLE.Ito.im_fwdMap_pos h.cont hT hu hr
  obtain ⟨i1, e1⟩ := arg_flow (p := fun t => fwdMap W t u + W t) (p' := fun t => 2 / fwdMap W t u) (V := V)
    (v := fun r => 2 / (V r - W r)) hT
    (fun t ht => InteractingSLE.Ito.hasDerivWithinAt_fwdMap_add h.cont hT hu ht)
    (continuousOn_const.div hzc hz0) (fun t ht => by simpa using hzi t ht)
    (((hm.int T hT).const_mul 2).congr fun r _ => (div_eq_mul_inv _ _).symm)
    (fun t ht => hm.eq t ht.1)
  have hc : ContinuousOn (fun r => -(2 / fwdMap W r u ^ 2).im) (Icc 0 T) :=
    (Complex.continuous_im.comp_continuousOn
      (continuousOn_const.div (hzc.pow 2) fun v hv => pow_ne_zero _ (hz0 v hv))).neg
  have i2 : IntervalIntegrable (fun r => -(2 / fwdMap W r u ^ 2).im) volume 0 T :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hT])
  have hae : ∀ᵐ r : ℝ, r ∈ Ι (0 : ℝ) T →
      2 * ((2 / fwdMap W r u - ((2 / (V r - W r) : ℝ) : ℂ)) / (fwdMap W r u + W r - V r)).im
        - -(2 / fwdMap W r u ^ 2).im = sp W u r * Real.cot (hg W V u r) := by
    filter_upwards [hm.ne] with r hr hrT
    rw [uIoc_of_le hT] at hrT
    have hrI : r ∈ Icc 0 T := ⟨hrT.1.le, hrT.2⟩
    have hy : V r - W r ≠ 0 := sub_ne_zero.2 (hr hrT.1.le)
    rw [hg, cot_arg_sub (hzi r hrI) hy, sp, ← speed_alg (hzi r hrI) hy,
      show fwdMap W r u + (W r : ℂ) - V r = fwdMap W r u - ((V r - W r : ℝ) : ℂ) by push_cast; ring]
    ring
  have i3 := (i1.const_mul 2).sub i2
  refine ⟨i3.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae), fun t ht => ?_⟩
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have e3 : ∫ r in (0 : ℝ)..t, sp W u r * Real.cot (hg W V u r) = ∫ r in (0 : ℝ)..t,
      (2 * ((2 / fwdMap W r u - ((2 / (V r - W r) : ℝ) : ℂ)) / (fwdMap W r u + W r - V r)).im
        - -(2 / fwdMap W r u ^ 2).im) := by
    refine intervalIntegral.integral_congr_ae (hae.mono fun x hx hxt => (hx ?_).symm)
    rw [uIoc_of_le ht.1] at hxt
    rw [uIoc_of_le hT]
    exact ⟨hxt.1, hxt.2.trans ht.2⟩
  rw [e3, intervalIntegral.integral_sub ((i1.mono_set hsub).const_mul 2) (i2.mono_set hsub),
    intervalIntegral.integral_const_mul]
  have e4 := e1 t ht
  have e5 := h.dl_int ht.1 (ht.2.trans_lt hTτ)
  have e6 : ∀ r, fwdMap W r u + (W r : ℂ) - V r = fwdMap W r u - ((V r - W r : ℝ) : ℂ) := fun r => by push_cast; ring
  simp only [e6] at e4 ⊢
  unfold an
  linarith

/-- **The equation of a force point in the radial clock.** -/
theorem angle_eq (hm : Mark W V b) {S : ℝ} (hS : 0 ≤ S) :
    an W V u (tm W u S) = an W V u 0 + ∫ s in (0 : ℝ)..S, Real.cot (hg W V u (tm W u s)) := by
  obtain ⟨h1, h2⟩ := h.flow hm (h.tm_nonneg hS) (h.tm_lt hS)
  rw [(h.change hS h1).2, h2 _ ⟨h.tm_nonneg hS, le_rfl⟩]

/-- The reciprocal distance of the half gap to the ends of `(0, π)` is integrable in the radial clock. -/
theorem gap_int (hm : Mark W V b) [Decidable b] {S : ℝ} (hS : 0 ≤ S) (hmeas : ContinuousOn V (Icc 0 (tm W u S))) :
    IntervalIntegrable (fun s => (hg W V u (tm W u s) + if b then π else 0)⁻¹) volume 0 S ∧
    IntervalIntegrable (fun s => (π - (hg W V u (tm W u s) + if b then π else 0))⁻¹) volume 0 S := by
  have hT := h.tm_nonneg hS
  have hu := h.alive hS
  set T := tm W u S with hTd
  have hzc := InteractingSLE.Ito.continuousOn_fwdMap_time' h.cont hT hu
  have hz0 : ∀ r ∈ Icc 0 T, fwdMap W r u ≠ 0 := fun r hr => InteractingSLE.Ito.fwdMap_ne_zero h.cont hT hu hr
  have hzi : ∀ r ∈ Icc 0 T, 0 < (fwdMap W r u).im := fun r hr => InteractingSLE.Ito.im_fwdMap_pos h.cont hT hu hr
  have hyc : ContinuousOn (fun r => V r - W r) (Icc 0 T) := hmeas.sub h.cont.continuousOn
  have hdc : ContinuousOn (fun r => fwdMap W r u - ((V r - W r : ℝ) : ℂ)) (Icc 0 T) :=
    hzc.sub (Complex.continuous_ofReal.comp_continuousOn hyc)
  have hgc : ContinuousOn (hg W V u) (Icc 0 T) := by
    refine ContinuousOn.sub (fun r hr => ?_) fun r hr => ?_
    · exact ContinuousAt.comp_continuousWithinAt (f := fun r => fwdMap W r u - ((V r - W r : ℝ) : ℂ))
        (Complex.continuousAt_arg (Or.inr (by simpa using (hzi r hr).ne'))) (hdc r hr)
    · exact ContinuousAt.comp_continuousWithinAt (f := fun r => fwdMap W r u)
        (Complex.continuousAt_arg (Or.inr (hzi r hr).ne')) (hzc r hr)
  have hspc : ContinuousOn (sp W u) (Icc 0 T) :=
    ((continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn hzc).pow 2))).div (hzc.norm.pow 4)
      fun r hr => pow_ne_zero _ (norm_ne_zero_iff.2 (hz0 r hr))
  -- the bound
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun r => sp W u r *
    (‖fwdMap W r u - ((V r - W r : ℝ) : ℂ)‖ * ‖fwdMap W r u‖) / (fwdMap W r u).im)
    ((hspc.mul (hdc.norm.mul hzc.norm)).div (Complex.continuous_im.comp_continuousOn hzc) fun r hr => (hzi r hr).ne')
  have hbd : IntervalIntegrable (fun r => C * |(V r - W r)⁻¹|) volume 0 T := ((hm.int T hT).abs).const_mul C
  have key : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 T) →
      (∀ r ∈ Icc 0 T, V r ≠ W r → |V r - W r| * (fwdMap W r u).im /
        (‖fwdMap W r u - ((V r - W r : ℝ) : ℂ)‖ * ‖fwdMap W r u‖) ≤ f r) →
      IntervalIntegrable (fun s => (f (tm W u s))⁻¹) volume 0 S := fun f hf hle => by
    refine (h.change hS (f := fun r => (f r)⁻¹) ?_).1
    refine hbd.mono_fun' ?_ ?_
    · rw [uIoc_of_le hT]
      have h1 : AEMeasurable f (volume.restrict (Ioc 0 T)) :=
        (hf.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
      have h2 : AEMeasurable (sp W u) (volume.restrict (Ioc 0 T)) :=
        (hspc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
      exact (h2.mul h1.inv).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_uIoc).2 (hm.ne.mono fun r hr hrT => ?_)
      rw [uIoc_of_le hT] at hrT
      have hrI : r ∈ Icc 0 T := ⟨hrT.1.le, hrT.2⟩
      have hy := hr hrT.1.le
      have hy0 : 0 < |V r - W r| := abs_pos.2 (sub_ne_zero.2 hy)
      have n0 := norm_pos_iff.2 (hz0 r hrI)
      have hn1 : 0 < ‖fwdMap W r u - ((V r - W r : ℝ) : ℂ)‖ := norm_pos_iff.2 fun e => by
        have := congrArg Complex.im e; simp at this; linarith [hzi r hrI]
      have hi := hzi r hrI
      have hp := hle r hrI hy
      have hpos : 0 < |V r - W r| * (fwdMap W r u).im /
        (‖fwdMap W r u - ((V r - W r : ℝ) : ℂ)‖ * ‖fwdMap W r u‖) := by positivity
      have hsp := sp_pos h.cont hT hu hrI
      show ‖sp W u r * (f r)⁻¹‖ ≤ C * |(V r - W r)⁻¹|
      rw [norm_mul, Real.norm_of_nonneg hsp.le, norm_inv, Real.norm_of_nonneg (hpos.trans_le hp).le]
      refine (mul_le_mul_of_nonneg_left (inv_anti₀ hpos hp) hsp.le).trans ?_
      have h3 := (le_abs_self _).trans (hC r hrI)
      rw [abs_inv]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 hy0.le))
      field_simp
  have hsides : ∀ r ∈ Icc 0 T, V r ≠ W r → (¬ b → 0 < V r - W r) ∧ (b → V r - W r < 0) := fun r hr hne =>
    ⟨fun hb => sub_pos.2 (lt_of_le_of_ne (hm.right hb r hr.1) hne.symm),
      fun hb => sub_neg.2 (lt_of_le_of_ne (hm.left hb r hr.1) hne)⟩
  refine ⟨key (fun r => hg W V u r + if b then π else 0) (hgc.add continuousOn_const) fun r hr hne => ?_,
    key (fun r => π - (hg W V u r + if b then π else 0)) (continuousOn_const.sub (hgc.add continuousOn_const))
      fun r hr hne => ?_⟩
  · exact (half_gap_mem (hzi r hr) (hsides r hr hne).1 (hsides r hr hne).2).1
  · exact (half_gap_mem (hzi r hr) (hsides r hr hne).1 (hsides r hr hne).2).2.1

end Blow

end IGBlueprint.Lib.N33_1Fin
