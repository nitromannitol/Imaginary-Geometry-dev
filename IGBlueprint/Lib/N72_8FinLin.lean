import IGBlueprint.Lib.N72_3FinLapMap
import IGBlueprint.Lib.N15_3Good
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Node 72.8: a bank as a proper line

`Lh (cu x)` is the logarithm of the outward coordinate of `x`, with values in the strip `|im| ≤ π/2`; `dL` is its inverse. A simple curve in the closed half-plane from `pt 0` to
`pole` is in this coordinate a proper line `ln c`. `Ko c` are the points of a curve in the strip; `range_ln`: they are the line.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N72_3Fin.Lap (dn cu dn_cont cu_dn dn_inj dn_cu dn_ne cu_cont cu_pole cl_im)

def Lh (w : ℂ) : ℂ := Complex.log (-Complex.I * w)
def dL (w : ℂ) : Sph := dn (Complex.I * Complex.exp w)

theorem dL_cont : Continuous dL := dn_cont.comp (continuous_const.mul Complex.continuous_exp)

theorem dL_ne0 (w : ℂ) : dL w ≠ pt 0 := dn_ne _

theorem dL_nep (w : ℂ) : dL w ≠ pole := fun h => by
  have h1 := cu_dn (Complex.I * Complex.exp w)
  rw [show dn (Complex.I * Complex.exp w) = pole from h, cu_pole] at h1
  exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero w) h1.symm

theorem Lh_dL {w : ℂ} (h : |w.im| ≤ π / 2) : Lh (cu (dL w)) = w := by
  unfold Lh dL
  rw [cu_dn, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have := abs_le.1 h
  exact Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem dn_zero : dn 0 = pole := N59_2Fin.exchange_zero

theorem cu_ne {x : Sph} (hp : x ≠ pole) (h0 : x ≠ pt 0) : cu x ≠ 0 := fun h => hp (by rw [← dn_cu h0, h, dn_zero])

theorem dL_Lh {x : Sph} (hp : x ≠ pole) (h0 : x ≠ pt 0) : dL (Lh (cu x)) = x := by
  unfold dL Lh
  rw [Complex.exp_log (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (cu_ne hp h0)), ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, dn_cu h0]

theorem cu_pt {z : ℂ} (hz : z ≠ 0) : cu (pt z) = -z⁻¹ := by
  unfold cu; rw [N59_2Fin.exchange_of_ne hz]; rfl

theorem cu_im {x : Sph} (hx : x ∈ closure half) : 0 ≤ (cu x).im := by
  by_cases hp : x = pole
  · rw [hp, cu_pole]; simp
  obtain ⟨z, hz, rfl⟩ := cl_im hx hp
  by_cases h0 : z = 0
  · rw [h0]; unfold cu; rw [N59_2Fin.exchange_zero]; exact le_rfl
  rw [cu_pt h0, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_nonneg hz (Complex.normSq_nonneg z)

theorem re_rot (w : ℂ) : (-Complex.I * w).re = w.im := by simp

theorem Lh_im {x : Sph} (hx : x ∈ closure half) : |(Lh (cu x)).im| ≤ π / 2 := by
  unfold Lh
  rw [Complex.log_im, Complex.abs_arg_le_pi_div_two_iff, re_rot]
  exact cu_im hx

theorem Lh_cont {x : Sph} (hx : x ∈ closure half) (hp : x ≠ pole) (h0 : x ≠ pt 0) : ContinuousAt (fun y => Lh (cu y)) x := by
  have h1 : -Complex.I * cu x ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (cu_ne hp h0)
  have h2 : -Complex.I * cu x ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases (cu_im hx).eq_or_lt with h | h
    · right; intro h3
      exact h1 (Complex.ext (by rw [re_rot, ← h]; rfl) h3)
    · left; rw [re_rot]; exact h
  exact ContinuousAt.comp (f := fun y => -Complex.I * cu y) (g := Complex.log) (continuousAt_clog h2) (continuousAt_const.mul (cu_cont h0))

theorem Lh_inj {x y : Sph} (hx : x ≠ pole) (hx0 : x ≠ pt 0) (hy : y ≠ pole) (hy0 : y ≠ pt 0) (h : Lh (cu x) = Lh (cu y)) : x = y := by
  rw [← dL_Lh hx hx0, h, dL_Lh hy hy0]

/-! ### The line of a curve -/

/-- A simple curve in the closed half-plane from `pt 0` to `pole`. -/
structure Wal (c : Curve) : Prop where
  simple : c.Simple
  zero : c.run 0 = pt 0
  one : c.run 1 = pole
  sub : c.trace ⊆ closure half

/-- The points of a curve in the strip. -/
def Ko (c : Curve) : Set ℂ := {w | |w.im| ≤ π / 2 ∧ dL w ∈ c.trace}

theorem Ko_closed (c : Curve) : IsClosed (Ko c) :=
  (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).inter ((N9_8.isClosed_trace c).preimage dL_cont)

/-- The curve in the strip, run from `pole` to `pt 0`. -/
def ln (c : Curve) (t : ℝ) : ℂ := Lh (cu (c.run (Real.sigmoid (-t))))

theorem sg_mem (t : ℝ) : Real.sigmoid t ∈ Ioo (0:ℝ) 1 := ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩

namespace Wal

variable {c : Curve} (h : Wal c)
include h

theorem ne {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : c.run t ≠ pole ∧ c.run t ≠ pt 0 :=
  ⟨fun e => ht.2.ne (h.simple ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h.one.symm)),
    fun e => ht.1.ne' (h.simple ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h.zero.symm))⟩

theorem mem {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : c.run t ∈ closure half := h.sub ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩

theorem im (t : ℝ) : |(ln c t).im| ≤ π / 2 := Lh_im (h.mem (sg_mem _))

theorem dL_ln (t : ℝ) : dL (ln c t) = c.run (Real.sigmoid (-t)) := dL_Lh (h.ne (sg_mem _)).1 (h.ne (sg_mem _)).2

theorem ln_re (t : ℝ) : (ln c t).re = Real.log ‖cu (c.run (Real.sigmoid (-t)))‖ := by
  unfold ln Lh; rw [Complex.log_re, norm_mul, norm_neg, Complex.norm_I, one_mul]

theorem line : ProperLine (ln c) := by
  have hr := N59_2Fin.continuous_run c
  refine ⟨continuous_iff_continuousAt.2 fun t => ?_, fun s t e => ?_, ?_, ?_⟩
  · have h1 := h.ne (sg_mem (-t))
    exact ContinuousAt.comp (f := fun t => c.run (Real.sigmoid (-t))) (g := fun y => Lh (cu y)) (Lh_cont (h.mem (sg_mem _)) h1.1 h1.2)
      (hr.comp (continuous_sigmoid.comp continuous_neg)).continuousAt
  · have h1 := Lh_inj (h.ne (sg_mem _)).1 (h.ne (sg_mem _)).2 (h.ne (sg_mem _)).1 (h.ne (sg_mem _)).2 e
    exact neg_injective (Real.sigmoid_injective (h.simple (Ioo_subset_Icc_self (sg_mem _)) (Ioo_subset_Icc_self (sg_mem _)) h1))
  · have h1 : Tendsto (fun t : ℝ => c.run (Real.sigmoid (-t))) atBot (𝓝 pole) := by
      rw [← h.one]; exact (hr.tendsto 1).comp (Real.tendsto_sigmoid_atTop.comp tendsto_neg_atBot_atTop)
    have h2 : Tendsto (fun t : ℝ => ‖cu (c.run (Real.sigmoid (-t)))‖) atBot (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => norm_ne_zero_iff.2 (cu_ne (h.ne (sg_mem _)).1 (h.ne (sg_mem _)).2)⟩
      have h3 := ((cu_cont (OnePoint.coe_ne_infty (0:ℂ)).symm).tendsto.comp h1).norm
      rwa [show cu (OnePoint.infty : Sph) = 0 from cu_pole, norm_zero] at h3
    exact (Real.tendsto_log_nhdsNE_zero.comp h2).congr fun t => (h.ln_re t).symm
  · have h1 : Tendsto (fun t : ℝ => c.run (Real.sigmoid (-t))) atTop (𝓝 (pt 0)) := by
      rw [← h.zero]; exact (hr.tendsto 0).comp (Real.tendsto_sigmoid_atBot.comp tendsto_neg_atTop_atBot)
    have hv : ContinuousAt value (pt 0) := OnePoint.continuousAt_coe.2 continuousAt_id
    have h2 : Tendsto (fun t : ℝ => ‖value (c.run (Real.sigmoid (-t)))‖) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => norm_pos_iff.2 fun e => (h.ne (sg_mem (-t))).2 ?_⟩
      · have h3 := (hv.tendsto.comp h1).norm
        rwa [show value (pt 0) = 0 from rfl, norm_zero] at h3
      · rw [← N59_2Fin.pt_value (h.ne (sg_mem (-t))).1, e]
    refine ((Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h2))).congr fun t => ?_
    rw [Function.comp_apply (f := Complex.re), h.ln_re]
    have h4 := (h.ne (sg_mem (-t)))
    have h5 : cu (c.run (Real.sigmoid (-t))) = -(value (c.run (Real.sigmoid (-t))))⁻¹ := by
      conv_lhs => rw [← N59_2Fin.pt_value h4.1]
      exact cu_pt fun e => h4.2 (by rw [← N59_2Fin.pt_value h4.1, e])
    show Real.log (‖_‖⁻¹) = _
    rw [h5, norm_neg, norm_inv]

theorem exists_time {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : ∃ s, Real.sigmoid (-s) = t := by
  rw [← Real.range_sigmoid] at ht
  obtain ⟨s, rfl⟩ := ht
  exact ⟨-s, by rw [neg_neg]⟩

/-- **The points of the curve in the strip are the line.** -/
theorem range_ln : range (ln c) = Ko c := by
  ext w; constructor
  · rintro ⟨t, rfl⟩
    exact ⟨h.im t, by rw [h.dL_ln]; exact ⟨_, Ioo_subset_Icc_self (sg_mem _), rfl⟩⟩
  · rintro ⟨h1, t, ht, e⟩
    have ht' : t ∈ Ioo (0:ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 fun h2 => dL_ne0 w ?_, lt_of_le_of_ne ht.2 fun h2 => dL_nep w ?_⟩
      · rw [← e, ← h2, h.zero]
      · rw [← e, h2, h.one]
    obtain ⟨s, hs⟩ := h.exists_time ht'
    exact ⟨s, by unfold ln; rw [hs, e, Lh_dL h1]⟩

/-- The curve is determined by its points in the strip. -/
theorem ext {c' : Curve} (h' : Wal c') (e : Ko c = Ko c') : c = c' := by
  have key : ∀ {a b : Curve}, Wal a → Wal b → Ko a = Ko b → a.trace ⊆ b.trace := fun {a b} ha hb e => by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, ha.zero, ← hb.zero]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2, ha.one, ← hb.one]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    obtain ⟨n1, n2⟩ := ha.ne ⟨h1, h2⟩
    have h3 : Lh (cu (a.run t)) ∈ Ko a := ⟨Lh_im (ha.mem ⟨h1, h2⟩), by rw [dL_Lh n1 n2]; exact ⟨t, ht, rfl⟩⟩
    rw [e] at h3
    have h4 := h3.2
    rwa [dL_Lh n1 n2] at h4
  exact N9_4Fin.simple_eq h.simple h'.simple ((key h h' e).antisymm (key h' h e.symm)) (h.zero.trans h'.zero.symm) (h.one.trans h'.one.symm)

theorem up_far : {z : ℂ | π / 2 < z.im} ⊆ upSet (ln c) := by
  obtain ⟨o1, o2, d, cv, -, -, ⟨Y, hY⟩, -⟩ := h.line.sides
  have h1 : IsPreconnected {z : ℂ | π / 2 < z.im} := ((convex_Ioi (π / 2)).is_linear_preimage Complex.imLm.isLinear).isPreconnected
  refine h1.subset_left_of_subset_union o1 o2 d (fun z hz => ?_) ⟨((max Y (π / 2 + 1) : ℝ) : ℂ) * Complex.I, ?_, hY _ (le_max_left _ _)⟩
  · rw [cv]; rintro ⟨t, rfl⟩; exact absurd (h.im t) (not_le.2 ((show π / 2 < (ln c t).im from hz).trans_le (le_abs_self _)))
  · show π / 2 < (((max Y (π / 2 + 1) : ℝ) : ℂ) * Complex.I).im
    have := le_max_right Y (π / 2 + 1)
    simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith

theorem down_far : {z : ℂ | z.im < -(π / 2)} ⊆ downSet (ln c) := by
  obtain ⟨o1, o2, d, cv, -, -, -, ⟨Y, hY⟩⟩ := h.line.sides
  have h1 : IsPreconnected {z : ℂ | z.im < -(π / 2)} := ((convex_Iio (-(π / 2))).is_linear_preimage Complex.imLm.isLinear).isPreconnected
  refine h1.subset_right_of_subset_union o1 o2 d (fun z hz => ?_) ⟨((min Y (-(π / 2) - 1) : ℝ) : ℂ) * Complex.I, ?_, hY _ (min_le_left _ _)⟩
  · rw [cv]; rintro ⟨t, rfl⟩
    have := (abs_le.1 (h.im t)).1
    exact absurd this (not_le.2 hz)
  · show (((min Y (-(π / 2) - 1) : ℝ) : ℂ) * Complex.I).im < -(π / 2)
    have := min_le_right Y (-(π / 2) - 1)
    simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith

end Wal

end IGBlueprint.Lib.N72_8Fin
