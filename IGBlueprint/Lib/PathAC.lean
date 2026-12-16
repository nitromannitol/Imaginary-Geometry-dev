import IGBlueprint.Lib.MathlibAll

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

/-! # Calculus for integral representations of paths

`IsPrim F f`: `f` is interval integrable on every interval and `F b - F a = ∫_a^b f`.
Closure properties: `add`, `sub`, `const_mul`, `mul` (product rule), `comp` (chain rule for a
`C¹` function on `[m, ∞)` when `F ≥ m`), `abs` (`|F|` with density `sgn(F) f`, where
`sgn(F) = F/|F|`), `stop` (`F (min x c)` with density `cut c f`), `of_hasDerivAt`.
The proofs go through Mathlib's fundamental theorem of calculus for absolutely continuous
functions and the Lebesgue differentiation theorem. -/

namespace IGBlueprint.Lib.PathAC

/-- `F` is a primitive of `f` on every interval. -/
def IsPrim (F f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, IntervalIntegrable f volume a b ∧ F b - F a = ∫ x in a..b, f x

variable {F G f g : ℝ → ℝ}

theorem IsPrim.int (h : IsPrim F f) (a b : ℝ) : IntervalIntegrable f volume a b := (h a b).1

theorem IsPrim.eq (h : IsPrim F f) (a b : ℝ) : F b - F a = ∫ x in a..b, f x := (h a b).2

theorem IsPrim.eq_add (h : IsPrim F f) (a x : ℝ) : F x = F a + ∫ t in a..x, f t := by
  linarith [h.eq a x]

theorem IsPrim.continuous (h : IsPrim F f) : Continuous F := by
  have e : F = fun x => F 0 + ∫ t in (0 : ℝ)..x, f t := funext (h.eq_add 0)
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => h.int a b) 0)

theorem IsPrim.ac (h : IsPrim F f) (a b : ℝ) : AbsolutelyContinuousOnInterval F a b := by
  have h1 := (h.int a b).absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ => F a) a b :=
    (LipschitzWith.const (F a)).lipschitzOnWith.absolutelyContinuousOnInterval
  exact (h0.add h1).congr fun x _ => (h.eq_add a x).symm

theorem IsPrim.ae_hasDerivAt (h : IsPrim F f) : ∀ᵐ x, HasDerivAt F (f x) x := by
  have hn : ∀ n : ℕ, ∀ᵐ x, x ∈ uIcc (-(n : ℝ)) n → ∀ c ∈ uIcc (-(n : ℝ)) n,
      HasDerivAt (fun x => ∫ t in c..x, f t) (f x) x := fun n =>
    (h.int _ _).ae_hasDerivAt_integral
  filter_upwards [ae_all_iff.2 hn] with x hx
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  have hxn : x ∈ uIcc (-(n : ℝ)) n := by
    rw [uIcc_of_le (by linarith [abs_nonneg x])]
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hc : -(n : ℝ) ∈ uIcc (-(n : ℝ)) n := left_mem_uIcc
  have hd := (hx n hxn (-(n : ℝ)) hc).const_add (F (-(n : ℝ)))
  exact hd.congr_of_eventuallyEq (.of_forall fun y => h.eq_add _ y)

/-- **From absolute continuity and an a.e. derivative.** -/
theorem IsPrim.of_ac (hG : ∀ a b, AbsolutelyContinuousOnInterval G a b)
    (hd : ∀ᵐ x, HasDerivAt G (g x) x) (hg : ∀ a b, IntervalIntegrable g volume a b) :
    IsPrim G g := fun a b =>
  ⟨hg a b, by
    rw [← (hG a b).integral_deriv_eq_sub]
    exact intervalIntegral.integral_congr_ae (hd.mono fun x hx _ => hx.deriv)⟩

theorem IsPrim.of_hasDerivAt (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) :
    IsPrim F f := fun a b =>
  ⟨hf.intervalIntegrable a b, (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hF x) (hf.intervalIntegrable a b)).symm⟩

theorem IsPrim.const (c : ℝ) : IsPrim (fun _ => c) (fun _ => 0) :=
  IsPrim.of_hasDerivAt (fun _ => hasDerivAt_const _ _) continuous_const

theorem IsPrim.add (hF : IsPrim F f) (hG : IsPrim G g) :
    IsPrim (fun x => F x + G x) (fun x => f x + g x) := fun a b =>
  ⟨(hF.int a b).add (hG.int a b), by
    rw [intervalIntegral.integral_add (hF.int a b) (hG.int a b), ← hF.eq, ← hG.eq]; ring⟩

theorem IsPrim.sub (hF : IsPrim F f) (hG : IsPrim G g) :
    IsPrim (fun x => F x - G x) (fun x => f x - g x) := fun a b =>
  ⟨(hF.int a b).sub (hG.int a b), by
    rw [intervalIntegral.integral_sub (hF.int a b) (hG.int a b), ← hF.eq, ← hG.eq]; ring⟩

theorem IsPrim.const_mul (c : ℝ) (hF : IsPrim F f) :
    IsPrim (fun x => c * F x) (fun x => c * f x) := fun a b =>
  ⟨(hF.int a b).const_mul c, by rw [intervalIntegral.integral_const_mul, ← hF.eq]; ring⟩

theorem IsPrim.congr {F' : ℝ → ℝ} {f' : ℝ → ℝ} (hF : IsPrim F f) (e1 : ∀ x, F x = F' x)
    (e2 : ∀ x, f x = f' x) : IsPrim F' f' := by
  have h1 : F = F' := funext e1
  have h2 : f = f' := funext e2
  subst h1; subst h2; exact hF

/-- **Product rule.** -/
theorem IsPrim.mul (hF : IsPrim F f) (hG : IsPrim G g) :
    IsPrim (fun x => F x * G x) (fun x => f x * G x + F x * g x) := by
  refine IsPrim.of_ac (fun a b => ?_) ?_ (fun a b => ?_)
  · exact (hF.ac a b).mul (hG.ac a b)
  · filter_upwards [hF.ae_hasDerivAt, hG.ae_hasDerivAt] with x h1 h2
    exact h1.mul h2
  · exact ((hF.int a b).mul_continuousOn hG.continuous.continuousOn).add
      ((hG.int a b).continuousOn_mul hF.continuous.continuousOn)

/-- **Chain rule** for a function that is `C¹` on `[m, ∞)`. -/
theorem IsPrim.comp {φ φ' : ℝ → ℝ} {m : ℝ} (hφ : ∀ x, m ≤ x → HasDerivAt φ (φ' x) x)
    (hφ' : ContinuousOn φ' (Ici m)) (hF : IsPrim F f) (hFm : ∀ x, m ≤ F x) :
    IsPrim (fun x => φ (F x)) (fun x => φ' (F x) * f x) := by
  have hc := hF.continuous
  refine IsPrim.of_ac (fun a b => ?_) ?_ (fun a b => ?_)
  · obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ uIcc a b, F x ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_uIcc.image hc).bddAbove
      exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
    obtain ⟨C, hC⟩ : ∃ C, ∀ y ∈ Icc m M, ‖φ' y‖ ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := m) (b := M)).exists_bound_of_continuousOn
        (hφ'.mono Icc_subset_Ici_self)
      exact ⟨C, hC⟩
    have hL : LipschitzOnWith (Real.toNNReal C) φ (Icc m M) := by
      refine (convex_Icc m M).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun y hy => (hφ y hy.1).hasDerivWithinAt) (fun y hy => ?_)
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
      exact (hC y hy).trans (le_max_left _ _)
    exact hL.comp_absolutelyContinuousOnInterval (fun x hx => ⟨hFm x, hM x hx⟩) (hF.ac a b)
  · filter_upwards [hF.ae_hasDerivAt] with x hx
    exact (hφ (F x) (hFm x)).comp x hx
  · exact (hF.int a b).continuousOn_mul
      ((hφ'.comp hc.continuousOn (fun x _ => hFm x)).mono (subset_univ _))

/-- **The absolute value.** -/
theorem IsPrim.abs (hF : IsPrim F f) :
    IsPrim (fun x => |F x|) (fun x => F x / |F x| * f x) := by
  have hc := hF.continuous
  have hac : ∀ a b, AbsolutelyContinuousOnInterval (fun x => |F x|) a b := fun a b => by
    have := (lipschitzWith_one_norm (E := ℝ)).comp_absolutelyContinuousOnInterval (hF.ac a b)
    exact this.congr fun x _ => by simp [Function.comp, Real.norm_eq_abs]
  have hdiff : ∀ᵐ x, DifferentiableAt ℝ (fun x => |F x|) x := by
    have hn : ∀ n : ℕ, ∀ᵐ x, x ∈ uIcc (-(n : ℝ)) n → DifferentiableAt ℝ (fun x => |F x|) x :=
      fun n => (hac _ _).ae_differentiableAt
    filter_upwards [ae_all_iff.2 hn] with x hx
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact hx n (by
      rw [uIcc_of_le (by linarith [abs_nonneg x])]
      exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩)
  refine IsPrim.of_ac hac ?_ (fun a b => ?_)
  · filter_upwards [hF.ae_hasDerivAt, hdiff] with x hx hdx
    rcases lt_trichotomy (F x) 0 with hneg | hzero | hpos
    · have hev : (fun y => |F y|) =ᶠ[𝓝 x] fun y => -F y := by
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hneg)] with y hy
        exact abs_of_neg hy
      have e : F x / |F x| * f x = -f x := by
        rw [abs_of_neg hneg, div_neg, div_self hneg.ne, neg_one_mul]
      rw [e]; exact hx.neg.congr_of_eventuallyEq hev
    · have hmin : IsLocalMin (fun y => |F y|) x :=
        .of_forall fun y => by simp only [hzero, abs_zero]; exact abs_nonneg _
      have e : F x / |F x| * f x = 0 := by rw [hzero]; simp
      rw [e, ← hmin.deriv_eq_zero]; exact hdx.hasDerivAt
    · have hev : (fun y => |F y|) =ᶠ[𝓝 x] fun y => F y := by
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
        exact abs_of_pos hy
      have e : F x / |F x| * f x = f x := by rw [abs_of_pos hpos, div_self hpos.ne', one_mul]
      rw [e]; exact hx.congr_of_eventuallyEq hev
  · have hm : Measurable fun x => F x / |F x| :=
      hc.measurable.div hc.measurable.abs
    refine (hF.int a b).norm.mono_fun' ?_ (.of_forall fun x => ?_)
    · exact hm.aestronglyMeasurable.mul (hF.int a b).def'.aestronglyMeasurable
    · show ‖F x / |F x| * f x‖ ≤ ‖f x‖
      rw [norm_mul]
      have : ‖F x / |F x|‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        rcases eq_or_ne (F x) 0 with h0 | h0
        · simp [h0]
        · rw [abs_div, abs_abs, div_self (abs_pos.2 h0).ne']
      exact (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans_eq (one_mul _)

/-- The density cut at `c`. -/
def cutAt (c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := if x < c then f x else 0

theorem intervalIntegrable_cutAt (hf : ∀ a b, IntervalIntegrable f volume a b) (c a b : ℝ) :
    IntervalIntegrable (cutAt c f) volume a b := by
  have hm : Measurable fun x : ℝ => (if x < c then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  refine (hf a b).norm.mono_fun' ?_ (.of_forall fun x => ?_)
  · have := hm.aestronglyMeasurable.mul (hf a b).def'.aestronglyMeasurable
    refine this.congr (.of_forall fun x => ?_)
    simp only [cutAt, Pi.mul_apply]
    split_ifs <;> simp
  · simp only [cutAt]
    split_ifs <;> simp

theorem integral_cutAt (c x : ℝ) :
    ∫ t in c..x, cutAt c f t = ∫ t in c..min x c, f t := by
  rcases le_or_gt c x with hcx | hxc
  · rw [min_eq_right hcx, intervalIntegral.integral_same]
    have : ∫ t in c..x, cutAt c f t = ∫ t in c..x, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hcx] at ht
        exact if_neg (not_lt.2 ht.1)
    rw [this, intervalIntegral.integral_zero]
  · rw [min_eq_left hxc.le]
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := by simp [ae_iff, measure_singleton]
    filter_upwards [h1] with t htc ht
    rw [uIoc_of_ge hxc.le] at ht
    exact if_pos (lt_of_le_of_ne ht.2 htc)

/-- **Stopping.** -/
theorem IsPrim.stop (hF : IsPrim F f) (c : ℝ) :
    IsPrim (fun x => F (min x c)) (cutAt c f) := by
  have hci := intervalIntegrable_cutAt (fun a b => hF.int a b) c
  refine fun a b => ⟨hci a b, ?_⟩
  rw [hF.eq, ← intervalIntegral.integral_interval_sub_left (hF.int c _) (hF.int c _),
    ← integral_cutAt, ← integral_cutAt,
    intervalIntegral.integral_interval_sub_left (hci c b) (hci c a)]

end IGBlueprint.Lib.PathAC
