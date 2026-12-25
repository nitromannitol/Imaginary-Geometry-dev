import MoT.S03F5A
import MoT.S03F3C

/-!
# 3.F5, part B: the size of the modes

Almost surely `∑ n^{-1} sup_{[0,R]} |a_n| < ∞` for every `R`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F5
open Anc6 S03F3 S03F1

/-- As `S03F3.mode_tail`, for every level. -/
theorem tail_level {v : ℝ} (_hv : 0 ≤ v) {n : ℕ} (hn : 0 < n) (R : ℕ) {l : ℝ} (hl0 : 0 ≤ l) :
    modeLaw v n {X | ∃ x : ℝ, |x| ≤ R ∧ √(v / n) * (Real.exp 1 * l) < |X x|} ≤
      ENNReal.ofReal ((2 * n * R + 1) * (tailK * Real.exp (-l))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hms : MeasurableSet {X : C(ℝ, ℝ) | ∃ x : ℝ, |x| ≤ R ∧ √(v / n) * (Real.exp 1 * l) < |X x|} := by
    have h : IsClosed {X : C(ℝ, ℝ) | ∃ x : ℝ, |x| ≤ R ∧ √(v / n) * (Real.exp 1 * l) < |X x|}ᶜ := by
      have e : {X : C(ℝ, ℝ) | ∃ x : ℝ, |x| ≤ R ∧ √(v / n) * (Real.exp 1 * l) < |X x|}ᶜ =
          ⋂ x ∈ Icc (-(R : ℝ)) R, {X : C(ℝ, ℝ) | |X x| ≤ √(v / n) * (Real.exp 1 * l)} := by
        ext X; simp [abs_le]
      rw [e]
      exact isClosed_biInter fun x _ => isClosed_le (continuous_eval_const x).abs continuous_const
    exact h.measurableSet.of_compl
  unfold modeLaw
  rw [Measure.map_apply (measurable_modePath v n) hms]
  let T : ℤ → ℝ≥0 := fun k => (Real.exp (2 * ((k : ℝ) + 1))).toNNReal
  have hTc : ∀ k, ((T k : ℝ≥0) : ℝ) = Real.exp (2 * ((k : ℝ) + 1)) := fun k =>
    Real.coe_toNNReal _ (Real.exp_pos _).le
  have hTs : ∀ k, √(T k : ℝ) = Real.exp ((k : ℝ) + 1) := fun k => by
    rw [hTc, show 2 * ((k : ℝ) + 1) = ((k : ℝ) + 1) + ((k : ℝ) + 1) by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hTp : ∀ k, 0 < T k := fun k => Real.toNNReal_pos.2 (Real.exp_pos _)
  have hsub : modePath v n ⁻¹' {X | ∃ x : ℝ, |x| ≤ R ∧ √(v / n) * (Real.exp 1 * l) < |X x|} ⊆
      ⋃ k ∈ Finset.Icc (-((n * R : ℕ) : ℤ)) ((n * R : ℕ) : ℤ), {w | ∃ t ≤ T k, l * √(T k) < |w t|} := by
    rintro w ⟨x, hx, hl⟩
    change √(v / n) * (Real.exp 1 * l) < |√(v / n) * (Real.exp (-(n * x)) * w (Real.exp (2 * (n * x))).toNNReal)| at hl
    set s : ℝ := n * x with hsdef
    have h1 : Real.exp 1 * l < Real.exp (-s) * |w (Real.exp (2 * s)).toNNReal| := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)] at hl
      exact lt_of_mul_lt_mul_left hl (Real.sqrt_nonneg _)
    have hk1 := Int.floor_le s
    have hk2 := (Int.lt_floor_add_one s).le
    have hs : |s| ≤ ((n * R : ℕ) : ℝ) := by
      rw [hsdef, abs_mul, abs_of_pos hn']; push_cast; gcongr
    rw [abs_le] at hs
    refine mem_iUnion₂.2 ⟨⌊s⌋, Finset.mem_Icc.2 ⟨Int.le_floor.2 (by push_cast at hs ⊢; exact hs.1),
      Int.floor_le_iff.2 (by push_cast at hs ⊢; linarith [hs.2])⟩, (Real.exp (2 * s)).toNNReal, ?_, ?_⟩
    · exact Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (by linarith))
    · rw [hTs]
      have h2 : Real.exp s * (Real.exp 1 * l) < |w (Real.exp (2 * s)).toNNReal| := by
        have := mul_lt_mul_of_pos_left h1 (Real.exp_pos s)
        rwa [← mul_assoc (Real.exp s) (Real.exp (-s)), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          one_mul] at this
      refine lt_of_le_of_lt ?_ h2
      rw [← mul_assoc, ← Real.exp_add, mul_comm]
      gcongr
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => wiener_tail (hTp k) l).trans (le_of_eq ?_)
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
    ENNReal.ofReal_mul (p := (2 * n * R + 1 : ℝ)) (by positivity)]
  congr 1
  rw [show ((n * R : ℕ) : ℤ) + 1 - -((n * R : ℕ) : ℤ) = ((2 * n * R + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast, ← ENNReal.ofReal_natCast]
  congr 1; push_cast; ring

/-- The level for the mode `n`. -/
def lev (n : ℕ) : ℝ := 2 * (√(2 / n) * (Real.exp 1 * √√n))

theorem lev_nonneg (n : ℕ) : 0 ≤ lev n := by unfold lev; positivity

/-- The mode started at zero exceeds its level on `[0, R]`. -/
def bigH (n R : ℕ) : Set HalfPath := {X | ∃ t : ℝ≥0, t ≤ R ∧ lev n < |X t|}

theorem measurableSet_bigH (n R : ℕ) : MeasurableSet (bigH n R) := by
  have h : IsClosed (bigH n R)ᶜ := by
    have e : (bigH n R)ᶜ = ⋂ t ∈ Iic (R : ℝ≥0), {X : HalfPath | |X t| ≤ lev n} := by
      ext X; simp [bigH]
    rw [e]
    exact isClosed_biInter fun x _ => isClosed_le (continuous_eval_const x).abs continuous_const
  exact h.measurableSet.of_compl

theorem mix_tail {n : ℕ} (hn : 0 < n) (R : ℕ) :
    mixMode n (bigH n R) ≤ ENNReal.ofReal ((2 * R + 1) * (479001600 * tailK) * (1 / (n : ℝ) ^ 2)) := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hsub : startMode n ⁻¹' bigH n R ⊆
      {X | ∃ x : ℝ, |x| ≤ R ∧ √(2 / n) * (Real.exp 1 * √√n) < |X x|} := by
    rintro Y ⟨t, ht, hl⟩
    change 2 * (√(2 / n) * (Real.exp 1 * √√n)) < |Y t - Real.exp (-(n * (t : ℝ))) * Y 0| at hl
    by_contra hc
    have hc' : ∀ x, |x| ≤ (R : ℝ) → |Y x| ≤ √(2 / n) * (Real.exp 1 * √√n) := fun x hx =>
      not_lt.1 fun h => hc ⟨x, hx, h⟩
    have h1 := hc' t (by rw [NNReal.abs_eq]; exact_mod_cast ht)
    have h2 := hc' 0 (by simp)
    have h3 : Real.exp (-(n * (t : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by have := t.2; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n) t.2])
    have h4 := abs_sub (Y t) (Real.exp (-(n * (t : ℝ))) * Y 0)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h4
    have h5 : Real.exp (-(n * (t : ℝ))) * |Y 0| ≤ 1 * |Y 0| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    linarith
  unfold mixMode
  rw [Measure.map_apply (measurable_startMode n) (measurableSet_bigH n R)]
  refine (measure_mono hsub).trans ((tail_level zero_le_two hn R (Real.sqrt_nonneg _)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have hsn : 0 < √√(n : ℝ) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have h1 := Real.pow_div_factorial_le_exp _ hsn.le 12
  have h2 : √√(n : ℝ) ^ 12 = (n : ℝ) ^ 3 := by
    rw [show 12 = 2 * (2 * 3) by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), pow_mul,
      Real.sq_sqrt (by linarith)]
  rw [h2] at h1
  have h3 : Real.exp (-√√n) ≤ 479001600 / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    simpa [Nat.factorial] using h1
  have h4 : (2 * n * R + 1 : ℝ) ≤ (2 * R + 1) * n := by nlinarith
  calc _ ≤ ((2 * R + 1) * n) * (tailK * (479001600 / (n : ℝ) ^ 3)) :=
        mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 tailK_nonneg)
          (mul_nonneg tailK_nonneg (Real.exp_pos _).le) (by positivity)
    _ = _ := by field_simp

theorem lev_summable : Summable fun n : ℕ => lev (n + 1) / ((n : ℝ) + 1) := by
  have h1 : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num))
  refine (h1.mul_left (2 * √2 * Real.exp 1)).congr fun n => ?_
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have e0 : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  unfold lev
  rw [e0]
  generalize ((n + 1 : ℕ) : ℝ) = m at hm
  have e1 : √√m = m ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le]; norm_num
  have e2 : √m = m ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow m
  have e3 : m ^ (5 / 4 : ℝ) * m ^ (1 / 4 : ℝ) = m ^ (1 / 2 : ℝ) * m := by
    nth_rewrite 4 [← Real.rpow_one m]
    rw [← Real.rpow_add hm, ← Real.rpow_add hm]; norm_num
  rw [Real.sqrt_div zero_le_two, e1, e2]
  have p1 := Real.rpow_pos_of_pos hm (5 / 4)
  have p2 := Real.rpow_pos_of_pos hm (1 / 2)
  field_simp
  linear_combination (-1 : ℝ) * e3

/-- `Tame` of `HalfSeries`. -/
def TameH (a : ℕ → HalfPath) : Prop :=
  ∀ R : ℝ≥0, ∃ M : ℕ → ℝ, (∀ n, ∀ t ≤ R, |a n t| ≤ M n) ∧ Summable fun n => M n / ((n : ℝ) + 1)

/-- The law of the modes. -/
abbrev modesLaw : Measure (ℕ → HalfPath) := Measure.infinitePi fun n : ℕ => mixMode (n + 1)

theorem modes_eval (n : ℕ) : MeasurePreserving (fun a : ℕ → HalfPath => a n) modesLaw (mixMode (n + 1)) :=
  measurePreserving_eval_infinitePi _ n

theorem ae_tameH : ∀ᵐ a ∂modesLaw, TameH a := by
  have h : ∀ R : ℕ, ∀ᵐ a ∂modesLaw, {n | a n ∈ bigH (n + 1) R}.Finite := by
    intro R
    refine ae_finite_setOfPred_mem (s := fun n => {a : ℕ → HalfPath | a n ∈ bigH (n + 1) R}) ?_
    have hs : Summable fun n : ℕ => (2 * R + 1) * (479001600 * tailK) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    have := (modes_eval n).measure_preimage (measurableSet_bigH (n + 1) R).nullMeasurableSet
    exact this.le.trans (mix_tail n.succ_pos R)
  filter_upwards [ae_all_iff.2 h] with a ha R
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have hb : ∀ n, ∃ B : ℝ, ∀ t ≤ R, |a n t| ≤ B := fun n => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).exists_bound_of_continuousOn
      (a n).continuous.continuousOn
    exact ⟨B, fun t ht => hB t ⟨zero_le, ht⟩⟩
  choose B hB using hb
  refine ⟨fun n => if a n ∈ bigH (n + 1) N then B n else lev (n + 1), fun n t ht => ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hB n t ht
    · by_contra hc
      exact hi ⟨t, ht.trans hN, not_le.1 hc⟩
  · refine (summable_congr_cofinite ?_).2 lev_summable
    filter_upwards [(ha N).compl_mem_cofinite] with n hi
    have hi' : a n ∉ bigH (n + 1) N := hi
    rw [ite_eq_right hi']

theorem ae_zero : ∀ᵐ a ∂modesLaw, ∀ n, a n 0 = 0 := by
  refine ae_all_iff.2 fun n => ?_
  have h : ∀ᵐ X ∂mixMode (n + 1), X 0 = 0 := by
    unfold mixMode
    refine (ae_map_iff (measurable_startMode _).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)).2 (Eventually.of_forall fun Y => ?_)
    show Y ((0 : ℝ≥0) : ℝ) - Real.exp (-(((n + 1 : ℕ) : ℝ) * ((0 : ℝ≥0) : ℝ))) * Y 0 = 0
    simp
  exact (modes_eval n).quasiMeasurePreserving.ae h

theorem ae_rad_zero : ∀ᵐ b ∂mixRad, b 0 = 0 := by
  unfold mixRad
  refine (ae_map_iff measurable_scale.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)).2 ?_
  have hB : IsPreBrownianReal (fun t (b : HalfPath) => b t) wiener := isWiener_wiener.toIsPreBrownianReal
  filter_upwards [hB.eval_zero_ae_eq_zero] with w hw
  show √2 * w 0 = 0
  have hw' : w 0 = 0 := hw
  rw [hw', mul_zero]

end MoT.S03F5
