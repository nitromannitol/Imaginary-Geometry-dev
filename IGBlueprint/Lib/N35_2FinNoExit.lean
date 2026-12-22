import IGBlueprint.Lib.N35_2FinReach
import IGBlueprint.Lib.N35_2FinCollar

/-!
# Node 35.2: while the distances stay below the squared half-angle sine

`phE a m i₀ r t = (S - G₀)(t) - sin²(S_t/2) e^{-t/8}` for the last gap `S` and the first gap `G₀`.
While it is nonpositive:
* `abs_thq_le`: the drift which turns the last gap into a one-force gap is at most `C e^{-t/8}`;
* `rate_ge`: the distances decay at the rate of the clock of the gap.
`no_exit`: if the one-force gap has a collar larger than the initial distance, the level is never
reached and the two gaps agree for all times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib

/-! ### Two half-angles which are close compared with the squared sine -/

section Trig

variable {x z : ℝ}

theorem abs_sin_half_sub (x z : ℝ) : |Real.sin (x / 2) - Real.sin (z / 2)| ≤ |x - z| / 2 := by
  have := Real.lipschitzWith_sin.dist_le_mul (x / 2) (z / 2)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div, abs_div, abs_two] at this
  exact this

theorem cot_sub_eq (hx : Real.sin (x / 2) ≠ 0) (hz : Real.sin (z / 2) ≠ 0) :
    Real.cot (z / 2) - Real.cot (x / 2) =
      Real.sin ((x - z) / 2) / (Real.sin (z / 2) * Real.sin (x / 2)) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, show (x - z) / 2 = x / 2 - z / 2 by ring,
    Real.sin_sub]
  field_simp

theorem sin_half_nonneg (hx : x ∈ Icc 0 (2 * π)) : 0 ≤ Real.sin (x / 2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])

/-- The cotangents differ by at most `e` when the angles differ by at most `e sin²`. -/
theorem cot_sub_mem (hx : x ∈ Icc 0 (2 * π)) (hzx : z ≤ x) {e : ℝ} (he : e ∈ Icc 0 1)
    (h : x - z ≤ Real.sin (x / 2) ^ 2 * e) :
    Real.cot (z / 2) - Real.cot (x / 2) ∈ Icc 0 e := by
  set s := Real.sin (x / 2)
  have hs0 : 0 ≤ s := sin_half_nonneg hx
  have hs1 : s ≤ 1 := Real.sin_le_one _
  rcases hs0.eq_or_lt with h0 | h0
  · have : z = x := by rw [← h0] at h; linarith
    rw [this, sub_self]; exact ⟨le_rfl, he.1⟩
  have hd1 : x - z ≤ s ^ 2 := h.trans (mul_le_of_le_one_right (by positivity) he.2)
  have hsz : s / 2 ≤ Real.sin (z / 2) := by
    have := (abs_le.1 (abs_sin_half_sub x z)).2
    rw [abs_of_nonneg (by linarith)] at this
    have : s - Real.sin (z / 2) ≤ (x - z) / 2 := this
    nlinarith
  have hz0 : 0 < Real.sin (z / 2) := lt_of_lt_of_le (by linarith) hsz
  rw [cot_sub_eq h0.ne' hz0.ne']
  have hd2 : x - z ≤ 1 := hd1.trans (by nlinarith)
  have hn0 : 0 ≤ Real.sin ((x - z) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  refine ⟨div_nonneg hn0 (mul_pos hz0 h0).le, ?_⟩
  rw [div_le_iff₀ (mul_pos hz0 h0)]
  calc Real.sin ((x - z) / 2) ≤ (x - z) / 2 := Real.sin_le (by linarith)
    _ ≤ s ^ 2 * e / 2 := by linarith
    _ = e * (s / 2 * s) := by ring
    _ ≤ e * (Real.sin (z / 2) * s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsz hs0) he.1

/-- The cotangents spread at least at a third of the clock density. -/
theorem rate_ge (hx : x ∈ Icc 0 (2 * π)) (hz : z ∈ Ioo 0 (2 * π)) (hzx : z ≤ x)
    (h : x - z ≤ Real.sin (x / 2) ^ 2) :
    (x - z) * (1 / 3 * (1 / (2 * Real.sin (x / 2) ^ 2))) ≤
      Real.cot (z / 2) - Real.cot (x / 2) := by
  set s := Real.sin (x / 2)
  have hs0 : 0 ≤ s := sin_half_nonneg hx
  have hs1 : s ≤ 1 := Real.sin_le_one _
  have hz0 : 0 < Real.sin (z / 2) := N20_2.sin_half_pos hz
  rcases hs0.eq_or_lt with h0 | h0
  · have e : z = x := by rw [← h0] at h; linarith
    rw [e]; simp
  rw [cot_sub_eq h0.ne' hz0.ne']
  have hsz : Real.sin (z / 2) ≤ 3 / 2 * s := by
    have := (abs_le.1 (abs_sin_half_sub x z)).1
    rw [abs_of_nonneg (by linarith)] at this
    have : -((x - z) / 2) ≤ s - Real.sin (z / 2) := this
    nlinarith
  have hn : (x - z) / 4 ≤ Real.sin ((x - z) / 2) := by
    have h1 := Real.mul_le_sin (x := (x - z) / 2) (by linarith)
      (by nlinarith [Real.pi_gt_three])
    have h2 : (x - z) / 4 ≤ (x - z) / π :=
      div_le_div_of_nonneg_left (by linarith) Real.pi_pos Real.pi_le_four
    calc (x - z) / 4 ≤ (x - z) / π := h2
      _ = 2 / π * ((x - z) / 2) := by ring
      _ ≤ _ := h1
  rw [le_div_iff₀ (mul_pos hz0 h0)]
  calc (x - z) * (1 / 3 * (1 / (2 * s ^ 2))) * (Real.sin (z / 2) * s)
      ≤ (x - z) * (1 / 3 * (1 / (2 * s ^ 2))) * (3 / 2 * s * s) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsz hs0) ?_
        exact mul_nonneg (by linarith) (by positivity)
    _ = (x - z) / 4 := by field_simp; ring
    _ ≤ _ := hn

end Trig

/-! ### The level and the drift -/

variable {a : CircleWord} {q μ : ℝ} {r : Radial} {N : Angle}

/-- The level: distances against the squared sine. -/
def phE (a : CircleWord) (m i₀ : a.Idx) (r : Radial) (t : ℝ≥0) : ℝ :=
  (r.gap a m t - r.gap a i₀ t) - Real.sin (r.gap a m t / 2) ^ 2 * Real.exp (-(t : ℝ) / 8)

/-- The drift. -/
def thq (a : CircleWord) (q : ℝ) (m : a.Idx) (r : Radial) (t : ℝ≥0) : ℝ :=
  -(∑ j, a.ρ j / 2 * (Real.cot (r.gap a j t / 2) - Real.cot (r.gap a m t / 2))) / Real.sqrt q

/-- The bound of the drift. -/
def bdq (a : CircleWord) (q : ℝ) (t : ℝ) : ℝ := Rw a / Real.sqrt q * Real.exp (-t / 8)

theorem bdq_nonneg (a : CircleWord) (q t : ℝ) : 0 ≤ bdq a q t :=
  mul_nonneg (div_nonneg (Rw_nonneg a) (Real.sqrt_nonneg _)) (Real.exp_pos _).le

theorem abs_thq_le (h : Run a q μ r N) {m i₀ : a.Idx} (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i)
    {t : ℝ≥0} (ht : phE a m i₀ r t ≤ 0) : |thq a q m r t| ≤ bdq a q t := by
  have he : Real.exp (-(t : ℝ) / 8) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by have := t.2; linarith)⟩
  have hc : ∀ j, |Real.cot (r.gap a j t / 2) - Real.cot (r.gap a m t / 2)| ≤
      Real.exp (-(t : ℝ) / 8) := fun j => by
    have h1 := cot_sub_mem (h.mem m t) (h.mono j m t (hm j)) he (by
      have := h.mono i₀ j t (hi j)
      unfold phE at ht; linarith)
    rw [abs_of_nonneg h1.1]; exact h1.2
  unfold thq bdq Rw
  rw [abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg q), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg q)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_div, abs_two]
  exact mul_le_mul_of_nonneg_left (hc j) (by positivity)

/-- The integrated drift is the error of the last gap. -/
theorem int_thq (h : Run a q μ r N) (m : a.Idx) (t : ℝ≥0) :
    ∫ u in (0 : ℝ)..t, thq a q m r u.toNNReal = -Run.err a r m t / Real.sqrt q := by
  have hii : ∀ j, IntervalIntegrable (fun u : ℝ => a.ρ j / 2 *
      (Real.cot (r.gap a j u.toNNReal / 2) - Real.cot (r.gap a m u.toNNReal / 2))) volume 0 t :=
    fun j => ((GapContraction.intervalIntegrable_cot (h.cont j) (h.nc j t)).sub
      (GapContraction.intervalIntegrable_cot (h.cont m) (h.nc m t))).const_mul _
  unfold thq Run.err
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg,
    intervalIntegral.integral_finsetSum fun j _ => hii j]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (GapContraction.intervalIntegrable_cot (h.cont j) (h.nc j t))
    (GapContraction.intervalIntegrable_cot (h.cont m) (h.nc m t))]
  have := h.diff m j t
  show a.ρ j / 2 * (cotInt (r.gap a j) t - cotInt (r.gap a m) t) = _
  congr 1
  linarith

theorem continuous_phE (h : Run a q μ r N) (m i₀ : a.Idx) : Continuous (phE a m i₀ r) :=
  ((h.cont m).sub (h.cont i₀)).sub (((Real.continuous_sin.comp ((h.cont m).div_const 2)).pow 2).mul
    (Real.continuous_exp.comp ((NNReal.continuous_coe.neg).div_const 8)))

section NoExit

variable {m i₀ : a.Idx} {Bh Y : Angle}

/-- Up to a time before which the level is nonpositive, the last gap is the one-force gap. -/
theorem top_eq_one (hq : 0 < q) (hc : -2 < a.total) (h : Run a q μ r N) (hS0 : r.gap a m 0 = π)
    (hY : OneRad.GoodGap q a.total μ π Bh Y) (hB0 : Bh 0 = 0) {T : ℝ≥0}
    (hB : ∀ t ≤ T, Bh t = N t - Run.err a r m t / Real.sqrt q) : ∀ t ≤ T, r.gap a m t = Y t := by
  intro t ht
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have := abs_sub_le_of_err (κ := (a.total + 2) / 2) (E := fun _ => 0) (ε := 0) (T := T)
    (by linarith) (h.cont m) hY.1 (h.nc m) hY.2.2.1 (by rw [hS0, OneRad.goodGap_zero hY hB0])
    (fun u hu => by
      have e1 := h.top_eq m u
      have e2 := hY.2.2.2 u
      have e3 : Real.sqrt q * (Run.err a r m u / Real.sqrt q) = Run.err a r m u := by field_simp
      rw [hB u hu, mul_sub, e3] at e2
      rw [hS0] at e1
      linarith) (fun _ _ _ _ => by simp) le_rfl t ht
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

theorem half_le_clA (hY : Continuous Y) (hY' : ∀ t, Y t ∈ Ioo 0 (2 * π)) (t : ℝ≥0) :
    (t : ℝ) / 2 ≤ clA Y t := by
  have hc : Continuous fun u : ℝ => 1 / (2 * Real.sin (Y u.toNNReal / 2) ^ 2) := by
    refine continuous_const.div (continuous_const.mul ((Real.continuous_sin.comp
      ((hY.comp continuous_real_toNNReal).div_const 2)).pow 2)) fun u => ?_
    have := N20_2.sin_half_pos (hY' u.toNNReal)
    positivity
  have h1 := intervalIntegral.integral_mono_on t.coe_nonneg (intervalIntegrable_const (μ := volume) (c := 1 / 2))
    (hc.intervalIntegrable 0 t) fun u _ => by
      have h0 := N20_2.sin_half_pos (hY' u.toNNReal)
      have h2 := Real.sin_le_one (Y u.toNNReal / 2)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  unfold clA; linarith

/-- **No exit.** -/
theorem no_exit (hq : 0 < q) (hc : -2 < a.total) (h : Run a q μ r N) (hm : ∀ i, i ≤ m)
    (hS0 : r.gap a m 0 = π) (hY : OneRad.GoodGap q a.total μ π Bh Y) (hB0 : Bh 0 = 0) {δ : ℝ}
    (hδ : 0 < δ) (hYδ : ∀ t, Y t ∈ Ioo 0 (2 * π) ∧
      δ < Real.sin (Y t / 2) * Real.exp (1 / 24 * clA Y t))
    (hD : r.gap a m 0 - r.gap a i₀ 0 ≤ δ ^ 2)
    (hB : ∀ T, (∀ u ≤ T, phE a m i₀ r u ≤ 0) →
      ∀ t ≤ T, Bh t = N t - Run.err a r m t / Real.sqrt q) :
    ∀ t, phE a m i₀ r t ≤ 0 ∧ r.gap a m t = Y t := by
  have hφ := continuous_phE h m i₀
  -- strictness
  have key : ∀ T, (∀ u ≤ T, phE a m i₀ r u ≤ 0) → phE a m i₀ r T < 0 := by
    intro T hT
    have hSY := top_eq_one hq hc h hS0 hY hB0 (hB T hT)
    have hsc : Continuous fun t : ℝ≥0 => Real.sin (Y t / 2) :=
      Real.continuous_sin.comp (hY.1.div_const 2)
    obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le : 0 ≤ T))
      (hsc.continuousOn (s := Icc 0 T))
    set η := Real.sin (Y u₀ / 2)
    have hη : 0 < η := N20_2.sin_half_pos (hYδ u₀).1
    let k : ℝ → ℝ := fun u => 1 / 3 * (1 / (2 * max η (Real.sin (Y u.toNNReal / 2)) ^ 2))
    have hk : Continuous k := by
      refine continuous_const.mul (continuous_const.div (continuous_const.mul
        ((continuous_const.max (hsc.comp continuous_real_toNNReal)).pow 2)) fun u => ?_)
      have := hη.trans_le (le_max_left η (Real.sin (Y u.toNNReal / 2)))
      positivity
    have hkeq : ∀ u : ℝ≥0, u ≤ T → k u = 1 / 3 * (1 / (2 * Real.sin (Y u / 2) ^ 2)) := fun u hu => by
      simp only [k, Real.toNNReal_coe]
      rw [max_eq_right (hu₀ ⟨zero_le, hu⟩)]
    have hdec := decay_gen (T := T) hk (fun u => by positivity) (h.cont m) (h.cont i₀) (h.nc m)
      (h.nc i₀) (fun u hu hz => by
        rw [hkeq u hu, ← hSY u hu]
        refine rate_ge (h.mem m u) hz (h.mono i₀ m u (hm i₀)) ?_
        have h1 := hT u hu
        unfold phE at h1
        have h2 : Real.exp (-(u : ℝ) / 8) ≤ 1 :=
          Real.exp_le_one_iff.2 (by have := u.2; linarith)
        nlinarith [sq_nonneg (Real.sin (r.gap a m u / 2))])
      (fun t _ => h.diff m i₀ t) T le_rfl
    have hint : ∫ u in (0 : ℝ)..T, k u = 1 / 3 * clA Y T := by
      unfold clA
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le T.coe_nonneg] at hu
      have := hkeq u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
      rwa [Real.coe_toNNReal _ hu.1] at this
    rw [hint] at hdec
    set A := clA Y T
    have hA : (T : ℝ) / 2 ≤ A := half_le_clA hY.1 (fun t => (hYδ t).1) T
    have h1 := (hYδ T).2
    have hD' : r.gap a m T - r.gap a i₀ T ≤ δ ^ 2 * Real.exp (-(1 * (1 / 3 * A))) :=
      hdec.trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)
    have h2 : δ ^ 2 < (Real.sin (Y T / 2) * Real.exp (1 / 24 * A)) ^ 2 := by
      exact pow_lt_pow_left₀ h1 hδ.le (by norm_num)
    have h3 : (Real.sin (Y T / 2) * Real.exp (1 / 24 * A)) ^ 2 * Real.exp (-(1 * (1 / 3 * A))) ≤
        Real.sin (Y T / 2) ^ 2 * Real.exp (-(T : ℝ) / 8) := by
      rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
      push_cast
      linarith
    have h4 := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-(1 * (1 / 3 * A))))
    unfold phE
    rw [hSY T le_rfl] at hD' ⊢
    linarith
  have h0 : phE a m i₀ r 0 ≤ 0 := by
    have h1 := (hYδ 0).2
    rw [OneRad.goodGap_zero hY hB0] at h1
    have h2 : clA Y 0 = 0 := by simp [clA]
    rw [h2, mul_zero, Real.exp_zero, mul_one, Real.sin_pi_div_two] at h1
    have h3 : phE a m i₀ r 0 = (r.gap a m 0 - r.gap a i₀ 0) - 1 := by
      unfold phE; rw [hS0, Real.sin_pi_div_two]; simp
    rw [h3]
    nlinarith
  have hall : ∀ t, phE a m i₀ r t ≤ 0 := by
    by_contra hcon
    push Not at hcon
    let S : Set ℝ≥0 := {t | 0 < phE a m i₀ r t}
    have hSne : S.Nonempty := hcon
    have hSo : IsOpen S := isOpen_lt continuous_const hφ
    set T := sInf S
    have hbelow : ∀ u < T, phE a m i₀ r u ≤ 0 := fun u hu => by
      by_contra hc
      have huS : u ∈ S := not_le.1 hc
      exact absurd (csInf_le (OrderBot.bddBelow _) huS) (not_le.2 hu)
    have hTS : T ∉ S := by
      intro hTS
      rcases eq_or_ne T 0 with hT0 | hT0
      · rw [hT0] at hTS; exact absurd h0 (not_le.2 hTS)
      · obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hSo.mem_nhds hTS)
          ⟨0, pos_iff_ne_zero.2 hT0⟩
        obtain ⟨w, hw1, hw2⟩ := exists_between hl
        exact absurd (hbelow w hw2) (not_le.2 (hsub ⟨hw1, hw2.le⟩))
    have hT := key T fun u hu => by
      rcases hu.lt_or_eq with h | rfl
      · exact hbelow u h
      · exact not_lt.1 hTS
    have hcl : T ∈ closure S := csInf_mem_closure hSne (OrderBot.bddBelow _)
    have : 0 ≤ phE a m i₀ r T :=
      closure_minimal (fun u (hu : 0 < phE a m i₀ r u) => hu.le) (isClosed_le continuous_const hφ) hcl
    linarith
  exact fun t => ⟨hall t, top_eq_one hq hc h hS0 hY hB0 (hB t fun u _ => hall u) t le_rfl⟩

end NoExit

end IGBlueprint.Lib.N35_2Fin
