import IGBlueprint.Lib.N31_1FinDefs
import IGBlueprint.Lib.N29_8FinMean

/-!
# Node 31.1, piece N8: the mean in a window at a bank

`bankMean`: in a window of radius `4 a` at a bank point, the mean of the ray minus `chi` times the argument of the
derivative of the chart is harmonic, and it differs from `± lam k` by at most `Im v`, if the bank contains the interval of
radius `Λ a` with `Λ ≥ 4 + 4 / √k`.

By `N29_8Fin.mean_formula` this function is explicit: the only terms which are not affine are the arguments of
`1 - exp (i (y + U))` and `1 - exp (i (y + V))`. `arg_dev`: such an argument differs from its linear value on the line by
at most the height divided by the distance to the marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.Lib.N27_1Fin (Bk Rb Lb ph Ar)
open IGBlueprint.Lib.N29_7Fin (Psi Lam)

theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  obtain ⟨c, hc, h1⟩ := exists_deriv_eq_slope Real.sinh h Real.continuous_sinh.continuousOn
    Real.differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero, eq_div_iff h.ne'] at h1
  have h2 : Real.cosh c ≤ Real.cosh x := Real.cosh_le_cosh.2 (by
    rw [abs_of_pos hc.1, abs_of_pos h]; exact hc.2.le)
  rw [← h1, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 hx

/-- The cotangent is at most the inverse of the distance to the zeros of the sine. -/
theorem cot_dist {t D : ℝ} (hD : 0 < D) (h1 : D ≤ t) (h2 : t ≤ π - D) : D * |Real.cos t| ≤ Real.sin t := by
  have key : ∀ s : ℝ, D ≤ s → s ≤ π / 2 → D * |Real.cos s| ≤ Real.sin s := by
    intro s hs hs2
    have h0 : 0 < s := hD.trans_le hs
    have hc : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hs2⟩
    rw [abs_of_nonneg hc]
    rcases hs2.eq_or_lt with h3 | h3
    · rw [h3, Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two]; exact zero_le_one
    · have hc' : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h3⟩
      have h4 := Real.lt_tan h0 h3
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc'] at h4
      nlinarith
  rcases le_total t (π / 2) with h | h
  · exact key t h1 h
  · have h3 := key (π - t) (by linarith) (by linarith)
    rwa [Real.cos_pi_sub, Real.sin_pi_sub, abs_neg] at h3

/-- **The argument of `1 - exp (i w)` near the line**, at the distance `D` from the marks. -/
theorem arg_dev {w : ℂ} {D : ℝ} (hD : 0 < D) (h1 : D ≤ w.re) (h2 : w.re ≤ 2 * π - D) (h3 : 0 < w.im) :
    |(1 - cexp (I * w)).arg - (w.re - π) / 2| ≤ w.im / D := by
  have hpi := Real.pi_pos
  set x := w.re / 2 with hx
  set y := w.im / 2 with hy
  set S : ℂ := ⟨Real.sin x * Real.cosh y, Real.cos x * Real.sinh y⟩ with hS
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcosh := Real.cosh_pos y
  have hy0 : 0 < y := by linarith
  have hre : 0 < S.re := mul_pos hsin hcosh
  have hSe : S = Complex.sin (w / 2) := by
    have h : w / 2 = (x : ℂ) + (y : ℂ) * I := by
      refine Complex.ext ?_ ?_ <;> simp [hx, hy]
    rw [h, Complex.sin_add_mul_I]
    refine Complex.ext ?_ ?_ <;>
      simp [hS, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  -- the factorization
  have hfac : 1 - cexp (I * w) = ((2 * Real.exp (-y) : ℝ) : ℂ) * (cis (x - π / 2) * S) := by
    have e1 : cis (x - π / 2) = cexp ((x : ℂ) * I) * -I := by
      unfold cis
      rw [show ((x - π / 2 : ℝ) : ℂ) * I = (x : ℂ) * I + (-(π / 2 : ℝ) * I : ℂ) by push_cast; ring, Complex.exp_add]
      congr 1
      have := Complex.exp_neg_pi_div_two_mul_I
      rw [← this]; push_cast; ring_nf
    have e2 : ((Real.exp (-y) : ℝ) : ℂ) * cexp ((x : ℂ) * I) = cexp (I * (w / 2)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      refine Complex.ext ?_ ?_ <;> simp [hx, hy]
    have e3 : cexp (I * w) = cexp (I * (w / 2)) * cexp (I * (w / 2)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e4 : cexp (I * (w / 2)) * cexp (-(w / 2) * I) = 1 := by
      rw [← Complex.exp_add]; simp [mul_comm]
    have e5 : cexp (w / 2 * I) = cexp (I * (w / 2)) := by rw [mul_comm]
    rw [e1, hSe, Complex.sin, e3, e5]
    push_cast
    rw [show (2 : ℂ) * cexp (-(y : ℂ)) * (cexp ((x : ℂ) * I) * -I * ((cexp (-(w / 2) * I) - cexp (I * (w / 2))) * I / 2)) =
      (cexp (-(y : ℂ)) * cexp ((x : ℂ) * I)) * (cexp (-(w / 2) * I) - cexp (I * (w / 2))) * -(I * I) by ring,
      Complex.I_mul_I]
    have e2' : cexp (-(y : ℂ)) * cexp ((x : ℂ) * I) = cexp (I * (w / 2)) := by
      rw [← e2]; push_cast; rfl
    rw [e2']
    linear_combination -e4
  have hS0 : S ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have ha : ArgOf (x - π / 2 + S.arg) (1 - cexp (I * w)) := by
    rw [hfac]
    have hr : 0 < 2 * Real.exp (-y) := by positivity
    have b1 : ArgOf 0 ((2 * Real.exp (-y) : ℝ) : ℂ) :=
      ⟨Complex.ofReal_ne_zero.2 hr.ne', by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; simp [cis]⟩
    have b2 : ArgOf (x - π / 2) (cis (x - π / 2)) :=
      ⟨Complex.exp_ne_zero _, by
        have : ‖cis (x - π / 2)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        rw [this]; simp⟩
    have b3 := N27_2.arg_mul b1 (N27_2.arg_mul b2 (N27_1Fin.argOf_arg hS0))
    rwa [zero_add] at b3
  have hSa : |S.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have hpos : 0 < (1 - cexp (I * w)).re := by
    have h5 : (cexp (I * w)).re ≤ ‖cexp (I * w)‖ := Complex.re_le_norm _
    have h6 : ‖cexp (I * w)‖ < 1 := by
      rw [Complex.norm_exp, show (I * w).re = -w.im by simp]
      exact Real.exp_lt_one_iff.2 (by linarith)
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hW : |(1 - cexp (I * w)).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hpos)
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (N27_1Fin.argOf_arg ha.1) ha
  have he : (1 - cexp (I * w)).arg = x - π / 2 + S.arg := by
    refine N29_7Fin.eq_of_near_turn (j := n) (by unfold fullTurn at hn; linarith) ?_
    rw [abs_lt] at hSa hW ⊢
    constructor <;> linarith [hSa.1, hSa.2, hW.1, hW.2]
  rw [he, show x - π / 2 + S.arg - (w.re - π) / 2 = S.arg by rw [hx]; ring]
  -- the size of the correction
  have h5 : |S.arg| ≤ |S.im / S.re| := by
    rw [← Complex.tan_arg]
    rcases (abs_nonneg S.arg).eq_or_lt with h | h
    · rw [← h]; exact abs_nonneg _
    · refine (Real.lt_tan h hSa).le.trans ?_
      rcases abs_cases S.arg with ⟨h6, -⟩ | ⟨h6, -⟩
      · rw [h6]; exact le_abs_self _
      · rw [h6, Real.tan_neg]; exact neg_le_abs _
  refine h5.trans ?_
  have h6 := cot_dist (t := x) (D := D / 2) (by linarith) (by linarith) (by linarith)
  have h7 := sinh_le_mul_cosh hy0.le
  rw [abs_div, abs_of_pos hre, div_le_div_iff₀ hre hD]
  show |Real.cos x * Real.sinh y| * D ≤ w.im * (Real.sin x * Real.cosh y)
  rw [abs_mul, abs_of_nonneg (Real.sinh_nonneg_iff.2 hy0.le)]
  have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg hD.le (abs_nonneg (Real.cos x)))
  have h9 := mul_le_mul_of_nonneg_right h6 (mul_nonneg h3.le hcosh.le)
  have h10 : w.im = 2 * y := by rw [hy]; ring
  rw [h10] at h9 ⊢
  linarith

variable {e : PlaneRay} {k : ℝ}

/-- The function of the statement in the cover chart. -/
theorem ext_formula (he : N29_7Fin.Fine e) (hk : 0 < k) {y : ℂ} (hy : 0 < y.im) :
    e.extMean (sd k) 0 (cexp (Psi e 0 y)) - chi k * (Lam e 0 (y, y) + expTurn (Psi e 0 y) (Psi e 0 y)) =
      (e.lifted (sd k).ρ 0).harmonic (sd k).q (sd k).C (cexp (I * y)) - π * chi k / 2 + chi k * y.re := by
  have h := N29_8Fin.mean_formula he.gen (sd k) 0 hy
  have hb : (sd k).b = 0 := rfl
  have hs : (sd k).σ = chi k := rfl
  have hA : (sd k).A + (sd k).σ = chi k := by
    have h1 := Real.sqrt_pos.2 hk
    have h2 := Real.mul_self_sqrt hk.le
    show (2 - k + fullTurn * 0 / lam k + 2) * lam k / fullTurn - chi k + chi k = chi k
    unfold fullTurn chi QuantumZipper.chiC lam InteractingSLE.sleLambda
    have h3 := Real.pi_pos
    field_simp
    nlinarith
  rw [hA, hb, hs] at h
  rw [N27_1Q5.expTurn_self]
  linear_combination h

theorem alg_id (hk : 0 < k) (u v x i A₁ A₂ : ℝ) :
    π * chi k / 2 - (2 - k) * π / (2 * Real.sqrt k) + (u + (2 - k) * v / 2) / Real.sqrt k - 2 / Real.sqrt k * A₁ -
      (2 - k) / Real.sqrt k * A₂ - π * chi k / 2 + chi k * x - lam k * (1 - 2 * i) =
      -(2 / Real.sqrt k * (A₁ - (x + u + i * (2 * π) - π) / 2)) - (2 - k) / Real.sqrt k * (A₂ - (x + v - π) / 2) := by
  have hq := Real.sqrt_pos.2 hk
  have hq2 := Real.mul_self_sqrt hk.le
  unfold chi QuantumZipper.chiC lam InteractingSLE.sleLambda
  generalize Real.sqrt k = n at hq hq2 ⊢
  subst hq2
  field_simp
  ring

/-- The deviation from the boundary value, for the winding index `i` of the first mark. -/
theorem mean_dev (hk : flowing k) {y : ℂ} {i D : ℝ} (hi : i = 0 ∨ i = 1) (hD : 0 < D) (hy : 0 < y.im)
    (h1 : D ≤ y.re + e.U 0 + i * (2 * π)) (h2 : y.re + e.U 0 + i * (2 * π) ≤ 2 * π - D)
    (h3 : D ≤ y.re + e.V 0) (h4 : y.re + e.V 0 ≤ 2 * π - D) :
    |(e.lifted (sd k).ρ 0).harmonic (sd k).q (sd k).C (cexp (I * y)) - π * chi k / 2 + chi k * y.re -
      lam k * (1 - 2 * i)| ≤ 4 / Real.sqrt k * (y.im / D) := by
  have hq := Real.sqrt_pos.2 hk.1
  have hq2 := Real.mul_self_sqrt hk.1.le
  have a1 := arg_dev (w := y + e.U 0 + i * (2 * π)) hD (by simpa using h1) (by simpa using h2) (by simpa using hy)
  have a2 := arg_dev (w := y + e.V 0) hD (by simpa using h3) (by simpa using h4) (by simpa using hy)
  have h5 : cexp (I * (y + e.U 0 + (i : ℂ) * (2 * π))) = cexp (I * (y + e.U 0)) := by
    rcases hi with h | h
    · rw [h]; simp
    · have h6 := N29_7Fin.exp_period (y + e.U 0) 1
      rw [h]; push_cast at h6 ⊢; rw [← h6]; ring_nf
  rw [h5] at a1
  rw [show (y + e.U 0 + (i : ℂ) * (2 * π)).re = y.re + e.U 0 + i * (2 * π) by simp,
    show (y + e.U 0 + (i : ℂ) * (2 * π)).im = y.im by simp] at a1
  rw [show (y + (e.V 0 : ℂ)).re = y.re + e.V 0 by simp, show (y + (e.V 0 : ℂ)).im = y.im by simp] at a2
  rw [N29_8Fin.harmonic_lifted]
  set A₁ := (1 - cexp (I * (y + e.U 0))).arg
  set A₂ := (1 - cexp (I * (y + e.V 0))).arg
  have hρ : (sd k).ρ = 2 - k := by show 2 - k + fullTurn * 0 / lam k = 2 - k; ring
  have hqq : (sd k).q = k := rfl
  have hC : (sd k).C = π * chi k / 2 - (2 - k) * π / (2 * Real.sqrt k) := by unfold Seed.C; rw [hρ]; rfl
  have key : (sd k).C + (e.U 0 + (sd k).ρ * e.V 0 / 2) / Real.sqrt (sd k).q - 2 / Real.sqrt (sd k).q * A₁ -
      (sd k).ρ / Real.sqrt (sd k).q * A₂ - π * chi k / 2 + chi k * y.re - lam k * (1 - 2 * i) =
      -(2 / Real.sqrt k * (A₁ - (y.re + e.U 0 + i * (2 * π) - π) / 2)) -
        (2 - k) / Real.sqrt k * (A₂ - (y.re + e.V 0 - π) / 2) := by
    rw [hC, hρ, hqq]
    exact alg_id hk.1 _ _ _ _ _ _
  rw [key]
  have h7 : |2 - k| ≤ 2 := abs_le.2 ⟨by linarith [hk.2], by linarith [hk.1]⟩
  have h9 : 0 ≤ y.im / D := div_nonneg hy.le hD.le
  have b1 : |2 / Real.sqrt k * (A₁ - (y.re + e.U 0 + i * (2 * π) - π) / 2)| ≤ 2 / Real.sqrt k * (y.im / D) := by
    rw [abs_mul, abs_of_pos (div_pos two_pos hq)]
    exact mul_le_mul_of_nonneg_left a1 (div_pos two_pos hq).le
  have b2 : |(2 - k) / Real.sqrt k * (A₂ - (y.re + e.V 0 - π) / 2)| ≤ 2 / Real.sqrt k * (y.im / D) := by
    rw [abs_mul, abs_div, abs_of_pos hq]
    exact mul_le_mul (div_le_div_of_nonneg_right h7 hq.le) a2 (abs_nonneg _) (div_pos two_pos hq).le
  have b3 := abs_sub (-(2 / Real.sqrt k * (A₁ - (y.re + e.U 0 + i * (2 * π) - π) / 2)))
    ((2 - k) / Real.sqrt k * (A₂ - (y.re + e.V 0 - π) / 2))
  rw [abs_neg] at b3
  refine b3.trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  ring

/-- **Piece N8: the mean in a window at a bank.** -/
theorem bankMean : BankMean := by
  intro k hk
  have hq := Real.sqrt_pos.2 hk.1
  refine ⟨4 + 4 / Real.sqrt k, by linarith [div_pos (show (0 : ℝ) < 4 by norm_num) hq], ?_⟩
  intro e he d y₀ a Λ ha hΛ hΛa hbk
  have hup : ∀ v ∈ halfDisk 4, 0 < ((y₀ : ℂ) + a * v).im := fun v hv => by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]; exact mul_pos ha hv.1
  have hf : ∀ v ∈ halfDisk 4, e.extMean (sd k) 0 (ph e 0 y₀ (a * v)) - chi k * Ar e 0 y₀ (a * v) (a * v) =
      (e.lifted (sd k).ρ 0).harmonic (sd k).q (sd k).C (cexp (I * ((y₀ : ℂ) + a * v))) - π * chi k / 2 +
        chi k * ((y₀ : ℂ) + a * v).re := fun v hv => ext_formula he hk.1 (hup v hv)
  constructor
  · intro v hv
    have hd : Differentiable ℂ fun v : ℂ => cexp (I * ((y₀ : ℂ) + a * v)) := by fun_prop
    have hd' : Differentiable ℂ fun v : ℂ => (y₀ : ℂ) + a * v := by fun_prop
    have h1 : InnerProductSpace.HarmonicAt (fun v : ℂ => (e.lifted (sd k).ρ 0).harmonic (sd k).q (sd k).C
        (cexp (I * ((y₀ : ℂ) + a * v)))) v :=
      N4_1.harmonicAt_comp (f := fun v : ℂ => cexp (I * ((y₀ : ℂ) + a * v)))
        (N21_3.harmonicOnNhd_harmonic _ _ _ _ (N29_7Fin.exp_mem_D (hup v hv))) (hd.analyticAt v)
    have h2 := N21_3.harmonicAt_const_mul (hd'.analyticAt v).harmonicAt_re (chi k)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 ((h1.add (N21_3.harmonicAt_const (-(π * chi k / 2)) v)).add h2)
    filter_upwards [(N26_2.isOpen_halfDisk 4).mem_nhds hv] with u hu
    refine (hf u hu).trans ?_
    simp only [Pi.add_apply]
    ring
  · intro v hv
    show |e.extMean (sd k) 0 (ph e 0 y₀ (a * v)) - chi k * Ar e 0 y₀ (a * v) (a * v) - d.sign * lam k| ≤ v.im
    rw [hf v hv]
    have hvre := abs_lt.1 ((Complex.abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hv.2))
    have hre : ((y₀ : ℂ) + a * v).re = y₀ + a * v.re := by simp
    have him : ((y₀ : ℂ) + a * v).im = a * v.im := by simp
    have h4k : 0 < 4 / Real.sqrt k := div_pos (by norm_num) hq
    have hΛ4 : 4 / Real.sqrt k ≤ Λ - 4 := by linarith
    have hD : 0 < (Λ - 4) * a := mul_pos (h4k.trans_le hΛ4) ha
    have hΛ0 : 0 ≤ Λ * a := mul_nonneg (by linarith) ha.le
    have hb1 := hbk (-(Λ * a)) (by rw [abs_neg, abs_of_nonneg hΛ0])
    have hb2 := hbk (Λ * a) (by rw [abs_of_nonneg hΛ0])
    have hX := N29_6Fin.X_mem he.gen 0
    have hV : e.V 0 = e.U 0 + e.X 0 := rfl
    have ha1 : a * v.re < a * 4 := mul_lt_mul_of_pos_left hvre.2 ha
    have ha2 : a * (-4) < a * v.re := mul_lt_mul_of_pos_left hvre.1 ha
    have hvi : 0 < v.im := hv.1
    have hfin : 4 / Real.sqrt k * (a * v.im / ((Λ - 4) * a)) ≤ v.im := by
      have h5 : a * v.im / ((Λ - 4) * a) = v.im / (Λ - 4) := by
        rw [mul_comm a, mul_div_mul_right _ _ ha.ne']
      rw [h5, ← mul_div_assoc, div_le_iff₀ (h4k.trans_le hΛ4), mul_comm]
      exact mul_le_mul_of_nonneg_left hΛ4 hvi.le
    cases d with
    | left =>
      have hb1' : y₀ + -(Λ * a) + e.U 0 ∈ Ioo (-e.X 0) 0 := hb1
      have hb2' : y₀ + Λ * a + e.U 0 ∈ Ioo (-e.X 0) 0 := hb2
      have h := mean_dev (e := e) hk (y := (y₀ : ℂ) + a * v) (i := 1) (Or.inr rfl) hD (hup v hv)
        (by rw [hre]; nlinarith [hb1'.1, hb2'.2, hX.2]) (by rw [hre]; nlinarith [hb1'.1, hb2'.2, hX.2])
        (by rw [hre, hV]; nlinarith [hb1'.1, hb2'.2, hX.2]) (by rw [hre, hV]; nlinarith [hb1'.1, hb2'.2, hX.2])
      rw [him] at h
      refine le_trans (le_of_eq ?_) (h.trans hfin)
      congr 1
      show _ - (-1 : ℝ) * lam k = _
      ring
    | right =>
      have hb1' : y₀ + -(Λ * a) + e.U 0 ∈ Ioo 0 (2 * π - e.X 0) := hb1
      have hb2' : y₀ + Λ * a + e.U 0 ∈ Ioo 0 (2 * π - e.X 0) := hb2
      have h := mean_dev (e := e) hk (y := (y₀ : ℂ) + a * v) (i := 0) (Or.inl rfl) hD (hup v hv)
        (by rw [hre]; nlinarith [hb1'.1, hb2'.2, hX.1]) (by rw [hre]; nlinarith [hb1'.1, hb2'.2, hX.1])
        (by rw [hre, hV]; nlinarith [hb1'.1, hb2'.2, hX.1]) (by rw [hre, hV]; nlinarith [hb1'.1, hb2'.2, hX.1])
      rw [him] at h
      refine le_trans (le_of_eq ?_) (h.trans hfin)
      congr 1
      show _ - (1 : ℝ) * lam k = _
      ring

end IGBlueprint.Lib.N31_1Fin
