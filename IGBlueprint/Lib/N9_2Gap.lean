import IGBlueprint.Lib.N9_2Open

/-!
# Node 9.2: the gap to the opening image

For an unswallowed `x > 0`, with every `y > 0` unswallowed on `[0, t]`, the gap
`H = g(x) - R` to the opening image (`N9_2Open.Uo`) is

  `H_s = x · exp (-∫₀ˢ 2/(ux U))`,

with an integrable integrand (`gapR_eq`): the limit `y ↓ 0` of `N9_2Flow.log_gap`, by monotone
convergence. Hence `H > 0`, and `Q = g'(x)/H` of IG.tex 3590 has the closed form
`exp(∫ 2/(ux U) - ∫ 2/ux²)/x` (`QR_eq`) and is nondecreasing (`QR_mono`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_2Gap

open IGBlueprint IGBlueprint.Lib.N9_2Unhit IGBlueprint.Lib.N9_2Flow IGBlueprint.Lib.N9_2Open

variable {W : ℝ → ℝ} {x t : ℝ}

theorem yn_le {m n : ℕ} (h : m ≤ n) : yn n ≤ yn m := by
  rcases h.lt_or_eq with h | rfl
  · exact (yn_lt h).le
  · exact le_rfl

/-- `H = (x - y) e^{-∫ 2/(ux uy)}`. -/
theorem gap_exp (hW : Continuous W) (hW0 : W 0 = 0) {s y : ℝ} (hs0 : 0 ≤ s) (hy0 : 0 < y)
    (hyx : y < x) {ux uy : ℝ → ℝ} (hx' : FwdSol W x s ux) (hy' : FwdSol W y s uy) :
    ux s - uy s = (x - y) * Real.exp (-∫ r in (0 : ℝ)..s, 2 / (ux r * uy r)) := by
  have hH : 0 < ux s - uy s := sub_pos.2 (lt_on hW hW0 hx' hy' hyx s ⟨hs0, le_rfl⟩)
  rw [← Real.exp_log hH, log_gap hW hW0 hs0 hy0 hyx hx' hy', sub_eq_add_neg, Real.exp_add,
    Real.exp_log (sub_pos.2 hyx)]

/-- The integrals `∫₀ˢ 2/(ux uₙ)`. -/
def In (hall : ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol W y t u) (ux : ℝ → ℝ) (s : ℝ) (n : ℕ) :
    ℝ :=
  ∫ r in (0 : ℝ)..s, 2 / (ux r * us hall n r)

section Fixed

variable (hW : Continuous W) (hW0 : W 0 = 0)
  (hall : ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol W y t u) (hx : 0 < x) {ux : ℝ → ℝ}
  (hux : FwdSol W x t ux)

include hW0 hx hux in
theorem cont_n (n : ℕ) : ContinuousOn (fun r => 2 / (ux r * us hall n r)) (Icc 0 t) :=
  continuousOn_const.div (hux.1.mul (us_spec hall n).1) fun r hr =>
    (mul_pos (pos_on hW0 hx hux r hr) (us_pos hW0 hall n hr)).ne'

include hW0 hx hux in
theorem ii_n (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    IntervalIntegrable (fun r => 2 / (ux r * us hall n r)) volume 0 s := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hs.1]
  exact (cont_n hW0 hall hx hux n).mono (Icc_subset_Icc_right hs.2)

include hW hW0 hx hux in
theorem term_mono {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) {m n : ℕ} (hmn : m ≤ n) :
    2 / (ux r * us hall m r) ≤ 2 / (ux r * us hall n r) :=
  div_le_div_of_nonneg_left zero_le_two
    (mul_pos (pos_on hW0 hx hux r hr) (us_pos hW0 hall n hr))
    (mul_le_mul_of_nonneg_left (us_anti hW hW0 hall hr hmn) (pos_on hW0 hx hux r hr).le)

include hW hW0 hx hux in
theorem In_mono {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) : Monotone (In hall ux s) := fun m n hmn =>
  integral_mono_on hs.1 (ii_n hW0 hall hx hux m hs) (ii_n hW0 hall hx hux n hs) fun r hr =>
    term_mono hW hW0 hall hx hux ⟨hr.1, hr.2.trans hs.2⟩ hmn

include hW0 hx hux in
theorem In_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (n : ℕ) : 0 ≤ In hall ux s n :=
  intervalIntegral.integral_nonneg hs.1 fun r hr =>
    (div_pos two_pos (mul_pos (pos_on hW0 hx hux r ⟨hr.1, hr.2.trans hs.2⟩)
      (us_pos hW0 hall n ⟨hr.1, hr.2.trans hs.2⟩))).le

include hW hW0 hx hux in
theorem In_le {m : ℝ} (hm : 0 < m) (hge : ∀ r ∈ Icc (0 : ℝ) t, m ≤ ux r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) t) (n : ℕ) : In hall ux s n ≤ (us hall 0 s + W s) / m := by
  have h1 : In hall ux s n ≤ ∫ r in (0 : ℝ)..s, 2 / us hall n r / m := by
    refine integral_mono_on hs.1 (ii_n hW0 hall hx hux n hs)
      ((ii (us_spec hall n) hs 2).div_const m) fun r hr => ?_
    have hr' : r ∈ Icc (0 : ℝ) t := ⟨hr.1, hr.2.trans hs.2⟩
    have hu := us_pos hW0 hall n hr'
    rw [div_div]
    refine div_le_div_of_nonneg_left zero_le_two (mul_pos hu hm) ?_
    rw [mul_comm (us hall n r) m]
    exact mul_le_mul_of_nonneg_right (hge r hr') hu.le
  have e := ((us_spec hall n).2 s hs).2
  rw [intervalIntegral.integral_div] at h1
  have h2 : (∫ r in (0 : ℝ)..s, 2 / us hall n r) = us hall n s - yn n + W s := by linarith
  rw [h2] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ hm.le)
  have h3 := us_anti hW hW0 hall hs (Nat.zero_le n)
  have h4 := yn_pos n
  linarith

include hW hW0 hall hx hux in
/-- **The gap to the opening image.** -/
theorem gapR_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    IntervalIntegrable (fun r => 2 / (ux r * Uo W t r)) volume 0 s ∧
      ux s - Uo W t s = x * Real.exp (-∫ r in (0 : ℝ)..s, 2 / (ux r * Uo W t r)) := by
  have hsub : Ioc 0 s ⊆ Icc (0 : ℝ) t := fun r hr => ⟨hr.1.le, hr.2.trans hs.2⟩
  have hpx := pos_on hW0 hx hux
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (hs.1.trans hs.2)) hux.1
  have hm : 0 < ux r₀ := hpx r₀ hr₀
  have hge : ∀ r ∈ Icc (0 : ℝ) t, ux r₀ ≤ ux r := fun r hr => hmin hr
  have hFm : ∀ n, AEMeasurable (fun r => ENNReal.ofReal (2 / (ux r * us hall n r)))
      (volume.restrict (Ioc 0 s)) := fun n =>
    (((cont_n hW0 hall hx hux n).mono hsub).aemeasurable measurableSet_Ioc).ennreal_ofReal
  have hmono' : ∀ r ∈ Ioc (0 : ℝ) s,
      Monotone fun n => ENNReal.ofReal (2 / (ux r * us hall n r)) := fun r hr m n hmn =>
    ENNReal.ofReal_le_ofReal (term_mono hW hW0 hall hx hux (hsub hr) hmn)
  have hmono : ∀ᵐ r ∂volume.restrict (Ioc 0 s),
      Monotone fun n => ENNReal.ofReal (2 / (ux r * us hall n r)) :=
    ae_restrict_of_forall_mem measurableSet_Ioc hmono'
  have hFi : ∀ n, ∫⁻ r, ENNReal.ofReal (2 / (ux r * us hall n r)) ∂volume.restrict (Ioc 0 s) =
      ENNReal.ofReal (In hall ux s n) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).1 (ii_n hW0 hall hx hux n hs))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
        (div_pos two_pos (mul_pos (hpx r (hsub hr)) (us_pos hW0 hall n (hsub hr)))).le),
      In, intervalIntegral.integral_of_le hs.1]
  have hbdd : BddAbove (range (In hall ux s)) :=
    ⟨(us hall 0 s + W s) / ux r₀, by
      rintro _ ⟨n, rfl⟩
      exact In_le hW hW0 hall hx hux hm hge hs n⟩
  have hIt : Tendsto (In hall ux s) atTop (𝓝 (⨆ n, In hall ux s n)) :=
    tendsto_atTop_ciSup (In_mono hW hW0 hall hx hux hs) hbdd
  have hG : ∫⁻ r, (⨆ n, ENNReal.ofReal (2 / (ux r * us hall n r))) ∂volume.restrict (Ioc 0 s) =
      ENNReal.ofReal (⨆ n, In hall ux s n) := by
    rw [lintegral_iSup' hFm hmono]
    refine iSup_eq_of_tendsto (fun m n hmn => lintegral_mono_ae (hmono.mono fun r hr => hr hmn))
      ?_
    simp_rw [hFi]
    exact ENNReal.tendsto_ofReal hIt
  have hpos := (Uo_spec hW hW0 hall hs).2.1
  have hval : ∀ r ∈ Ioc (0 : ℝ) s, 0 < Uo W t r →
      (⨆ n, ENNReal.ofReal (2 / (ux r * us hall n r))) =
        ENNReal.ofReal (2 / (ux r * Uo W t r)) := fun r hr h =>
    iSup_eq_of_tendsto (hmono' r hr) (ENNReal.tendsto_ofReal (tendsto_const_nhds.div
      (tendsto_const_nhds.mul (tendsto_us hW hW0 hall (hsub hr)))
      (mul_pos (hpx r (hsub hr)) h).ne'))
  have hL : ∫⁻ r, ENNReal.ofReal (2 / (ux r * Uo W t r)) ∂volume.restrict (Ioc 0 s) =
      ENNReal.ofReal (⨆ n, In hall ux s n) := by
    rw [← hG]
    refine lintegral_congr_ae ?_
    filter_upwards [hpos, ae_restrict_mem measurableSet_Ioc] with r h hr
    exact (hval r hr h).symm
  have hUm : AEMeasurable (Uo W t) (volume.restrict (Ioc 0 s)) :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun n => ((us_spec hall n).1.mono hsub).aemeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => tendsto_us hW hW0 hall (hsub hr))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 s)] fun r => 2 / (ux r * Uo W t r) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
      div_nonneg zero_le_two (mul_nonneg (hpx r (hsub hr)).le (Uo_nonneg hW0 (hsub hr)))
  have hsm : AEStronglyMeasurable (fun r => 2 / (ux r * Uo W t r)) (volume.restrict (Ioc 0 s)) :=
    (aemeasurable_const.div (((hux.1.mono hsub).aemeasurable measurableSet_Ioc).mul
      hUm)).aestronglyMeasurable
  have hInt : IntegrableOn (fun r => 2 / (ux r * Uo W t r)) (Ioc 0 s) :=
    ⟨hsm, (hasFiniteIntegral_iff_ofReal hnn).2 (by rw [hL]; exact ENNReal.ofReal_lt_top)⟩
  have hI0 : 0 ≤ ⨆ n, In hall ux s n := le_ciSup_of_le hbdd 0 (In_nonneg hW0 hall hx hux hs 0)
  have hIeq : ∫ r in (0 : ℝ)..s, 2 / (ux r * Uo W t r) = ⨆ n, In hall ux s n := by
    rw [intervalIntegral.integral_of_le hs.1, integral_eq_lintegral_of_nonneg_ae hnn hsm, hL,
      ENNReal.toReal_ofReal hI0]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).2 hInt, ?_⟩
  rw [hIeq]
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx
  have hev : ∀ᶠ n in atTop,
      ux s - us hall n s = (x - yn n) * Real.exp (-In hall ux s n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hyx : yn n < x := lt_of_le_of_lt (yn_le hn) hN
    exact gap_exp hW hW0 hs.1 (yn_pos n) hyx (FwdSol.mono hs hux) (FwdSol.mono hs (us_spec hall n))
  have h1 : Tendsto (fun n => ux s - us hall n s) atTop (𝓝 (ux s - Uo W t s)) :=
    tendsto_const_nhds.sub (tendsto_us hW hW0 hall hs)
  have h2 : Tendsto (fun n => (x - yn n) * Real.exp (-In hall ux s n)) atTop
      (𝓝 ((x - 0) * Real.exp (-(⨆ n, In hall ux s n)))) :=
    (tendsto_const_nhds.sub tendsto_yn).mul ((Real.continuous_exp.tendsto _).comp hIt.neg)
  have h3 := tendsto_nhds_unique (h1.congr' hev) h2
  rw [h3, sub_zero]

include hW hW0 hall hx hux in
/-- **`Q = g'(x)/H` in closed form.** -/
theorem QR_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    Real.exp (-∫ r in (0 : ℝ)..s, 2 / (ux r) ^ 2) / (ux s - Uo W t s) =
      Real.exp ((∫ r in (0 : ℝ)..s, 2 / (ux r * Uo W t r)) -
        ∫ r in (0 : ℝ)..s, 2 / (ux r) ^ 2) / x := by
  rw [(gapR_eq hW hW0 hall hx hux hs).2, Real.exp_sub, Real.exp_neg, Real.exp_neg]
  have h1 := (Real.exp_pos (∫ r in (0 : ℝ)..s, 2 / (ux r * Uo W t r))).ne'
  have h2 := (Real.exp_pos (∫ r in (0 : ℝ)..s, 2 / (ux r) ^ 2)).ne'
  have h3 := hx.ne'
  field_simp

include hW hW0 hall hx hux in
theorem ii_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    IntervalIntegrable (fun r => 2 / (ux r) ^ 2) volume 0 s := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hs.1]
  exact (continuousOn_const.div (hux.1.pow 2) fun r hr =>
    (pow_pos (pos_on hW0 hx hux r hr) 2).ne').mono (Icc_subset_Icc_right hs.2)

include hW hW0 hall hx hux in
/-- **`Q` is nondecreasing.** -/
theorem QR_mono {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (hs' : s' ∈ Icc (0 : ℝ) t) (hss : s ≤ s') :
    Real.exp (-∫ r in (0 : ℝ)..s, 2 / (ux r) ^ 2) / (ux s - Uo W t s) ≤
      Real.exp (-∫ r in (0 : ℝ)..s', 2 / (ux r) ^ 2) / (ux s' - Uo W t s') := by
  rw [QR_eq hW hW0 hall hx hux hs, QR_eq hW hW0 hall hx hux hs']
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hx.le
  have hA := ii_sq hW hW0 hall hx hux hs'
  have hI := (gapR_eq hW hW0 hall hx hux hs').1
  have hA0 := ii_sq hW hW0 hall hx hux hs
  have hI0 := (gapR_eq hW hW0 hall hx hux hs).1
  have hAs : IntervalIntegrable (fun r => 2 / (ux r) ^ 2) volume s s' :=
    hA0.symm.trans hA
  have hIs : IntervalIntegrable (fun r => 2 / (ux r * Uo W t r)) volume s s' :=
    hI0.symm.trans hI
  rw [← integral_add_adjacent_intervals hI0 hIs, ← integral_add_adjacent_intervals hA0 hAs]
  have hsub : Ioc s s' ⊆ Icc (0 : ℝ) t := fun r hr => ⟨hs.1.trans hr.1.le, hr.2.trans hs'.2⟩
  have hsub0 : Ioc s s' ⊆ Ioc 0 s' := fun r hr => ⟨lt_of_le_of_lt hs.1 hr.1, hr.2⟩
  have hpos := (Uo_spec hW hW0 hall hs').2.1
  have hle : (∫ r in s..s', 2 / (ux r) ^ 2) ≤ ∫ r in s..s', 2 / (ux r * Uo W t r) := by
    rw [intervalIntegral.integral_of_le hss, intervalIntegral.integral_of_le hss]
    refine setIntegral_mono_on_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hss).1 hAs)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hss).1 hIs) measurableSet_Ioc ?_
    have hpos' : ∀ᵐ r ∂volume.restrict (Ioc s s'), 0 < Uo W t r :=
      ae_restrict_of_ae_restrict_of_subset hsub0 hpos
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hpos'] with r hr' hrs
    have hr := hr' hrs
    have hx' := pos_on hW0 hx hux r (hsub hrs)
    have hle' := Uo_le hW0 (hsub hrs) hx hux
    rw [sq]
    exact div_le_div_of_nonneg_left zero_le_two (mul_pos hx' hr)
      (mul_le_mul_of_nonneg_left hle' hx'.le)
  linarith

end Fixed

end IGBlueprint.Lib.N9_2Gap
