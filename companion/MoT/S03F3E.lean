import MoT.S03F3D
import MoT.S03F3B
import MoT.SrfLaws

/-!
# F3, part E: the two systems of angular functions

`Sys e v U K`: the functions `ang (e i)` are orthogonal on the arc `A` of `U`, and
`K = ∑ (v/n) e^{-n |x-x'|} e_i(y) e_i(y')`. Instances: `sys_plane`, `sys_half`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S03F3
open S03F1

/-! ## The logarithm as a series -/

/-- `-log |1 - ρ e^{iδ}|`. -/
def lser (ρ δ : ℝ) : ℝ := -Real.log ‖1 - (ρ : ℂ) * Complex.exp (δ * Complex.I)‖

theorem hasSum_lser {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (δ : ℝ) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) * ρ ^ (n + 1) * Real.cos (((n : ℝ) + 1) * δ)) (lser ρ δ) := by
  have hn : ‖(ρ : ℂ) * Complex.exp (δ * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have h := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log' hn)
  have e : Complex.reCLM (-Complex.log (1 - (ρ : ℂ) * Complex.exp (δ * Complex.I))) = lser ρ δ := by
    simp [lser, Complex.log_re]
  rw [e] at h
  refine h.congr_fun fun n => ?_
  have e2 : ((ρ : ℂ) * Complex.exp (δ * Complex.I)) ^ (n + 1) / ((n : ℂ) + 1) =
      ((1 / ((n : ℝ) + 1) * ρ ^ (n + 1) : ℝ) : ℂ) * Complex.exp (((((n : ℝ) + 1) * δ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    rw [show ((n : ℂ) + 1) * (δ * Complex.I) = ((n : ℂ) + 1) * δ * Complex.I by ring]
    ring
  show _ = (((ρ : ℂ) * Complex.exp (δ * Complex.I)) ^ (n + 1) / ((n : ℂ) + 1)).re
  rw [e2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem lser_neg (ρ δ : ℝ) : lser ρ (-δ) = lser ρ δ := by
  unfold lser
  have : (1 : ℂ) - ρ * Complex.exp ((-δ : ℝ) * Complex.I) = star (1 - (ρ : ℂ) * Complex.exp (δ * Complex.I)) := by
    simp [← Complex.exp_conj]
  rw [this, norm_star]

theorem polar_eq (z : ℂ) : z = ‖z‖ * Complex.exp (z.arg * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm

theorem latC_symm (z w : ℂ) : latC z w = latC w z := by
  unfold latC; rw [norm_sub_rev, max_comm]

theorem latC_lser_aux {z w : ℂ} (hw : w ≠ 0) (h : ‖w‖ < ‖z‖) :
    latC z w = lser (Real.exp (-|Real.log ‖z‖ - Real.log ‖w‖|)) (z.arg - w.arg) := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hz' : 0 < ‖z‖ := hw'.trans h
  have hz : z ≠ 0 := norm_pos_iff.1 hz'
  have hl : 0 < Real.log ‖z‖ - Real.log ‖w‖ := sub_pos.2 (Real.log_lt_log hw' h)
  have hρ : Real.exp (-|Real.log ‖z‖ - Real.log ‖w‖|) = ‖w‖ / ‖z‖ := by
    rw [abs_of_pos hl, neg_sub, Real.exp_sub, Real.exp_log hw', Real.exp_log hz']
  rw [← neg_sub w.arg, lser_neg, hρ]
  unfold lser latC
  have e : (1 : ℂ) - ((‖w‖ / ‖z‖ : ℝ) : ℂ) * Complex.exp ((w.arg - z.arg : ℝ) * Complex.I) = (z - w) / z := by
    have hzc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz'.ne'
    have q : w / z = ((‖w‖ / ‖z‖ : ℝ) : ℂ) * Complex.exp ((w.arg - z.arg : ℝ) * Complex.I) := by
      conv_lhs => rw [polar_eq w, polar_eq z]
      push_cast
      rw [sub_mul, Complex.exp_sub]
      field_simp
    rw [← q, sub_div, div_self hz]
  rw [e, norm_div, Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h' => by rw [h'] at h; exact lt_irrefl _ h)) hz'.ne',
    max_eq_left h.le]
  ring

theorem latC_lser {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : ‖z‖ ≠ ‖w‖) :
    latC z w = lser (Real.exp (-|Real.log ‖z‖ - Real.log ‖w‖|)) (z.arg - w.arg) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [latC_symm, latC_lser_aux hz h, abs_sub_comm, ← lser_neg, neg_sub]
  · exact latC_lser_aux hw h

theorem latH_eq_latC {z w : ℂ} : latH z w = latC z w + latC z (star w) := by
  unfold latH latC; rw [norm_star]; ring

theorem latH_lser {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (h : ‖z‖ ≠ ‖w‖) :
    latH z w = lser (Real.exp (-|Real.log ‖z‖ - Real.log ‖w‖|)) (z.arg - w.arg) +
      lser (Real.exp (-|Real.log ‖z‖ - Real.log ‖w‖|)) (z.arg + w.arg) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have ha : (star w).arg = -w.arg := by
    have := Complex.arg_conj w
    rw [ite_eq_right] at this
    · exact this
    · intro h'; rw [Complex.arg_eq_pi_iff] at h'; exact hw.ne' h'.2
  rw [latH_eq_latC, latC_lser hz0 hw0 h, latC_lser hz0 (star_ne_zero.2 hw0) (by rwa [norm_star]), norm_star, ha,
    sub_neg_eq_add]

theorem lrho {s t : ℝ} (h : s ≠ t) : Real.exp (-|s - t|) < 1 := by
  rw [Real.exp_lt_one_iff]; exact neg_neg_of_pos (abs_pos.2 (sub_ne_zero.2 h))

theorem covO_eq (v : ℝ) (n : ℕ) (s t : ℝ) :
    covO v (n + 1) s t = v * (1 / ((n : ℝ) + 1) * Real.exp (-|s - t|) ^ (n + 1)) := by
  unfold covO
  rw [← Real.exp_nat_mul]; push_cast
  rw [mul_neg]; ring

theorem cos_ser {s t : ℝ} (h : s ≠ t) (v y y' : ℝ) :
    HasSum (fun n : ℕ => covO v (n + 1) s t * ang (n, true) y * ang (n, true) y')
      (v / 2 * (lser (Real.exp (-|s - t|)) (y - y') + lser (Real.exp (-|s - t|)) (y + y'))) := by
  refine (((hasSum_lser (Real.exp_pos _).le (lrho h) (y - y')).add
    (hasSum_lser (Real.exp_pos _).le (lrho h) (y + y'))).mul_left (v / 2)).congr_fun fun n => ?_
  have := Real.two_mul_cos_mul_cos (((n : ℝ) + 1) * y) (((n : ℝ) + 1) * y')
  rw [covO_eq]
  simp only [ang, ite_true]
  rw [mul_sub ((n : ℝ) + 1) y y', mul_add ((n : ℝ) + 1) y y']
  linear_combination (v / 2 * (1 / ((n : ℝ) + 1) * Real.exp (-|s - t|) ^ (n + 1))) * this

theorem sin_ser {s t : ℝ} (h : s ≠ t) (v y y' : ℝ) :
    HasSum (fun n : ℕ => covO v (n + 1) s t * ang (n, false) y * ang (n, false) y')
      (v / 2 * (lser (Real.exp (-|s - t|)) (y - y') - lser (Real.exp (-|s - t|)) (y + y'))) := by
  refine (((hasSum_lser (Real.exp_pos _).le (lrho h) (y - y')).sub
    (hasSum_lser (Real.exp_pos _).le (lrho h) (y + y'))).mul_left (v / 2)).congr_fun fun n => ?_
  have := Real.two_mul_sin_mul_sin (((n : ℝ) + 1) * y) (((n : ℝ) + 1) * y')
  rw [covO_eq]
  simp only [ang, Bool.false_eq_true, ite_false]
  rw [mul_sub ((n : ℝ) + 1) y y', mul_add ((n : ℝ) + 1) y y']
  linear_combination (v / 2 * (1 / ((n : ℝ) + 1) * Real.exp (-|s - t|) ^ (n + 1))) * this

theorem hasSum_bool {f : ℕ × Bool → ℝ} {A B : ℝ} (hA : HasSum (fun n => f (n, true)) A)
    (hB : HasSum (fun n => f (n, false)) B) : HasSum f (A + B) := by
  have i1 : Function.Injective fun n : ℕ => (n, true) := fun a b h => (Prod.mk.inj h).1
  have i2 : Function.Injective fun n : ℕ => (n, false) := fun a b h => (Prod.mk.inj h).1
  have h1 : HasSum (fun i : ℕ × Bool => if i.2 then f i else 0) A := by
    refine (i1.hasSum_iff ?_).1 (by simpa [Function.comp_def] using hA)
    rintro ⟨n, b⟩ hb; cases b
    · simp
    · exact absurd ⟨n, rfl⟩ hb
  have h2 : HasSum (fun i : ℕ × Bool => if i.2 then 0 else f i) B := by
    refine (i2.hasSum_iff ?_).1 (by simpa [Function.comp_def] using hB)
    rintro ⟨n, b⟩ hb; cases b
    · exact absurd ⟨n, rfl⟩ hb
    · simp
  refine (h1.add h2).congr_fun fun i => ?_
  split_ifs <;> simp

/-! ## Integrals of products -/

theorem icos (a b : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ∫ y in a..b, Real.cos (k * y) = (Real.sin (k * b) - Real.sin (k * a)) / k := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Real.sin (k * y) / k)]
  · ring
  · intro y _
    have hl : HasDerivAt (fun y : ℝ => k * y) k y := by simpa using (hasDerivAt_id y).const_mul k
    exact (hl.sin.div_const k).congr_deriv (by field_simp)
  · exact (by fun_prop : Continuous fun y : ℝ => Real.cos (k * y)).intervalIntegrable _ _

theorem isin (k : ℝ) : ∫ y in (-π)..π, Real.sin (k * y) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -π) (b := π) fun y => Real.sin (k * y)
  simp only [mul_neg, Real.sin_neg, neg_neg, intervalIntegral.integral_neg] at h
  linarith

theorem icos_int {k : ℤ} (hk : k ≠ 0) : ∫ y in (0 : ℝ)..π, Real.cos (k * y) = 0 := by
  rw [icos _ _ (by exact_mod_cast hk), Real.sin_int_mul_pi]; simp

theorem icos_int' {k : ℤ} (hk : k ≠ 0) : ∫ y in (-π)..π, Real.cos (k * y) = 0 := by
  rw [icos _ _ (by exact_mod_cast hk), mul_neg, Real.sin_neg, Real.sin_int_mul_pi]; simp

theorem int_ccc (a b : ℝ) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    ∫ y in a..b, (1 / 2 : ℝ) * (f y + g y) = 1 / 2 * ((∫ y in a..b, f y) + ∫ y in a..b, g y) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]

theorem cos_cos_eq (n m : ℕ) : (fun y : ℝ => ang (n, true) y * ang (m, true) y) =
    fun y => (1 / 2 : ℝ) * (Real.cos (((n : ℤ) - m : ℤ) * y) + Real.cos (((n : ℤ) + m + 2 : ℤ) * y)) := by
  funext y
  have := Real.two_mul_cos_mul_cos (((n : ℝ) + 1) * y) (((m : ℝ) + 1) * y)
  simp only [ang, ite_true]; push_cast
  rw [show ((n : ℝ) - m) * y = ((n : ℝ) + 1) * y - ((m : ℝ) + 1) * y by ring,
    show ((n : ℝ) + m + 2) * y = ((n : ℝ) + 1) * y + ((m : ℝ) + 1) * y by ring]
  linarith

theorem sin_sin_eq (n m : ℕ) : (fun y : ℝ => ang (n, false) y * ang (m, false) y) =
    fun y => (1 / 2 : ℝ) * (Real.cos (((n : ℤ) - m : ℤ) * y) + -Real.cos (((n : ℤ) + m + 2 : ℤ) * y)) := by
  funext y
  have := Real.two_mul_sin_mul_sin (((n : ℝ) + 1) * y) (((m : ℝ) + 1) * y)
  simp only [ang, Bool.false_eq_true, ite_false]; push_cast
  rw [show ((n : ℝ) - m) * y = ((n : ℝ) + 1) * y - ((m : ℝ) + 1) * y by ring,
    show ((n : ℝ) + m + 2) * y = ((n : ℝ) + 1) * y + ((m : ℝ) + 1) * y by ring]
  linarith

theorem sin_cos_eq (n m : ℕ) : (fun y : ℝ => ang (n, false) y * ang (m, true) y) =
    fun y => (1 / 2 : ℝ) * (Real.sin (((n : ℝ) - m) * y) + Real.sin (((n : ℝ) + m + 2) * y)) := by
  funext y
  have := Real.two_mul_sin_mul_cos (((n : ℝ) + 1) * y) (((m : ℝ) + 1) * y)
  simp only [ang, Bool.false_eq_true, ite_false, ite_true]
  rw [show ((n : ℝ) - m) * y = ((n : ℝ) + 1) * y - ((m : ℝ) + 1) * y by ring,
    show ((n : ℝ) + m + 2) * y = ((n : ℝ) + 1) * y + ((m : ℝ) + 1) * y by ring]
  linarith

theorem two_ne (n m : ℕ) : (n : ℤ) + m + 2 ≠ 0 := by positivity

theorem orth_half (n m : ℕ) : ∫ y in (0 : ℝ)..π, ang (n, true) y * ang (m, true) y = if n = m then π / 2 else 0 := by
  rw [cos_cos_eq, int_ccc _ _ _ _ (by fun_prop) (by fun_prop), icos_int (two_ne n m)]
  split_ifs with h
  · subst h; simp; ring
  · rw [icos_int (sub_ne_zero.2 (by exact_mod_cast h))]; simp

theorem orth_plane (i j : ℕ × Bool) : ∫ y in (-π)..π, ang i y * ang j y = if i = j then π else 0 := by
  obtain ⟨n, b⟩ := i
  obtain ⟨m, c⟩ := j
  have cc : ∀ s : ℝ, 1 / 2 * ((∫ y in (-π)..π, Real.cos (((n : ℤ) - m : ℤ) * y)) + s * 0) = if n = m then π else 0 := by
    intro s
    split_ifs with h
    · subst h; simp; ring
    · rw [icos_int' (sub_ne_zero.2 (by exact_mod_cast h))]; simp
  cases b <;> cases c
  · rw [sin_sin_eq, int_ccc _ _ _ _ (by fun_prop) (by fun_prop), intervalIntegral.integral_neg, icos_int' (two_ne n m)]
    simpa using cc 1
  · rw [sin_cos_eq, int_ccc _ _ _ _ (by fun_prop) (by fun_prop), isin, isin]; simp
  · have : (fun y => ang (n, true) y * ang (m, false) y) = fun y => ang (m, false) y * ang (n, true) y := by
      funext y; ring
    rw [this, sin_cos_eq, int_ccc _ _ _ _ (by fun_prop) (by fun_prop), isin, isin]; simp
  · rw [cos_cos_eq, int_ccc _ _ _ _ (by fun_prop) (by fun_prop), icos_int' (two_ne n m)]
    simpa using cc 1

/-! ## Systems -/

/-- See the head of the file. `χ k` are cutoffs which increase to the indicator of `U`. -/
structure Sys {ι : Type} (e : ι → ℕ × Bool) (v : ℝ) (U : Window) (K : ℂ → ℂ → ℝ) : Prop where
  inj : Function.Injective e
  pos : 0 < v
  meas : Measurable fun p : ℂ × ℂ => K p.1 p.2
  ser : ∀ z ∈ points U, ∀ w ∈ points U, z ≠ 0 → w ≠ 0 → ‖z‖ ≠ ‖w‖ →
    HasSum (fun i => covO v ((e i).1 + 1) (Real.log ‖z‖) (Real.log ‖w‖) * ang (e i) z.arg * ang (e i) w.arg) (K z w)
  arc : ∃ (A : Set ℝ) (κ : ℝ), MeasurableSet A ∧ A ⊆ Ioo (-π) π ∧ volume A ≠ 0 ∧ 0 < κ ∧
    (∀ r y, 0 < r → y ∈ Ioo (-π) π → (pt r y ∈ points U ↔ y ∈ A)) ∧
    (∀ i j, ∫ y in A, ang (e i) y * ang (e j) y = if i = j then κ else 0) ∧ ∀ i, ∫ y in A, ang (e i) y = 0
  cut : ∃ χ : ℕ → ℂ → ℝ, (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k z, |χ k z| ≤ 1) ∧
    (∀ k, ∃ F ⊆ points U, IsClosed F ∧ ∀ z ∉ F, χ k z = 0) ∧
    ∀ z, z ∈ points U → Tendsto (fun k => χ k z) atTop (𝓝 1)

theorem measurable_latC : Measurable fun p : ℂ × ℂ => latC p.1 p.2 := by
  unfold latC
  exact (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).neg.add
    (Real.measurable_log.comp (measurable_fst.norm.max measurable_snd.norm))

theorem sys_plane : Sys (fun i : ℕ × Bool => i) 1 ⊤ latC where
  inj := Function.injective_id
  pos := one_pos
  meas := measurable_latC
  ser z _ w _ hz hw h := by
    have hl : Real.log ‖z‖ ≠ Real.log ‖w‖ := fun h' =>
      h (Real.log_injOn_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw) h')
    have := hasSum_bool (f := fun i : ℕ × Bool =>
      covO 1 (i.1 + 1) (Real.log ‖z‖) (Real.log ‖w‖) * ang i z.arg * ang i w.arg)
      (cos_ser hl 1 z.arg w.arg) (sin_ser hl 1 z.arg w.arg)
    rw [latC_lser hz hw h]
    convert this using 1; ring
  arc := by
    have hp := Real.pi_pos
    refine ⟨Ioo (-π) π, π, measurableSet_Ioo, subset_rfl, ?_, hp, fun r y _ hy => ⟨fun _ => hy, fun _ => trivial⟩, ?_, ?_⟩
    · rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    · exact fun i j => ((int_ang _).trans (orth_plane i j)).trans (by congr)
    · intro i
      refine (int_ang _).trans ?_
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDeriv_ang1 i y)
        ((continuous_ang i).intervalIntegrable _ _), ang1_per, sub_self]
  cut := ⟨fun _ _ => 1, fun _ => contDiff_const, fun _ _ => by simp,
    fun _ => ⟨univ, fun _ _ => trivial, isClosed_univ, fun z hz => absurd (mem_univ z) hz⟩, fun _ _ => tendsto_const_nhds⟩

theorem sys_half : Sys (fun n : ℕ => (n, true)) 2 hWin latH where
  inj := fun a b h => (Prod.mk.inj h).1
  pos := two_pos
  meas := by
    have : (fun p : ℂ × ℂ => latH p.1 p.2) = fun p => latC p.1 p.2 + latC p.1 (star p.2) := by
      funext p; exact latH_eq_latC
    rw [this]
    have h2 : Measurable fun p : ℂ × ℂ => (p.1, star p.2) :=
      (continuous_fst.prodMk (continuous_star.comp continuous_snd)).measurable
    exact measurable_latC.add (measurable_latC.comp h2)
  ser z hz w hw hz0 hw0 h := by
    have hl : Real.log ‖z‖ ≠ Real.log ‖w‖ := fun h' =>
      h (Real.log_injOn_pos (norm_pos_iff.2 hz0) (norm_pos_iff.2 hw0) h')
    rw [latH_lser hz hw h]
    convert cos_ser hl 2 z.arg w.arg using 1; ring
  arc := by
    have hp := Real.pi_pos
    have io : ∀ f : ℝ → ℝ, ∫ y in Ioo 0 π, f y = ∫ y in (0 : ℝ)..π, f y := fun f => by
      rw [intervalIntegral.integral_of_le hp.le, integral_Ioc_eq_integral_Ioo]
    refine ⟨Ioo 0 π, π / 2, measurableSet_Ioo, fun y hy => ⟨by linarith [hy.1], hy.2⟩, ?_, by positivity, ?_, ?_, ?_⟩
    · rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    · intro r y hr hy
      have e : (pt r y).im = r * Real.sin y := by simp [pt, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
      show 0 < (pt r y).im ↔ _
      rw [e]
      constructor
      · intro h
        refine ⟨?_, hy.2⟩
        by_contra h'
        have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h') hy.1.le
        nlinarith
      · exact fun h => mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)
    · intro i j
      rw [io, orth_half]
      by_cases h : i = j <;> simp [h]
    · intro n
      rw [io]
      have : (fun y : ℝ => ang (n, true) y) = fun y => Real.cos (((n : ℤ) + 1 : ℤ) * y) := by
        funext y; simp [ang]
      rw [this, icos_int (by positivity)]
  cut := by
    refine ⟨fun k z => Real.smoothTransition ((k : ℝ) * z.im - 1), fun k => ?_, fun k z => ?_, fun k => ?_, fun z hz => ?_⟩
    · exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const)
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    · refine ⟨{z | 1 ≤ (k : ℝ) * z.im}, fun z hz => ?_, isClosed_le continuous_const
        (continuous_const.mul Complex.continuous_im), fun z hz => ?_⟩
      · show 0 < z.im
        by_contra h
        have : (k : ℝ) * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (not_lt.1 h)
        have hz' : 1 ≤ (k : ℝ) * z.im := hz
        linarith
      · have hz' : ¬ 1 ≤ (k : ℝ) * z.im := hz
        exact Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hz'])
    · have hz' : 0 < z.im := hz
      obtain ⟨N, hN⟩ := exists_nat_ge (2 / z.im)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have : 2 ≤ (k : ℝ) * z.im := by
        rw [← div_le_iff₀ hz']; exact hN.trans (by exact_mod_cast hk)
      exact (Real.smoothTransition.one_of_one_le (by linarith)).symm

end MoT.S03F3
