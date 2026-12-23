import IGBlueprint.Lib.N21_3FinLead
import IGBlueprint.Lib.SemimartExit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Node 21.3: Itô data of the leading coefficient from a cut -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

/-- The real time of the clock `u ≥ 0` from the cut `S`. -/
def pt (S u : ℝ) : ℝ := S + max u 0

theorem continuous_pt (S : ℝ) : Continuous (pt S) := by unfold pt; fun_prop

theorem pt_of_nonneg (S : ℝ) {u : ℝ} (hu : 0 ≤ u) : pt S u = S + u := by
  unfold pt; rw [max_eq_left hu]

section Mart

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
include hJ

/-- A process with centred increments, frozen at a horizon, is a martingale from the cut. -/
theorem mart_frozen {f : ℝ → PlanePair p → ℝ} {S : ℝ} {T : ℝ≥0}
    (hm : ∀ t, S ≤ t → Measurable[recFilt J p.ρ t] (f t)) {B : ℝ}
    (hb : ∀ t, S ≤ t → t ≤ S + T → ∀ x, |f t x| ≤ B)
    (h0 : ∀ s t, S ≤ s → s ≤ t → t ≤ S + T → ∀ A, MeasurableSet[recFilt J p.ρ s] A →
      ∫ x in A, (f t x - f s x) ∂J = 0) :
    Martingale (fun t : ℝ≥0 => f (S + min (t : ℝ) T)) (recFrom J p.ρ S) J := by
  have : IsProbabilityMeasure J := hJ.1
  have hmin : ∀ t : ℝ≥0, S ≤ S + min (t : ℝ) T := fun t =>
    le_add_of_nonneg_right (le_min t.2 T.2)
  have hle : ∀ t : ℝ≥0, S + min (t : ℝ) T ≤ S + t := fun t => by
    linarith [min_le_left (t : ℝ) T]
  have hmeas : ∀ t : ℝ≥0, Measurable (f (S + min (t : ℝ) T)) := fun t =>
    (hm _ (hmin t)).mono ((recFilt J p.ρ).le _) le_rfl
  have hint : ∀ t : ℝ≥0, Integrable (f (S + min (t : ℝ) T)) J := fun t =>
    integrable_bdd hJ (hmeas t) (hb _ (hmin t) (by linarith [min_le_right (t : ℝ) T]))
  refine ⟨fun t => ((hm _ (hmin t)).mono ((recFilt J p.ρ).mono (hle t)) le_rfl).stronglyMeasurable,
    fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((recFrom J p.ρ S).le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) (fun A hA _ => ?_)
    ((hm _ (hmin s)).mono ((recFilt J p.ρ).mono (hle s))
      le_rfl).stronglyMeasurable.aestronglyMeasurable).symm
  rcases le_total (s : ℝ) T with hsT | hsT
  · have hA' : MeasurableSet[recFilt J p.ρ (S + min (s : ℝ) T)] A := by
      rw [min_eq_left hsT]; exact hA
    have h := h0 (S + min (s : ℝ) T) (S + min (t : ℝ) T) (hmin s)
      (by linarith [min_le_min_right (T : ℝ) (NNReal.coe_le_coe.2 hst)])
      (by linarith [min_le_right (t : ℝ) T]) A hA'
    rw [integral_sub (hint t).integrableOn (hint s).integrableOn] at h
    linarith
  · rw [min_eq_right hsT, min_eq_right (hsT.trans (NNReal.coe_le_coe.2 hst))]

end Mart

/-- The martingale coordinates. -/
def Lv (p : Seed) (S t : ℝ) (e : PlaneRay) : Fin 3 → ℝ :=
  ![(lead p S t e).re, (lead p S t e).im, 0]

/-- The bracket direction. -/
def wv (v : ℝ) (e : PlaneRay) : Fin 3 → ℝ :=
  ![-(2 * Real.exp v * Real.sin (rU v e)), 2 * Real.exp v * Real.cos (rU v e), 0]

/-- The drift of the leading coordinates. -/
def dv (p : Seed) (v : ℝ) (e : PlaneRay) : Fin 3 → ℝ :=
  ![-(Kco p * (2 * (Real.exp v : ℂ) * cis (rU v e))).re,
    -(Kco p * (2 * (Real.exp v : ℂ) * cis (rU v e))).im, 1]

/-- The leading coordinates and the clock. -/
def Zv (p : Seed) (S t : ℝ) (e : PlaneRay) : Fin 3 → ℝ :=
  ![(2 * (Real.exp t : ℂ) * sg p t e).re, (2 * (Real.exp t : ℂ) * sg p t e).im, t - S]

theorem continuous_wv (i : Fin 3) (e : PlaneRay) : Continuous fun v => wv v e i := by
  have := continuous_rU e
  fin_cases i <;> simp [wv] <;> fun_prop

theorem continuous_dv (p : Seed) (i : Fin 3) (e : PlaneRay) : Continuous fun v => dv p v e i := by
  have h := continuous_const (y := Kco p) |>.mul (continuous_kInt e)
  fin_cases i
  · exact (Complex.continuous_re.comp h).neg
  · exact (Complex.continuous_im.comp h).neg
  · exact continuous_const

theorem continuous_Lv (p : Seed) (S : ℝ) (i : Fin 3) (e : PlaneRay) :
    Continuous fun v => Lv p S v e i := by
  have h := continuous_lead p S e
  fin_cases i
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h
  · exact continuous_const

theorem abs_wv_le {v T : ℝ} (hv : v ≤ T) (i : Fin 3) (e : PlaneRay) :
    |wv v e i| ≤ 2 * Real.exp T := by
  have h2 := Real.exp_le_exp.2 hv
  have h : ∀ c : ℝ, |c| ≤ 1 → |2 * Real.exp v * c| ≤ 2 * Real.exp T := fun c hc => by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos (Real.exp_pos v)]
    exact (mul_le_of_le_one_right (by positivity) hc).trans (by linarith)
  fin_cases i
  · show |-(2 * Real.exp v * Real.sin (rU v e))| ≤ _
    rw [abs_neg]; exact h _ (Real.abs_sin_le_one _)
  · exact h _ (Real.abs_cos_le_one _)
  · show |(0 : ℝ)| ≤ _
    rw [abs_zero]; positivity

theorem abs_dv_le (p : Seed) {v T : ℝ} (hv : v ≤ T) (i : Fin 3) (e : PlaneRay) :
    |dv p v e i| ≤ ‖Kco p‖ * (2 * Real.exp T) + 1 := by
  have h2 := Real.exp_le_exp.2 hv
  have h : ‖Kco p * (2 * (Real.exp v : ℂ) * cis (rU v e))‖ ≤ ‖Kco p‖ * (2 * Real.exp T) := by
    rw [norm_mul, norm_kInt_le]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have h0 : 0 ≤ ‖Kco p‖ * (2 * Real.exp T) := by positivity
  fin_cases i
  · show |-(Kco p * (2 * (Real.exp v : ℂ) * cis (rU v e))).re| ≤ _
    rw [abs_neg]; linarith [Complex.abs_re_le_norm (Kco p * (2 * (Real.exp v : ℂ) * cis (rU v e)))]
  · show |-(Kco p * (2 * (Real.exp v : ℂ) * cis (rU v e))).im| ≤ _
    rw [abs_neg]; linarith [Complex.abs_im_le_norm (Kco p * (2 * (Real.exp v : ℂ) * cis (rU v e)))]
  · show |(1 : ℝ)| ≤ _
    rw [abs_one]; linarith

theorem abs_Lv_le (p : Seed) {S t T : ℝ} (hSt : S ≤ t) (htT : t ≤ T) (i : Fin 3) (e : PlaneRay) :
    |Lv p S t e i| ≤ leadB p S T := by
  have h := norm_lead_le p hSt htT e
  fin_cases i
  · exact (Complex.abs_re_le_norm _).trans h
  · exact (Complex.abs_im_le_norm _).trans h
  · show |(0 : ℝ)| ≤ _
    rw [abs_zero]; exact (norm_nonneg _).trans h

/-- `Z = L + ∫ drift`. -/
theorem Zv_eq (p : Seed) (S t : ℝ) (e : PlaneRay) (i : Fin 3) :
    Zv p S t e i = Lv p S t e i + ∫ v in S..t, dv p v e i := by
  have h : Continuous fun v => Kco p * (2 * (Real.exp v : ℂ) * cis (rU v e)) :=
    continuous_const.mul (continuous_kInt e)
  have hI : Kco p * ∫ v in S..t, 2 * (Real.exp v : ℂ) * cis (rU v e) =
      ∫ v in S..t, Kco p * (2 * (Real.exp v : ℂ) * cis (rU v e)) :=
    (intervalIntegral.integral_const_mul _ _).symm
  have hr := Complex.reCLM.intervalIntegral_comp_comm (h.intervalIntegrable (μ := volume) S t)
  have him := Complex.imCLM.intervalIntegral_comp_comm (h.intervalIntegrable (μ := volume) S t)
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hr him
  fin_cases i
  · show (2 * (Real.exp t : ℂ) * sg p t e).re = (lead p S t e).re + ∫ v in S..t, -_
    rw [intervalIntegral.integral_neg, hr, lead, hI, Complex.add_re]; ring
  · show (2 * (Real.exp t : ℂ) * sg p t e).im = (lead p S t e).im + ∫ v in S..t, -_
    rw [intervalIntegral.integral_neg, him, lead, hI, Complex.add_im]; ring
  · show t - S = 0 + ∫ v in S..t, (1 : ℝ)
    simp

theorem integral_trunc_pt {g : ℝ → ℝ} (S : ℝ) (T t : ℝ≥0) :
    ∫ u in (0 : ℝ)..t, trunc T (fun v => g (pt S v)) u = ∫ v in S..(S + min (t : ℝ) T), g v := by
  have e : trunc T (fun v => g (pt S v)) = (Iic (T : ℝ)).indicator fun v => g (pt S v) := by
    funext u; unfold trunc
    by_cases hu : u ≤ T
    · rw [indicator_of_mem (mem_Iic.2 hu), ite_eq_left hu]
    · rw [indicator_of_notMem (by simpa using hu), ite_eq_right hu]
  have hm : (0 : ℝ) ≤ min (t : ℝ) T := le_min t.2 T.2
  rw [e, intervalIntegral.integral_of_le t.coe_nonneg, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, ← intervalIntegral.integral_of_le hm]
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := min (t : ℝ) T) g S
  rw [add_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hm] at hu
  simp only [pt_of_nonneg S hu.1]

theorem trunc_bound {β : ℝ → ℝ} {T : ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (h : ∀ u : ℝ, u ≤ T → |β u| ≤ B)
    (u : ℝ) : |trunc T β u| ≤ B := by
  unfold trunc; split_ifs with hu
  · exact h u hu
  · rwa [abs_zero]

theorem pt_le (S : ℝ) {T : ℝ≥0} {u : ℝ} (hu : u ≤ T) : pt S u ≤ S + T := by
  unfold pt; linarith [max_le hu T.2]

section Data

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
include hJ

theorem measurable_Lv {S t : ℝ} (hSt : S ≤ t) (i : Fin 3) :
    Measurable[recFilt J p.ρ t] fun x : PlanePair p => Lv p S t x.1 i := by
  have h := measurable_lead hJ hSt le_rfl
  fin_cases i
  · exact Complex.measurable_re.comp h
  · exact Complex.measurable_im.comp h
  · exact measurable_const

theorem measurable_Zv (S t : ℝ) (i : Fin 3) :
    Measurable[recFilt J p.ρ t] fun x : PlanePair p => Zv p S t x.1 i := by
  have h : Measurable[recFilt J p.ρ t] fun x : PlanePair p => 2 * (Real.exp t : ℂ) * sg p t x.1 :=
    measurable_const.mul (measurable_sg hJ le_rfl)
  fin_cases i
  · exact Complex.measurable_re.comp h
  · exact Complex.measurable_im.comp h
  · exact measurable_const

theorem measurable_wwInt {s t : ℝ} (hst : s ≤ t) (i j : Fin 3) :
    Measurable[recFilt J p.ρ t] fun x : PlanePair p => ∫ v in s..t, wv v x.1 i * wv v x.1 j := by
  have hr : ∀ w : ℝ, (cis w).re = Real.cos w ∧ (cis w).im = Real.sin w := fun w => by
    unfold cis; exact ⟨Complex.exp_ofReal_mul_I_re w, Complex.exp_ofReal_mul_I_im w⟩
  let g : ℝ × ℂ × ℝ → Fin 3 → ℝ := fun y =>
    ![-(2 * Real.exp y.1 * y.2.1.im), 2 * Real.exp y.1 * y.2.1.re, 0]
  have hg : ∀ i, Continuous fun y => g y i := fun i => by
    fin_cases i <;> simp [g] <;> fun_prop
  have h1 := measurable_timeInt hJ ((hg i).mul (hg j)) s t hst
  simpa only [g, hr, wv, Pi.mul_apply] using h1

/-- The products of the martingale coordinates have the brackets `∫ w w`. -/
theorem Lv_bracket {S s t : ℝ} (hSs : S ≤ s) (hst : s ≤ t) (i j : Fin 3) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) :
    ∫ x in A, (Lv p S t x.1 i * Lv p S t x.1 j - Lv p S s x.1 i * Lv p S s x.1 j -
      ∫ v in s..t, wv v x.1 i * wv v x.1 j) ∂J = 0 := by
  have h1 := (lead_moments hJ 1 0 hSs hst hA).2
  have h2 := (lead_moments hJ 0 1 hSs hst hA).2
  have h3 := (lead_moments hJ 1 1 hSs hst hA).2
  have hleD : ∀ α β : ℝ, Integrable (fun x : PlanePair p =>
      leadL p α β S t x.1 ^ 2 - leadL p α β S s x.1 ^ 2 - ∫ v in s..t, leadD α β v x.1) J := by
    intro α β
    have hSt := hSs.trans hst
    have hle := (recFilt J p.ρ).le t
    have m1 := (measurable_leadL hJ α β hSt le_rfl).mono hle le_rfl
    have m2 := (measurable_leadL hJ α β hSs hst).mono hle le_rfl
    have m3 := (measurable_leadD_int hJ α β hst).mono hle le_rfl
    refine integrable_bdd hJ (((m1.pow_const 2).sub (m2.pow_const 2)).sub m3)
      (B := ((|α| + |β|) * leadB p S t) ^ 2 + ((|α| + |β|) * leadB p S t) ^ 2 +
        (2 * Real.exp t * (|α| + |β|)) ^ 2 * |t - s|) fun x => ?_
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_leadL_le p α β hSt le_rfl x.1) 2
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_leadL_le p α β hSs hst x.1) 2
    · rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [uIoc_of_le hst] at hv
      exact abs_leadD_le α β hv.2 x.1
  have hci : ∀ (α β : ℝ) (e : PlaneRay), IntervalIntegrable (leadD α β · e) volume s t :=
    fun α β e => (continuous_leadD α β e).intervalIntegrable _ _
  have h12 : ∫ x in A, (Lv p S t x.1 0 * Lv p S t x.1 1 - Lv p S s x.1 0 * Lv p S s x.1 1 -
      ∫ v in s..t, wv v x.1 0 * wv v x.1 1) ∂J = 0 := by
    have e : ∀ x : PlanePair p, Lv p S t x.1 0 * Lv p S t x.1 1 - Lv p S s x.1 0 * Lv p S s x.1 1 -
        ∫ v in s..t, wv v x.1 0 * wv v x.1 1 = (1 / 2) *
          ((leadL p 1 1 S t x.1 ^ 2 - leadL p 1 1 S s x.1 ^ 2 - ∫ v in s..t, leadD 1 1 v x.1) -
          (leadL p 1 0 S t x.1 ^ 2 - leadL p 1 0 S s x.1 ^ 2 - ∫ v in s..t, leadD 1 0 v x.1) -
          (leadL p 0 1 S t x.1 ^ 2 - leadL p 0 1 S s x.1 ^ 2 - ∫ v in s..t, leadD 0 1 v x.1)) := by
      intro x
      have e1 : ∫ v in s..t, wv v x.1 0 * wv v x.1 1 = (1 / 2) * ((∫ v in s..t, leadD 1 1 v x.1) -
          (∫ v in s..t, leadD 1 0 v x.1) - ∫ v in s..t, leadD 0 1 v x.1) := by
        rw [← intervalIntegral.integral_sub (hci 1 1 _) (hci 1 0 _),
          ← intervalIntegral.integral_sub ((hci 1 1 _).sub (hci 1 0 _)) (hci 0 1 _),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ => ?_
        simp only [wv, leadD, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [e1]
      simp only [Lv, leadL, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [e]
    have i1 := integral_sub (μ := J.restrict A) ((hleD 1 1).sub (hleD 1 0)).integrableOn
      (hleD 0 1).integrableOn
    have i2 := integral_sub (μ := J.restrict A) (hleD 1 1).integrableOn (hleD 1 0).integrableOn
    simp only [Pi.sub_apply] at i1
    rw [integral_const_mul, i1, i2, h1, h2, h3]
    ring
  have h21 : ∫ x in A, (Lv p S t x.1 1 * Lv p S t x.1 0 - Lv p S s x.1 1 * Lv p S s x.1 0 -
      ∫ v in s..t, wv v x.1 1 * wv v x.1 0) ∂J = 0 := by
    rw [← h12]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [mul_comm]
  have hz : ∀ (r : ℝ) (e : PlaneRay), Lv p S r e 2 = 0 := fun _ _ => rfl
  have hw : ∀ (r : ℝ) (e : PlaneRay), wv r e 2 = 0 := fun _ _ => rfl
  fin_cases i <;> fin_cases j
  · rw [← h2]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show Lv p S t x.1 0 * Lv p S t x.1 0 - Lv p S s x.1 0 * Lv p S s x.1 0 -
      (∫ v in s..t, wv v x.1 0 * wv v x.1 0) = _
    simp only [Lv, wv, leadL, leadD, Matrix.cons_val_zero]
    congr 1
    · ring
    · exact intervalIntegral.integral_congr fun v _ => by ring
  · exact h12
  · simp [hz, hw]
  · exact h21
  · rw [← h1]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show Lv p S t x.1 1 * Lv p S t x.1 1 - Lv p S s x.1 1 * Lv p S s x.1 1 -
      (∫ v in s..t, wv v x.1 1 * wv v x.1 1) = _
    simp only [Lv, wv, leadL, leadD, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    · ring
    · exact intervalIntegral.integral_congr fun v _ => by ring
  · simp [hz, hw]
  · simp [hz, hw]
  · simp [hz, hw]
  · simp [hz, hw]

end Data

end IGBlueprint.Lib.N21_3Fin
