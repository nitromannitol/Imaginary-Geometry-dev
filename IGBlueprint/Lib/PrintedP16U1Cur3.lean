import IGBlueprint.Lib.PrintedP16U1Cur2

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Real

/-! # The separator chain at a curve filtration, part 3

The declarations of the chain up to `ae_inv_hs` which name the record Markov property, restated
for `CurveMarkov`. The proofs are those of the library. -/

namespace IGBlueprint.Lib.N21_3U

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 QuantumZipper.CA.Koebe
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
theorem measurable_leadL (α β : ℝ) {S t T : ℝ} (hSt : S ≤ t) (htT : t ≤ T) :
    Measurable[curFilt p J T] fun x : PlanePair p => leadL p α β S t x.1 := by
  have h := measurable_lead hJ hSt htT
  exact (measurable_const.mul (Complex.measurable_im.comp h)).add
    (measurable_const.mul (Complex.measurable_re.comp h))
end

section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 QuantumZipper.CA.Koebe
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
theorem measurable_leadD_int (α β : ℝ) {s t : ℝ} (hst : s ≤ t) :
    Measurable[curFilt p J t] fun x : PlanePair p => ∫ v in s..t, leadD α β v x.1 := by
  have hc : Continuous fun y : ℝ × ℂ × ℝ =>
      (2 * Real.exp y.1 * (α * y.2.1.re - β * y.2.1.im)) ^ 2 := by fun_prop
  have h1 := measurable_timeInt hJ hc s t hst
  have hr : ∀ w : ℝ, (cis w).re = Real.cos w ∧ (cis w).im = Real.sin w := fun w => by
    unfold cis; exact ⟨Complex.exp_ofReal_mul_I_re w, Complex.exp_ofReal_mul_I_im w⟩
  simpa only [hr, leadD] using h1
end

section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 QuantumZipper.CA.Koebe
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
/-- **The first two moments of `lead` between two cuts.** -/
theorem lead_moments (α β : ℝ) {S s t : ℝ} (hSs : S ≤ s) (hst : s ≤ t) {A : Set (PlanePair p)}
    (hA : MeasurableSet[curFilt p J s] A) :
    ∫ x in A, (leadL p α β S t x.1 - leadL p α β S s x.1) ∂J = 0 ∧
      ∫ x in A, (leadL p α β S t x.1 ^ 2 - leadL p α β S s x.1 ^ 2 -
        ∫ v in s..t, leadD α β v x.1) ∂J = 0 := by
  obtain ⟨ψ, δ, hψ0, hψ1, hδ0, hδ, hsupp, hrad⟩ := exists_annulus_test t
  have hψc : Continuous ψ := ψ.contDiff.continuous
  set c : ℝ := ∫ z, ψ z * ‖z‖ ^ 2 with hcdef
  have hc : 0 < c := by
    obtain ⟨z0, hz0⟩ : ∃ z0, ψ z0 ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hψ1
    have hz0' : z0 ≠ 0 := ψ.tsupport_subset (subset_tsupport _ hz0)
    exact (hψc.mul (continuous_norm.pow 2)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (ψ.hasCompactSupport.mul_right) (fun z => mul_nonneg (hψ0 z) (by positivity)) (x := z0)
      (mul_ne_zero hz0 (pow_ne_zero 2 (norm_ne_zero_iff.2 hz0')))
  let bR : LQGMetric.TestOn puncPlane := ⟨fun z => ψ z * z.re,
    ψ.contDiff.mul Complex.reCLM.contDiff, ψ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans ψ.tsupport_subset⟩
  let bI : LQGMetric.TestOn puncPlane := ⟨fun z => ψ z * z.im,
    ψ.contDiff.mul Complex.imCLM.contDiff, ψ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans ψ.tsupport_subset⟩
  have hSt := hSs.trans hst
  have hle := (curFilt p J).le
  set C := max ((|α| + |β|) * leadB p S t * (c / 2))
    ((2 * Real.exp t * (|α| + |β|)) ^ 2 * |t - s| * (c / 2) ^ 2) with hC
  have hc2 : 0 ≤ c / 2 := by positivity
  have hi : ∀ x : PlanePair p, |∫ v in s..t, leadD α β v x.1| ≤
      (2 * Real.exp t * (|α| + |β|)) ^ 2 * |t - s| := fun x => by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [uIoc_of_le hst] at hv
    exact abs_leadD_le α β hv.2 x.1
  have key := moments_of_char hJ (φ := planeTest (linTest bR bI α β))
    (mass_linTest hrad (fun z => rfl) (fun z => rfl) α β) (m := modeLin p ψ α β)
    (V := fun u x => planeVar x.1 u (linTest bR bI α β)) hst
    (fun ξ u hu => condExp_char_lin hJ hδ0 hδ hψc hsupp hrad (fun z => rfl) (fun z => rfl)
      α β ξ hu)
    (Ps := fun x => leadL p α β S s x.1 * (c / 2)) (Pt := fun x => leadL p α β S t x.1 * (c / 2))
    (D := fun x => (∫ v in s..t, leadD α β v x.1) * (c / 2) ^ 2) (B := C)
    ((measurable_leadL hJ α β hSs le_rfl).mul_const _)
    (((measurable_leadL hJ α β hSt le_rfl).mono (hle _) le_rfl).mul_const _)
    (((measurable_leadD_int hJ α β hst).mono (hle _) le_rfl).mul_const _)
    (fun x => by
      rw [abs_mul, abs_of_nonneg hc2]
      exact (mul_le_mul_of_nonneg_right (abs_leadL_le p α β hSs hst x.1) hc2).trans
        (le_max_left _ _))
    (fun x => by
      rw [abs_mul, abs_of_nonneg hc2]
      exact (mul_le_mul_of_nonneg_right (abs_leadL_le p α β hSt le_rfl x.1) hc2).trans
        (le_max_left _ _))
    (fun x => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (c / 2))]
      exact (mul_le_mul_of_nonneg_right (hi x) (sq_nonneg _)).trans (le_max_right _ _))
    (by filter_upwards [hJ.2.2.1] with x he using modeLin_sub he ψ α β S hst)
    (by
      filter_upwards [hJ.2.2.1] with x he
      have h := planeVar_sub_lin he hst le_rfl hδ0 hδ hψc hsupp hrad (bRe := bR) (bIm := bI)
        (fun z => rfl) (fun z => rfl) α β
      show planeVar x.1 s _ - planeVar x.1 t _ = _
      rw [h, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [leadD, rU_eq (goodRay_of_admissible he), ← hcdef]
      ring) hA
  have hc0 : c / 2 ≠ 0 := by positivity
  constructor
  · have h := key.1
    simp_rw [← sub_mul] at h
    rw [integral_mul_const] at h
    exact (mul_eq_zero.1 h).resolve_right hc0
  · have h := key.2
    simp_rw [mul_pow, ← sub_mul] at h
    rw [integral_mul_const] at h
    exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero 2 hc0)
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
/-- A process with centred increments, frozen at a horizon, is a martingale from the cut. -/
theorem mart_frozen {f : ℝ → PlanePair p → ℝ} {S : ℝ} {T : ℝ≥0}
    (hm : ∀ t, S ≤ t → Measurable[curFilt p J t] (f t)) {B : ℝ}
    (hb : ∀ t, S ≤ t → t ≤ S + T → ∀ x, |f t x| ≤ B)
    (h0 : ∀ s t, S ≤ s → s ≤ t → t ≤ S + T → ∀ A, MeasurableSet[curFilt p J s] A →
      ∫ x in A, (f t x - f s x) ∂J = 0) :
    Martingale (fun t : ℝ≥0 => f (S + min (t : ℝ) T)) (curFrom p J S) J := by
  have : IsProbabilityMeasure J := hJ.1
  have hmin : ∀ t : ℝ≥0, S ≤ S + min (t : ℝ) T := fun t =>
    le_add_of_nonneg_right (le_min t.2 T.2)
  have hle : ∀ t : ℝ≥0, S + min (t : ℝ) T ≤ S + t := fun t => by
    linarith [min_le_left (t : ℝ) T]
  have hmeas : ∀ t : ℝ≥0, Measurable (f (S + min (t : ℝ) T)) := fun t =>
    (hm _ (hmin t)).mono ((curFilt p J).le _) le_rfl
  have hint : ∀ t : ℝ≥0, Integrable (f (S + min (t : ℝ) T)) J := fun t =>
    integrable_bdd hJ (hmeas t) (hb _ (hmin t) (by linarith [min_le_right (t : ℝ) T]))
  refine ⟨fun t => ((hm _ (hmin t)).mono ((curFilt p J).mono (hle t)) le_rfl).stronglyMeasurable,
    fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((curFrom p J S).le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) (fun A hA _ => ?_)
    ((hm _ (hmin s)).mono ((curFilt p J).mono (hle s))
      le_rfl).stronglyMeasurable.aestronglyMeasurable).symm
  rcases le_total (s : ℝ) T with hsT | hsT
  · have hA' : MeasurableSet[curFilt p J (S + min (s : ℝ) T)] A := by
      rw [min_eq_left hsT]; exact hA
    have h := h0 (S + min (s : ℝ) T) (S + min (t : ℝ) T) (hmin s)
      (by linarith [min_le_min_right (T : ℝ) (NNReal.coe_le_coe.2 hst)])
      (by linarith [min_le_right (t : ℝ) T]) A hA'
    rw [integral_sub (hint t).integrableOn (hint s).integrableOn] at h
    linarith
  · rw [min_eq_right hsT, min_eq_right (hsT.trans (NNReal.coe_le_coe.2 hst))]
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
theorem measurable_Lv {S t : ℝ} (hSt : S ≤ t) (i : Fin 3) :
    Measurable[curFilt p J t] fun x : PlanePair p => Lv p S t x.1 i := by
  have h := measurable_lead hJ hSt le_rfl
  fin_cases i
  · exact Complex.measurable_re.comp h
  · exact Complex.measurable_im.comp h
  · exact measurable_const
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
theorem measurable_Zv (S t : ℝ) (i : Fin 3) :
    Measurable[curFilt p J t] fun x : PlanePair p => Zv p S t x.1 i := by
  have h : Measurable[curFilt p J t] fun x : PlanePair p => 2 * (Real.exp t : ℂ) * sg p t x.1 :=
    measurable_const.mul (measurable_sg hJ le_rfl)
  fin_cases i
  · exact Complex.measurable_re.comp h
  · exact Complex.measurable_im.comp h
  · exact measurable_const
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
theorem measurable_wwInt {s t : ℝ} (hst : s ≤ t) (i j : Fin 3) :
    Measurable[curFilt p J t] fun x : PlanePair p => ∫ v in s..t, wv v x.1 i * wv v x.1 j := by
  have hr : ∀ w : ℝ, (cis w).re = Real.cos w ∧ (cis w).im = Real.sin w := fun w => by
    unfold cis; exact ⟨Complex.exp_ofReal_mul_I_re w, Complex.exp_ofReal_mul_I_im w⟩
  let g : ℝ × ℂ × ℝ → Fin 3 → ℝ := fun y =>
    ![-(2 * Real.exp y.1 * y.2.1.im), 2 * Real.exp y.1 * y.2.1.re, 0]
  have hg : ∀ i, Continuous fun y => g y i := fun i => by
    fin_cases i <;> simp [g] <;> fun_prop
  have h1 := measurable_timeInt hJ ((hg i).mul (hg j)) s t hst
  simpa only [g, hr, wv, Pi.mul_apply] using h1
end

end IGBlueprint.Lib.N21_3U
