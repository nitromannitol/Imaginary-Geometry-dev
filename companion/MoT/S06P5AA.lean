import Mathlib

/-!
# P5a, part A: successive conditioning (text §6.2, `09-marks.tex` lines 168 to 176), without stopping times

`T 0 ⊇ T 1 ⊇ …` are the events that the trials occur, `F n` is what is known at the `n`-th trial, `I n` the event that its band is large.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace MoT.S06P5A

variable {Ω : Type}

/-- The weight `2^{-I}` of an event. -/
def wt (I : Set Ω) (ω : Ω) : ℝ≥0∞ := if ω ∈ I then 2⁻¹ else 1

theorem measurable_wt {m : MeasurableSpace Ω} {I : Set Ω} (hI : MeasurableSet[m] I) : Measurable[m] (wt I) :=
  Measurable.ite hI measurable_const measurable_const

theorem measurable_wts {m : MeasurableSpace Ω} (n : ℕ) {I : ℕ → Set Ω} (hI : ∀ k < n, MeasurableSet[m] (I k)) :
    Measurable[m] fun ω => ∏ k ∈ Finset.range n, wt (I k) ω :=
  Finset.measurable_fun_prod _ fun k hk => measurable_wt (hI k (Finset.mem_range.1 hk))

/-- One step: an event of conditional probability at least `1/2` gives the factor `3/4`. -/
theorem step {F : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hF : F ≤ mΩ) {T I : Set Ω} (hT : MeasurableSet T) (hI : MeasurableSet I)
    (h : ∀ A, MeasurableSet[F] A → P (A ∩ T) ≤ 2 * P (A ∩ T ∩ I)) {f : Ω → ℝ≥0∞} (hf : Measurable[F] f) :
    ∫⁻ ω in T, f ω * wt I ω ∂P ≤ 3 / 4 * ∫⁻ ω in T, f ω ∂P := by
  have hw : Measurable (wt I) := measurable_wt hI
  have hf' : Measurable f := hf.mono hF le_rfl
  have key : ((P.restrict T).withDensity (wt I)).trim hF ≤ (3 / 4 : ℝ≥0∞) • (P.restrict T).trim hF := by
    refine Measure.le_iff.2 fun A hA => ?_
    have hA' := hF _ hA
    rw [trim_measurableSet_eq hF hA, Measure.smul_apply, trim_measurableSet_eq hF hA, withDensity_apply _ hA', smul_eq_mul,
      Measure.restrict_apply hA', Measure.restrict_restrict hA']
    have e1 : ∫⁻ ω in A ∩ T, wt I ω ∂P = 2⁻¹ * P (A ∩ T ∩ I) + P ((A ∩ T) \ I) := by
      rw [← lintegral_inter_add_sdiff (μ := P) (wt I) (A ∩ T) hI]
      congr 1
      · rw [setLIntegral_congr_fun ((hA'.inter hT).inter hI) (f := wt I) (g := fun _ => 2⁻¹) fun ω hω => ite_eq_left hω.2, setLIntegral_const]
      · rw [setLIntegral_congr_fun ((hA'.inter hT).diff hI) (f := wt I) (g := fun _ => 1) fun ω hω => ite_eq_right hω.2, setLIntegral_const, one_mul]
    have e2 : P (A ∩ T ∩ I) + P ((A ∩ T) \ I) = P (A ∩ T) := measure_inter_add_sdiff _ hI
    have h1 := h A hA
    rw [e1, ← e2]
    rw [← e2] at h1
    have fx : P (A ∩ T ∩ I) ≠ ⊤ := measure_ne_top _ _
    have fy : P ((A ∩ T) \ I) ≠ ⊤ := measure_ne_top _ _
    generalize P (A ∩ T ∩ I) = x at *
    generalize P ((A ∩ T) \ I) = y at *
    lift x to NNReal using fx
    lift y to NNReal using fy
    have h2 : (x : ℝ) + y ≤ 2 * x := by exact_mod_cast h1
    have e3 : (3 / 4 : ℝ≥0∞) = ((3 / 4 : NNReal) : ℝ≥0∞) := by rw [ENNReal.coe_div (by norm_num)]; norm_num
    have e4 : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : NNReal) : ℝ≥0∞) := by rw [ENNReal.coe_inv (by norm_num)]; norm_num
    rw [e3, e4]
    norm_cast
    rw [← NNReal.coe_le_coe]; push_cast; linarith
  calc _ = ∫⁻ ω, f ω ∂((P.restrict T).withDensity (wt I)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hw hf']
        exact lintegral_congr fun ω => mul_comm _ _
    _ = ∫⁻ ω, f ω ∂((P.restrict T).withDensity (wt I)).trim hF := (lintegral_trim hF hf).symm
    _ ≤ ∫⁻ ω, f ω ∂((3 / 4 : ℝ≥0∞) • (P.restrict T).trim hF) := lintegral_mono' key le_rfl
    _ = _ := by rw [lintegral_smul_measure, lintegral_trim hF hf, smul_eq_mul]

/-- **`E[1_{N > n} 2^{-∑_{m ≤ n} I_m}] ≤ (3/4)^{n+1}`.** The earlier events `I m` need be known at the `n`-th trial only almost surely on `T n`. -/
theorem weights {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → MeasurableSpace Ω} (hF : ∀ n, F n ≤ mΩ) {T I : ℕ → Set Ω} (hT : ∀ n, MeasurableSet (T n)) (hI : ∀ n, MeasurableSet (I n))
    (hTT : ∀ n, ∀ᵐ ω ∂P, ω ∈ T (n + 1) → ω ∈ T n)
    (hK : ∀ m n, m < n → ∃ K, MeasurableSet[F n] K ∧ ∀ᵐ ω ∂P, ω ∈ T n → (ω ∈ I m ↔ ω ∈ K))
    (h : ∀ n A, MeasurableSet[F n] A → P (A ∩ T n) ≤ 2 * P (A ∩ T n ∩ I n)) (n : ℕ) :
    ∫⁻ ω in T n, ∏ m ∈ Finset.range (n + 1), wt (I m) ω ∂P ≤ (3 / 4) ^ (n + 1) := by
  have main : ∀ n, ∫⁻ ω in T n, ∏ m ∈ Finset.range (n + 1), wt (I m) ω ∂P ≤
      3 / 4 * ∫⁻ ω in T n, ∏ m ∈ Finset.range n, wt (I m) ω ∂P := fun n => by
    choose! K hK1 hK2 using fun m => hK m n
    have hf : Measurable[F n] fun ω => ∏ m ∈ Finset.range n, wt (K m) ω :=
      measurable_wts n hK1
    have e : ∀ᵐ ω ∂P.restrict (T n), ∏ m ∈ Finset.range n, wt (I m) ω = ∏ m ∈ Finset.range n, wt (K m) ω := by
      rw [ae_restrict_iff' (hT n)]
      have h1 : ∀ᵐ ω ∂P, ∀ m, m < n → ω ∈ T n → (ω ∈ I m ↔ ω ∈ K m) := ae_all_iff.2 fun m => by
        by_cases hm : m < n
        · filter_upwards [hK2 m hm] with ω hω _ using hω
        · exact Eventually.of_forall fun ω h' => absurd h' hm
      filter_upwards [h1] with ω hω hT
      exact Finset.prod_congr rfl fun m hm => by simp only [wt, hω m (Finset.mem_range.1 hm) hT]
    calc _ = ∫⁻ ω in T n, (∏ m ∈ Finset.range n, wt (K m) ω) * wt (I n) ω ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [e] with ω hω
          rw [Finset.prod_range_succ, hω]
      _ ≤ _ := step (hF n) (hT n) (hI n) (h n) hf
      _ = _ := by rw [lintegral_congr_ae e]
  induction n with
  | zero =>
    refine (main 0).trans ?_
    simp only [Finset.range_zero, Finset.prod_empty, lintegral_const, one_mul, zero_add, pow_one, Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' prob_le_one
  | succ n ih =>
    refine (main (n + 1)).trans ?_
    rw [pow_succ' _ (n + 1)]
    gcongr
    refine le_trans ?_ ih
    exact lintegral_mono' (Measure.restrict_mono_ae (hTT n)) le_rfl

end MoT.S06P5A
