import MoT.S06P6A

/-!
# P6, part B: two normal laws on the line, products with a common factor, infinite products
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S06P6

theorem gauss_sq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

theorem gauss_sq_int : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq

/-- The normal densities: `p₁ ≤ p + p₁ q`. -/
theorem pdf_le {a : ℝ} {ρ : ℝ≥0} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ gaussianPDFReal a ρ x +
      gaussianPDFReal 0 1 x * (((1 / (ρ : ℝ) - 1) * x ^ 2 + |a| / ρ * (1 + x ^ 2) + a ^ 2 / ρ) / 2) := by
  have hr : (0 : ℝ) < ρ := h0
  have hr1 : (ρ : ℝ) ≤ 1 := h1
  set q := ((1 / (ρ : ℝ) - 1) * x ^ 2 + |a| / ρ * (1 + x ^ 2) + a ^ 2 / ρ) / 2 with hq
  set s := (x - a) ^ 2 / (2 * ρ) - x ^ 2 / 2 with hs
  have hsq : s ≤ q := by
    have h2 : -(2 * x * a) ≤ |a| * (1 + x ^ 2) := by
      have h3 : -(2 * x * a) ≤ 2 * |x| * |a| := by
        have := neg_abs_le (x * a); rw [abs_mul] at this; linarith
      nlinarith [abs_nonneg a, sq_nonneg (|x| - 1), sq_abs x]
    have e : q - s = (|a| * (1 + x ^ 2) + 2 * x * a) / (2 * ρ) := by rw [hq, hs]; field_simp; ring
    have : 0 ≤ q - s := by rw [e]; exact div_nonneg (by linarith) (by positivity)
    linarith
  have hc : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ (√(2 * Real.pi * ρ))⁻¹ := by
    refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
    rw [NNReal.coe_one]; exact mul_le_mul_of_nonneg_left hr1 (by positivity)
  have key : gaussianPDFReal 0 1 x * (1 - q) ≤ gaussianPDFReal a ρ x := by
    unfold gaussianPDFReal
    calc _ ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) * Real.exp (-s) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [Real.add_one_le_exp (-s)]
      _ = (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - a) ^ 2 / (2 * ρ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; rw [hs, NNReal.coe_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  linarith

/-- **Two normal laws**: `N(0,1)` and `N(a, ρ)` with `1/2 ≤ ρ ≤ 1`. -/
theorem gauss_tv (a : ℝ) {ρ : ℝ≥0} (h0 : 1 / 2 ≤ ρ) (h1 : ρ ≤ 1) {B : Set ℝ} (hB : MeasurableSet B) :
    gaussianReal 0 1 B ≤ gaussianReal a ρ B + ENNReal.ofReal (3 * |a| + (1 - ρ)) := by
  have hr1 : (ρ : ℝ) ≤ 1 := h1
  have hr0 : (1 / 2 : ℝ) ≤ ρ := by exact_mod_cast h0
  have hr : (0 : ℝ) < ρ := by linarith
  have hρ : 0 < ρ := hr
  rcases lt_or_ge 1 |a| with ha | ha
  · refine prob_le_one.trans (le_add_left ?_)
    rw [ENNReal.one_le_ofReal]; linarith
  set q : ℝ → ℝ := fun x => ((1 / (ρ : ℝ) - 1) * x ^ 2 + |a| / ρ * (1 + x ^ 2) + a ^ 2 / ρ) / 2 with hq
  have hρ1 : 0 ≤ 1 / (ρ : ℝ) - 1 := by rw [sub_nonneg, le_div_iff₀ hr]; linarith
  have q0 : ∀ x, 0 ≤ q x := fun x => by simp only [hq]; positivity
  have qi : Integrable q (gaussianReal 0 1) :=
    (((gauss_sq_int.const_mul _).add (((integrable_const _).add gauss_sq_int).const_mul _)).add (integrable_const _)).div_const _
  have qe : ∫ x, q x ∂gaussianReal 0 1 = ((1 / (ρ : ℝ) - 1) + |a| / ρ * 2 + a ^ 2 / ρ) / 2 := by
    have i1 := gauss_sq_int.const_mul (1 / (ρ : ℝ) - 1)
    have i2 : Integrable (fun x : ℝ => 1 + x ^ 2) (gaussianReal 0 1) := (integrable_const _).add gauss_sq_int
    have i3 := i2.const_mul (|a| / ρ)
    have i4 : Integrable (fun x : ℝ => (1 / (ρ : ℝ) - 1) * x ^ 2 + |a| / ρ * (1 + x ^ 2)) (gaussianReal 0 1) := i1.add i3
    simp only [hq]
    rw [integral_div, integral_add i4 (integrable_const _), integral_add i1 i3, integral_const_mul, integral_const_mul,
      integral_add (integrable_const _) gauss_sq_int, gauss_sq]
    simp; norm_num
  have qle : ∫ x, q x ∂gaussianReal 0 1 ≤ 3 * |a| + (1 - ρ) := by
    rw [qe]
    have h2 : 1 / (ρ : ℝ) ≤ 2 := by rw [div_le_iff₀ hr]; linarith
    have h3 : 1 / (ρ : ℝ) - 1 ≤ 2 * (1 - ρ) := by
      have : 1 / (ρ : ℝ) - 1 = 1 / ρ * (1 - ρ) := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right h2 (by linarith)
    have h4 : |a| / ρ ≤ 2 * |a| := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have h5 : a ^ 2 / ρ ≤ 2 * |a| := by
      have : a ^ 2 ≤ |a| := by rw [← sq_abs]; nlinarith [abs_nonneg a]
      calc a ^ 2 / ρ ≤ |a| / ρ := by gcongr
        _ ≤ _ := h4
    linarith
  rw [gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ hρ.ne']
  calc ∫⁻ x in B, gaussianPDF 0 1 x ≤ ∫⁻ x in B, (gaussianPDF a ρ x + gaussianPDF 0 1 x * ENNReal.ofReal (q x)) := by
        refine lintegral_mono fun x => ?_
        unfold gaussianPDF
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_add (gaussianPDFReal_nonneg _ _ _)
          (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (q0 x))]
        exact ENNReal.ofReal_le_ofReal (pdf_le hρ h1 x)
    _ = (∫⁻ x in B, gaussianPDF a ρ x) + ∫⁻ x in B, gaussianPDF 0 1 x * ENNReal.ofReal (q x) :=
        lintegral_add_left (measurable_gaussianPDF _ _) _
    _ ≤ (∫⁻ x in B, gaussianPDF a ρ x) + ∫⁻ x, gaussianPDF 0 1 x * ENNReal.ofReal (q x) := by gcongr; exact Measure.restrict_le_self
    _ ≤ _ := by
        gcongr
        have mq : Measurable fun x => ENNReal.ofReal (q x) := by simp only [hq]; fun_prop
        have e : ∫⁻ x, gaussianPDF 0 1 x * ENNReal.ofReal (q x) = ∫⁻ x, ENNReal.ofReal (q x) ∂gaussianReal 0 1 := by
          rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) mq]; rfl
        rw [e, ← ofReal_integral_eq_lintegral_ofReal qi (Eventually.of_forall q0)]
        exact ENNReal.ofReal_le_ofReal qle

/-- The same with the scale `s`: `N(0, s²)` and `N(b, s² ρ)`. -/
theorem gauss_tv_scale {s b : ℝ} (hs : 0 < s) {ρ v v' : ℝ≥0} (h0 : 1 / 2 ≤ ρ) (h1 : ρ ≤ 1) (hv : (v : ℝ) = s ^ 2) (hv' : (v' : ℝ) = s ^ 2 * ρ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    gaussianReal 0 v B ≤ gaussianReal b v' B + ENNReal.ofReal (3 * (|b| / s) + (1 - ρ)) := by
  have m : Measurable fun x : ℝ => s * x := measurable_const_mul s
  have e1 : gaussianReal 0 v = (gaussianReal 0 1).map fun x => s * x := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · exact NNReal.coe_injective (by simp [hv])
  have e2 : gaussianReal b v' = (gaussianReal (b / s) ρ).map fun x => s * x := by
    rw [gaussianReal_map_const_mul]; congr 1
    · field_simp
    · exact NNReal.coe_injective (by simp [hv'])
  rw [e1, e2, Measure.map_apply m hB, Measure.map_apply m hB]
  have := gauss_tv (b / s) h0 h1 (m hB)
  rwa [abs_div, abs_of_pos hs] at this

/-- A common independent factor. -/
theorem prod_tv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {m₁ m₂ : Measure X} [SFinite m₁] [SFinite m₂] {n : Measure Y}
    [IsProbabilityMeasure n] {t : ℝ≥0∞} (h : ∀ B, MeasurableSet B → m₁ B ≤ m₂ B + t) {B : Set (X × Y)} (hB : MeasurableSet B) :
    m₁.prod n B ≤ m₂.prod n B + t := by
  rw [Measure.prod_apply_symm hB, Measure.prod_apply_symm hB]
  calc _ ≤ ∫⁻ y, (m₂ ((fun x => (x, y)) ⁻¹' B) + t) ∂n := lintegral_mono fun y => h _ (measurable_prodMk_right hB)
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- **Infinite products**: "couple the modes independently"; the distances add up. -/
theorem pi_tv {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {m₁ m₂ : ℕ → Measure X} [∀ n, IsProbabilityMeasure (m₁ n)]
    [∀ n, IsProbabilityMeasure (m₂ n)] {t : ℕ → ℝ≥0∞} (h : ∀ n B, MeasurableSet B → m₁ n B ≤ m₂ n B + t n) {B : Set (ℕ → X)}
    (hB : MeasurableSet B) : Measure.infinitePi m₁ B ≤ Measure.infinitePi m₂ B + ∑' n, t n := by
  have hc : ∀ n, ∃ q : Measure (X × X), IsProbabilityMeasure q ∧ q.map Prod.fst = m₁ n ∧ q.map Prod.snd = m₂ n ∧
      q {p | p.1 ≠ p.2} ≤ t n := fun n => by
    obtain ⟨θ, h1, h2, h3, h4⟩ := exists_max_coupling (Kernel.const Unit (m₁ n)) (Kernel.const Unit (m₂ n))
    exact ⟨θ (), inferInstance, h2 (), h3 (), h4 () _ (h n)⟩
  choose q hq h1 h2 h3 using hc
  set Q := Measure.infinitePi q with hQ
  have e1 : Measure.infinitePi m₁ = Q.map fun x n => (x n).1 := by
    rw [hQ, Measure.infinitePi_map_pi _ fun n => measurable_fst]; simp only [h1]
  have e2 : Measure.infinitePi m₂ = Q.map fun x n => (x n).2 := by
    rw [hQ, Measure.infinitePi_map_pi _ fun n => measurable_snd]; simp only [h2]
  have ma : Measurable fun (x : ℕ → X × X) n => (x n).1 := measurable_pi_iff.2 fun n => (measurable_pi_apply n).fst
  have mb : Measurable fun (x : ℕ → X × X) n => (x n).2 := measurable_pi_iff.2 fun n => (measurable_pi_apply n).snd
  have mne : MeasurableSet {p : X × X | p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [e1, e2, Measure.map_apply ma hB, Measure.map_apply mb hB]
  calc _ ≤ Q (((fun (x : ℕ → X × X) n => (x n).2) ⁻¹' B) ∪ ⋃ n, (fun x : ℕ → X × X => x n) ⁻¹' {p | p.1 ≠ p.2}) := by
        refine measure_mono fun x hx => ?_
        by_cases h : ∀ n, (x n).1 = (x n).2
        · left
          have : (fun n => (x n).2) = fun n => (x n).1 := funext fun n => (h n).symm
          show (fun n => (x n).2) ∈ B
          rw [this]; exact hx
        · right
          obtain ⟨n, hn⟩ := not_forall.1 h
          exact mem_iUnion.2 ⟨n, hn⟩
    _ ≤ _ := (measure_union_le _ _).trans (by
        gcongr
        refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_)
        rw [← Measure.map_apply (measurable_pi_apply n) mne, hQ, Measure.infinitePi_map_eval]
        exact h3 n)

end MoT.S06P6
