import IGBlueprint.Lib.N27_6FinFbF

/-!
# Node 27.6: the exponential integral of the averages is integrable

`bf_lint`: the exponential moment of an average. `GG_int`: for a small `c` the exponential integral `GG` of a centred field in a Greenian
domain has a finite mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib LQGMetric IGBlueprint.Lib.N26_2
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos)

variable {U A : Window}

/-- The variance of an average. -/
def vv (U A : Window) (n : ℕ) (y : ℂ) : ℝ := open Classical in
  if h : closedBall y ((1 / 2) ^ n) ⊆ points U then
    greenCov (points A) (bumpTest y (sc_pos n) h) (bumpTest y (sc_pos n) h) / (((1 / 2) ^ n) ^ 2 * bumpMass) ^ 2 else 0

theorem vv_nonneg (hU : ZBAdmissible U) (hAU : A ≤ U) (n : ℕ) (y : ℂ) : 0 ≤ vv U A n y := by
  unfold vv; split_ifs
  · exact div_nonneg (N26_1Fin.greenCov_nonneg hU hAU _) (sq_nonneg _)
  · exact le_rfl

theorem bf_lint (hU : ZBAdmissible U) (hAU : A ≤ U) {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω}
    [IsProbabilityMeasure Γ] {h : Ω → Fld U} (hh : Measurable h) {M : Fld U}
    (hc : ∀ φ : Test U, ∫ x, cis (h x φ) ∂Γ = charGaussian (M φ) (greenCov (points A) φ φ)) {n j : ℕ} {y : ℂ}
    (hy : y ∈ SS U n j) (c : ℝ) : ∫⁻ x, ENNReal.ofReal (Real.exp (c * bf U n j (h x) y)) ∂Γ =
      ENNReal.ofReal (Real.exp (c * bf U n j M y + vv U A n y * c ^ 2 / 2)) := by
  have hB := SS_ball hy
  set d : ℝ := ((1 / 2) ^ n) ^ 2 * bumpMass with hd
  have hd0 : 0 < d := mul_pos (pow_pos (sc_pos n) 2) bumpMass_pos
  have e : ∀ T : Fld U, bf U n j T y = T (bumpTest y (sc_pos n) hB) / d := fun T => dite_eq_left hy
  have h1 := exp_lint hU hAU hh hc (bumpTest y (sc_pos n) hB) (c / d)
  have e2 : vv U A n y = greenCov (points A) (bumpTest y (sc_pos n) hB) (bumpTest y (sc_pos n) hB) / d ^ 2 := dite_eq_left hB
  rw [e, e2]
  have e3 : ∀ x, c * bf U n j (h x) y = c / d * h x (bumpTest y (sc_pos n) hB) := fun x => by rw [e]; ring
  simp_rw [e3]
  rw [h1]
  congr 2
  field_simp

theorem mom_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hcb : c ^ 2 * b ≤ 1) (hc1 : c ^ 2 ≤ 1)
    (hvar : ∀ (y : ℂ) (δ : ℝ) (hδ : 0 < δ) (_ : δ ≤ 1) (hB : closedBall y δ ⊆ points U),
      greenCov (points U) (bumpTest y hδ hB) (bumpTest y hδ hB) / (δ ^ 2 * bumpMass) ^ 2 ≤
        a + b * (-Real.log δ + Real.log (1 + ‖y‖))) (n j : ℕ) {y : ℂ} (hy : y ∈ SS U n j) :
    vv U U n y * c ^ 2 / 2 ≤ a / 2 + 1 + n * Real.log 2 + Real.log ((j : ℝ) + 1) / 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB := SS_ball hy
  have h1 : vv U U n y ≤ a + b * (-Real.log ((1 / 2) ^ n) + Real.log (1 + ‖y‖)) := by
    unfold vv; rw [dite_eq_left hB]
    exact hvar y _ (sc_pos n) (pow_le_one₀ (by norm_num) (by norm_num)) hB
  have h2 : -Real.log ((1 / 2) ^ n) = n * Real.log 2 := by
    rw [Real.log_pow, one_div, Real.log_inv]; ring
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h3 : Real.log (1 + ‖y‖) ≤ 1 + Real.log ((j : ℝ) + 1) := by
    have h4 : ‖y‖ ≤ (j : ℝ) + 1 := mem_closedBall_zero_iff.1 hy.1
    have h5 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h6 : Real.log (1 + ‖y‖) ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hj.ne'] at h6
    have h7 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have hlj : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  rw [h2] at h1
  set L := (n : ℝ) * Real.log 2 + (1 + Real.log ((j : ℝ) + 1)) with hL
  have hL0 : 0 ≤ L := by positivity
  have h8 : vv U U n y ≤ a + b * L := h1.trans (by have := mul_le_mul_of_nonneg_left h3 hb; rw [hL]; linarith)
  have h9 : vv U U n y * c ^ 2 ≤ a + L := by
    calc vv U U n y * c ^ 2 ≤ (a + b * L) * c ^ 2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
      _ = a * c ^ 2 + c ^ 2 * b * L := by ring
      _ ≤ a * 1 + 1 * L := add_le_add (mul_le_mul_of_nonneg_left hc1 ha) (mul_le_mul_of_nonneg_right hcb hL0)
      _ = _ := by ring
  have h10 : 0 ≤ (n : ℝ) * Real.log 2 := by positivity
  rw [hL] at h9
  linarith

theorem bf_zero (n j : ℕ) (y : ℂ) : bf U n j (0 : Fld U) y = 0 := by
  unfold bf bumpField; split_ifs
  · exact zero_div _
  · rfl

theorem vol_SS (n j : ℕ) : volume (SS U n j) ≤ ENNReal.ofReal (π * ((j : ℝ) + 1) ^ 2) := by
  refine (measure_mono inter_subset_left).trans_eq ?_
  rw [Complex.volume_closedBall, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]; rfl

/-- The sum of the two exponentials. -/
def ee (U : Window) (c : ℝ) (n j : ℕ) (X : Fld U) (y : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (c * bf U n j X y)) + ENNReal.ofReal (Real.exp (-c * bf U n j X y))

theorem measurable_ee {Ω : Type} [MeasurableSpace Ω] (n j : ℕ) {h : Ω → Fld U} (hh : Measurable h) (c : ℝ) :
    Measurable fun q : Ω × ℂ => ee U c n j (h q.1) q.2 := (measurable_bf n j hh c).add (measurable_bf n j hh (-c))

theorem num_alg {j n : ℕ} {e : ℝ} : (1 / 4 : ℝ) ^ n * (1 / ((j : ℝ) + 1)) ^ 4 *
    (2 * (e * 2 ^ n * Real.sqrt ((j : ℝ) + 1)) * (π * ((j : ℝ) + 1) ^ 2)) =
      2 * e * π * ((1 / 2) ^ n * (1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ))) := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : ((j : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.sqrt ((j : ℝ) + 1) = ((j : ℝ) + 1) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hj]; norm_num
  have h3 : (0 : ℝ) < ((j : ℝ) + 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hj _
  have h4 : ((1 : ℝ) / 4) ^ n * 2 ^ n = (1 / 2) ^ n := by rw [← mul_pow]; norm_num
  set x := (j : ℝ) + 1
  set s := Real.sqrt x
  set t := x ^ (3 / 2 : ℝ)
  have h5 : (1 / x) ^ 4 * s * x ^ 2 = 1 / t := by
    rw [eq_div_iff h3.ne']
    calc (1 / x) ^ 4 * s * x ^ 2 * t = (1 / x) ^ 4 * x ^ 2 * (t * s) := by ring
      _ = 1 := by rw [h2]; field_simp
  calc _ = 2 * e * π * (((1 : ℝ) / 4) ^ n * 2 ^ n * ((1 / x) ^ 4 * s * x ^ 2)) := by ring
    _ = _ := by rw [h4, h5]

theorem exp_split {a x : ℝ} {n : ℕ} (hx : 0 < x) : Real.exp (a / 2 + 1 + n * Real.log 2 + Real.log x / 2) =
    Real.exp (a / 2 + 1) * 2 ^ n * Real.sqrt x := by
  have h1 : Real.exp (n * Real.log 2) = 2 ^ n := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]
  have h2 : Real.exp (Real.log x / 2) = Real.sqrt x := by rw [Real.exp_half, Real.exp_log hx]
  rw [Real.exp_add, Real.exp_add, h1, h2]

theorem measurable_bf_right {Ω : Type} [MeasurableSpace Ω] (n j : ℕ) {h : Ω → Fld U} (hh : Measurable h) (c : ℝ) (y : ℂ) :
    Measurable fun x => ENNReal.ofReal (Real.exp (c * bf U n j (h x) y)) := by
  have h1 := Measurable.of_uncurry_right (f := fun (x : Ω) (y : ℂ) => ENNReal.ofReal (Real.exp (c * bf U n j (h x) y)))
    (measurable_bf n j hh c) (y := y)
  exact h1

theorem ee_lint {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω} [IsProbabilityMeasure Γ] (hU : ZBAdmissible U)
    {h : Ω → Fld U} (hh : Measurable h) (hch : ∀ φ : Test U, ∫ x, cis (h x φ) ∂Γ = charGaussian ((0 : Fld U) φ) (greenCov (points U) φ φ))
    {c a : ℝ} {n j : ℕ} {y : ℂ} (hy : y ∈ SS U n j)
    (hm : vv U U n y * c ^ 2 / 2 ≤ a / 2 + 1 + n * Real.log 2 + Real.log ((j : ℝ) + 1) / 2) :
    ∫⁻ x, ee U c n j (h x) y ∂Γ ≤ ENNReal.ofReal (2 * (Real.exp (a / 2 + 1) * 2 ^ n * Real.sqrt ((j : ℝ) + 1))) := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have m1 : Measurable fun x => ENNReal.ofReal (Real.exp (c * bf U n j (h x) y)) :=
    measurable_bf_right n j hh c y
  have e : ∀ d : ℝ, d ^ 2 = c ^ 2 → ∫⁻ x, ENNReal.ofReal (Real.exp (d * bf U n j (h x) y)) ∂Γ ≤
      ENNReal.ofReal (Real.exp (a / 2 + 1) * 2 ^ n * Real.sqrt ((j : ℝ) + 1)) := fun d hd => by
    refine (bf_lint (M := 0) hU le_rfl hh hch hy d).trans_le (ENNReal.ofReal_le_ofReal ?_)
    rw [bf_zero, mul_zero, zero_add, hd, ← exp_split hj]
    exact Real.exp_le_exp.2 hm
  unfold ee
  rw [lintegral_add_left m1]
  refine (add_le_add (e c rfl) (e (-c) (neg_sq c))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]

theorem term_le {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω} [IsProbabilityMeasure Γ] (hU : ZBAdmissible U)
    {h : Ω → Fld U} (hh : Measurable h) (hch : ∀ φ : Test U, ∫ x, cis (h x φ) ∂Γ = charGaussian ((0 : Fld U) φ) (greenCov (points U) φ φ))
    {c a : ℝ} (n j : ℕ)
    (hm : ∀ y ∈ SS U n j, vv U U n y * c ^ 2 / 2 ≤ a / 2 + 1 + n * Real.log 2 + Real.log ((j : ℝ) + 1) / 2) :
    ∫⁻ x, ENNReal.ofReal ((1 / 4) ^ n * (1 / ((j : ℝ) + 1)) ^ 4) * (∫⁻ y in SS U n j, ee U c n j (h x) y) ∂Γ ≤
        ENNReal.ofReal (2 * Real.exp (a / 2 + 1) * π * ((1 / 2) ^ n * (1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)))) := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hme := measurable_ee n j hh c
  have : IsFiniteMeasure (volume.restrict (SS U n j)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (SS_cpt U n j).measure_lt_top⟩
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hme), lintegral_lintegral_swap hme.aemeasurable]
  have h1 : ∀ y ∈ SS U n j, ∫⁻ x, ee U c n j (h x) y ∂Γ ≤
        ENNReal.ofReal (2 * (Real.exp (a / 2 + 1) * 2 ^ n * Real.sqrt ((j : ℝ) + 1))) := by
    intro y hy
    exact ee_lint hU hh hch hy (hm y hy)
  refine (mul_le_mul_right (setLIntegral_mono measurable_const h1) _).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul_right (mul_le_mul_right (vol_SS n j) _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), num_alg]

theorem GG_eq (c : ℝ) (X : Fld U) : GG U c X = ∑' n : ℕ, ∑' j : ℕ, ENNReal.ofReal ((1 / 4) ^ n * (1 / ((j : ℝ) + 1)) ^ 4) *
    ∫⁻ y in SS U n j, ee U c n j X y := rfl

theorem sum_fin {C : ℝ} (hC0 : 0 ≤ C) :
    ∑' n : ℕ, ∑' j : ℕ, ENNReal.ofReal (C * ((1 / 2) ^ n * (1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)))) < ⊤ := by
  have hsum1 : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 3 / 2))
    simpa using this
  have hsum2 : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_two
  have h5 : ∀ n : ℕ, ∑' j : ℕ, ENNReal.ofReal (C * ((1 / 2) ^ n * (1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)))) =
      ENNReal.ofReal (C * ((1 / 2) ^ n * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ))) := fun n => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) ((hsum1.mul_left _).mul_left _), tsum_mul_left, tsum_mul_left]
  simp_rw [h5]
  have h6 : 0 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ) := tsum_nonneg fun j => by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) ((hsum2.mul_right _).mul_left _)]
  exact ENNReal.ofReal_lt_top

/-- **The mean of the exponential integral.** -/
theorem GG_int (hU : Greenian U) : ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω} [IsProbabilityMeasure Γ]
    {h : Ω → Fld U}, Measurable h → (∀ φ : Test U, ∫ x, cis (h x φ) ∂Γ = charGaussian ((0 : Fld U) φ) (greenCov (points U) φ φ)) →
      ∫⁻ x, GG U c (h x) ∂Γ < ⊤ := by
  obtain ⟨a, b, ha, hb, hvar⟩ := var_far U hU
  obtain ⟨c, hc, hcb, hc1⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 * b ≤ 1 ∧ c ^ 2 ≤ 1 := by
    refine ⟨(Real.sqrt (b + 1))⁻¹, by positivity, ?_, ?_⟩
    · rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_le_iff₀ (by positivity)]; linarith
    · rw [inv_pow, Real.sq_sqrt (by positivity)]; exact inv_le_one_of_one_le₀ (by linarith)
  refine ⟨c, hc, fun {Ω} _ {Γ} _ {h} hh hch => ?_⟩
  have hmt : ∀ n j : ℕ, Measurable fun x => ENNReal.ofReal ((1 / 4) ^ n * (1 / ((j : ℝ) + 1)) ^ 4) *
      (∫⁻ y in SS U n j, ee U c n j (h x) y) := fun n j => (Measurable.lintegral_prod_right' (measurable_ee n j hh c)).const_mul _
  simp_rw [GG_eq]
  rw [lintegral_tsum fun n => (Measurable.tsum fun j => hmt n j).aemeasurable]
  simp_rw [lintegral_tsum fun j => (hmt _ j).aemeasurable]
  exact (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun j => term_le hU.2 hh hch n j fun y hy =>
    mom_le ha hb hcb hc1 hvar n j hy).trans_lt (sum_fin (by positivity))

end IGBlueprint.Lib.N27_6Fin
