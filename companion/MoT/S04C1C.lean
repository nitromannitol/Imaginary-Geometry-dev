import MoT.SRO3B

/-!
# 4.C1b, part C: the tail by integration over the maximum; moments of a sum

`tail_max`: `(P ⊗ maxInt 2 c)(e^{λm} D₀ > z) = E D₀^{c/λ} z^{-c/λ}` in `[0,∞]`. `sum_moment`: a sum of terms whose moments of order `q` decay exponentially has a
finite moment of order `q`, for every `q > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C1

/-! ## The tail -/

/-- Mass of the maxima with `e^{λm} d > z`. -/
theorem mass_max {c lam z : ℝ} (hc : 0 < c) (hl : 0 < lam) (hz : 0 < z) (d : ℝ≥0∞) :
    maxInt 2 c {m | ENNReal.ofReal z < ENNReal.ofReal (Real.exp (lam * m)) * d} = d ^ (c / lam) * ENNReal.ofReal (z ^ (-(c / lam))) := by
  have hq : 0 < c / lam := div_pos hc hl
  have hz' : ENNReal.ofReal (z ^ (-(c / lam))) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  induction d with
  | top =>
    have e : {m : ℝ | ENNReal.ofReal z < ENNReal.ofReal (Real.exp (lam * m)) * ⊤} = univ := by
      refine eq_univ_of_forall fun m => ?_
      show ENNReal.ofReal z < _
      rw [ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)]
      exact ENNReal.ofReal_lt_top
    rw [e, ENNReal.top_rpow_of_pos hq, ENNReal.top_mul hz']
    refine top_unique (le_of_tendsto' (ENNReal.tendsto_ofReal_atTop.comp Real.tendsto_exp_atTop) fun x => ?_)
    calc ENNReal.ofReal (Real.exp x) = maxInt 2 c (Ici (-x / c)) := by
          rw [SRO3.maxInt_Ici two_pos hc]; congr 2; field_simp
      _ ≤ _ := measure_mono (subset_univ _)
  | coe d =>
    rcases eq_or_ne d 0 with rfl | hd
    · simp [ENNReal.zero_rpow_of_pos hq]
    have hd' : 0 < (d : ℝ) := by positivity
    have e : {m : ℝ | ENNReal.ofReal z < ENNReal.ofReal (Real.exp (lam * m)) * (d : ℝ≥0∞)} = Ioi (Real.log (z / d) / lam) := by
      ext m
      show ENNReal.ofReal z < _ ↔ _ < m
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_lt_ofReal_iff (by positivity),
        ← div_lt_iff₀ hd', ← Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hl, mul_comm m]
    have hac : maxInt 2 c ≪ volume := withDensity_absolutelyContinuous _ _
    rw [e, measure_congr (hac.ae_le Ioi_ae_eq_Ici : Ioi _ =ᵐ[maxInt 2 c] Ici _), SRO3.maxInt_Ici two_pos hc, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_pos hd', ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_neg hz.le, ← Real.inv_rpow hz.le, ← Real.mul_rpow hd'.le (by positivity), Real.rpow_def_of_pos (by positivity),
      Real.log_div hz.ne' hd'.ne', Real.log_mul hd'.ne' (by positivity), Real.log_inv]
    congr 1; field_simp; ring

theorem tail_meas {A : Type} [MeasurableSpace A] {P : Measure A} {g : A → ℝ≥0∞} (hg : Measurable g) {c lam z : ℝ} (hc : 0 < c)
    (hl : 0 < lam) (hz : 0 < z) :
    P.prod (maxInt 2 c) {q | ENNReal.ofReal z < ENNReal.ofReal (Real.exp (lam * q.2)) * g q.1} =
      (∫⁻ p, g p ^ (c / lam) ∂P) * ENNReal.ofReal (z ^ (-(c / lam))) := by
  have h1 : Measurable fun q : A × ℝ => ENNReal.ofReal (Real.exp (lam * q.2)) :=
    (Real.measurable_exp.comp (measurable_snd.const_mul lam)).ennreal_ofReal
  have hm : MeasurableSet {q : A × ℝ | ENNReal.ofReal z < ENNReal.ofReal (Real.exp (lam * q.2)) * g q.1} :=
    measurableSet_lt measurable_const (h1.mul (hg.comp measurable_fst))
  rw [Measure.prod_apply hm, ← lintegral_mul_const _ (hg.pow_const _)]
  refine lintegral_congr fun p => ?_
  rw [← mass_max hc hl hz (g p)]
  rfl

/-- **The tail**: integrate `D = e^{λm} D₀` over the maximum. -/
theorem tail_max {A : Type} [MeasurableSpace A] {P : Measure A} {D₀ : A → ℝ≥0∞} (hD : AEMeasurable D₀ P) {c lam z : ℝ} (hc : 0 < c)
    (hl : 0 < lam) (hz : 0 < z) :
    P.prod (maxInt 2 c) {q | ENNReal.ofReal z < ENNReal.ofReal (Real.exp (lam * q.2)) * D₀ q.1} =
      (∫⁻ p, D₀ p ^ (c / lam) ∂P) * ENNReal.ofReal (z ^ (-(c / lam))) := by
  obtain ⟨g, hg, he⟩ := hD
  have h2 : ∫⁻ p, D₀ p ^ (c / lam) ∂P = ∫⁻ p, g p ^ (c / lam) ∂P := lintegral_congr_ae (he.mono fun p hp => by simp only [hp])
  rw [h2, ← tail_meas hg hc hl hz]
  refine measure_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with q hq
  refine propext ?_
  show _ < _ * D₀ q.1 ↔ _ < _ * g q.1
  rw [hq]

/-! ## Moments of sums -/

theorem add_rpow_le (x y : ℝ≥0∞) {q : ℝ} (hq : 0 < q) : (x + y) ^ q ≤ 2 ^ q * (x ^ q + y ^ q) := by
  have h : x + y ≤ 2 * max x y := by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (ENNReal.rpow_le_rpow h hq.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  gcongr
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

theorem exp_sum_lt {c : ℝ} (hc : 0 < c) : ∑' j : ℕ, ENNReal.ofReal (Real.exp (-c * j)) < ⊤ := by
  have h : Summable fun j : ℕ => Real.exp (-c * j) := by
    have := summable_geometric_of_lt_one (Real.exp_pos (-c)).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 hc))
    exact this.congr fun j => by rw [← Real.exp_nat_mul]; ring_nf
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (Real.exp_pos _).le) h]
  exact ENNReal.ofReal_lt_top

/-- Moments of a sum, every order. -/
theorem sum_moment {A : Type} [MeasurableSpace A] {μ : Measure A} {a : ℕ → A → ℝ≥0∞} (ha : ∀ j, AEMeasurable (a j) μ) {q c : ℝ} (hq : 0 < q)
    (hc : 0 < c) {C : ℝ≥0∞} (hC : C < ⊤) (h : ∀ j : ℕ, ∫⁻ x, a j x ^ q ∂μ ≤ C * ENNReal.ofReal (Real.exp (-c * j))) :
    ∫⁻ x, (∑' j, a j x) ^ q ∂μ < ⊤ := by
  set ε := c / (2 * q) with hε
  have hε0 : 0 < ε := by positivity
  set K := ∑' j : ℕ, ENNReal.ofReal (Real.exp (-ε * j))
  have hK : K < ⊤ := exp_sum_lt hε0
  let w : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (Real.exp (ε * j))
  have hw : ∀ j : ℕ, w j * ENNReal.ofReal (Real.exp (-ε * j)) = 1 := fun j => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show ε * j + -ε * j = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
  have key : ∀ x, (∑' j, a j x) ^ q ≤ K ^ q * ∑' j, (a j x * w j) ^ q := fun x => by
    have h1 : ∑' j, a j x ≤ (⨆ j, a j x * w j) * K := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun j => ?_
      calc a j x = a j x * w j * ENNReal.ofReal (Real.exp (-ε * j)) := by rw [mul_assoc, hw, mul_one]
        _ ≤ _ := by gcongr; exact le_iSup (fun j => a j x * w j) j
    have h2 : (⨆ j, a j x * w j) ≤ (∑' j, (a j x * w j) ^ q) ^ q⁻¹ := iSup_le fun j => by
      rw [ENNReal.le_rpow_inv_iff hq]; exact ENNReal.le_tsum (f := fun j => (a j x * w j) ^ q) j
    refine (ENNReal.rpow_le_rpow (h1.trans (mul_le_mul' h2 le_rfl)) hq.le).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.rpow_inv_rpow hq.ne', mul_comm]
  have hm : ∀ j, AEMeasurable (fun x => (a j x * w j) ^ q) μ := fun j => ((ha j).mul_const _).pow_const _
  refine (lintegral_mono key).trans_lt ?_
  rw [lintegral_const_mul'' _ (AEMeasurable.tsum hm), lintegral_tsum hm]
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le hK.ne) ?_
  have hs : ∀ j : ℕ, ∫⁻ x, (a j x * w j) ^ q ∂μ ≤ C * ENNReal.ofReal (Real.exp (-(c / 2) * j)) := fun j => by
    have hwt : w j ^ q ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top).ne
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    rw [lintegral_mul_const' _ _ hwt]
    refine (mul_le_mul' (h j) le_rfl).trans (le_of_eq ?_)
    rw [mul_assoc, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_add]
    congr 3; rw [hε]; field_simp; ring
  refine (ENNReal.tsum_le_tsum hs).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top hC (exp_sum_lt (by positivity))

end MoT.S04C1
