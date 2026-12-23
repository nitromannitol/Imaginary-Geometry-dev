import IGBlueprint.Lib.N78_1Image
import IGBlueprint.Lib.N78_1Sle

/-!
# Node 78.1, `ContThinStep`: measurability, and two lemmas on areas

`Near`: a curve comes within `r` of `u`; this is measurable in all variables (`measurable_near`). `geo_bound`: a sequence of random areas with geometrically
small expectations is almost surely geometrically small. `power_of_geo`: a bound at the widths `4 ^ (-n)` gives a bound by a power at all widths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mot

/-- The curve comes within `r` of `u`. -/
def Near (c : Curve) (u : ℂ) (r : ℝ) : Prop := ∃ y : ℂ, pt y ∈ c.trace ∧ dist u y ≤ r

theorem measurable_near : MeasurableSet {p : Curve × ℂ × ℝ | Near p.1 p.2.1 p.2.2} := by
  have : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve
  have e : {p : Curve × ℂ × ℝ | Near p.1 p.2.1 p.2.2} = ⋃ N : ℕ, Prod.fst '' {x : (Curve × ℂ × ℝ) × closedBall (0 : ℂ) N |
      pt (x.2 : ℂ) ∈ x.1.1.trace ∧ dist x.1.2.1 (x.2 : ℂ) ≤ x.1.2.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨y, h1, h2⟩
      obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
      exact ⟨N, (p, ⟨y, mem_closedBall_zero_iff.2 hN⟩), ⟨h1, h2⟩, rfl⟩
    · rintro ⟨N, x, ⟨h1, h2⟩, rfl⟩
      exact ⟨x.2, h1, h2⟩
  rw [e]
  refine MeasurableSet.iUnion fun N => IsClosed.measurableSet ?_
  have : CompactSpace (closedBall (0 : ℂ) N) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 (N : ℝ))
  refine isClosedMap_fst_of_compactSpace _ ?_
  have hy : Continuous fun x : (Curve × ℂ × ℝ) × closedBall (0 : ℂ) N => (x.2 : ℂ) := continuous_subtype_val.comp continuous_snd
  exact (N78_1Small.isClosed_mem_trace.preimage (continuous_fst.fst.prodMk (OnePoint.continuous_coe.comp hy))).inter
    (isClosed_le (continuous_fst.snd.fst.dist hy) continuous_fst.snd.snd)

theorem measurable_near_at (u : ℂ) (r : ℝ) : MeasurableSet {c : Curve | Near c u r} :=
  (measurable_id.prodMk measurable_const : Measurable fun c : Curve => (c, u, r)) measurable_near

/-- **Geometrically small expectations.** -/
theorem geo_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : ℕ → Ω → ℝ≥0∞} (hV : ∀ n, AEMeasurable (V n) μ) {D ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (h : ∀ n, ∫⁻ ω, V n ω ∂μ ≤ ENNReal.ofReal (D * (ρ ^ n * ρ ^ n))) : ∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ ∀ n, V n ω ≤ ENNReal.ofReal (S * ρ ^ n) := by
  have hp : ∀ n : ℕ, 0 < ρ ^ n := fun n => pow_pos hρ n
  have h1 : ∫⁻ ω, ∑' n, ENNReal.ofReal ((ρ ^ n)⁻¹) * V n ω ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hV n).const_mul _]
    have h2 : ∀ n, ∫⁻ ω, ENNReal.ofReal ((ρ ^ n)⁻¹) * V n ω ∂μ ≤ ENNReal.ofReal (max D 0 * ρ ^ n) := fun n => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (h n) _).trans ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 (hp n).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : (ρ ^ n)⁻¹ * (D * (ρ ^ n * ρ ^ n)) = D * ρ ^ n := by have := (hp n).ne'; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hp n).le
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (le_max_right _ _) (hp n).le) ((summable_geometric_of_lt_one hρ.le hρ1).mul_left _)]
    exact ENNReal.ofReal_ne_top
  have h3 := ae_lt_top' (AEMeasurable.tsum fun n => (hV n).const_mul _) h1
  filter_upwards [h3] with ω h4
  refine ⟨(∑' n, ENNReal.ofReal ((ρ ^ n)⁻¹) * V n ω).toReal, ENNReal.toReal_nonneg, fun n => ?_⟩
  have h5 := ENNReal.le_tsum (f := fun n => ENNReal.ofReal ((ρ ^ n)⁻¹) * V n ω) n
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h4.ne]
  calc V n ω = ENNReal.ofReal ((ρ ^ n)⁻¹) * V n ω * ENNReal.ofReal (ρ ^ n) := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 (hp n).le), inv_mul_cancel₀ (hp n).ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_left h5 _

/-- **A bound at the widths `4 ^ (-n)`.** -/
theorem power_of_geo {W : ℝ → ℝ≥0∞} (hW : Monotone W) (hW1 : W 1 ≠ ⊤) {D β : ℝ} (hD : 0 ≤ D) (hβ : 0 < β) {n₀ : ℕ}
    (h : ∀ n ≥ n₀, W ((1 / 4) ^ n) ≤ ENNReal.ofReal (D * ((1 / 2 : ℝ) ^ n) ^ β)) :
    ∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, W ε ≤ ENNReal.ofReal (C * ε ^ α) := by
  set M := (W 1).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have h2 : ∀ n : ℕ, ((1 / 2 : ℝ) ^ n) ^ β = ((1 / 4 : ℝ) ^ n) ^ (β / 2) := fun n => by
    have : (1 / 4 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ (2 : ℝ) := by
      rw [Real.rpow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this, ← Real.rpow_mul (by positivity)]; ring_nf
  refine ⟨β / 2, D * 4 ^ (β / 2) + M * (4 ^ n₀) ^ (β / 2), by positivity, fun ε hε => ?_⟩
  have hε' : 0 ≤ ε ^ (β / 2) := Real.rpow_nonneg hε.1.le _
  obtain ⟨n, h3, h4⟩ := exists_nat_pow_near_of_lt_one hε.1 hε.2 (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num)
  rw [add_mul]
  rcases le_or_gt n₀ n with h5 | h5
  · refine (hW h4).trans ((h n h5).trans (ENNReal.ofReal_le_ofReal ?_))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [h2, mul_assoc, ← Real.mul_rpow (by norm_num) hε.1.le]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) hD
    rw [pow_succ] at h3; linarith
  · refine (hW hε.2).trans ?_
    rw [← ENNReal.ofReal_toReal hW1]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [mul_assoc, ← Real.mul_rpow (by positivity) hε.1.le]
    refine le_mul_of_one_le_right hM (Real.one_le_rpow ?_ (by positivity))
    have h6 : (1 / 4 : ℝ) ^ n₀ ≤ ε := (pow_le_pow_of_le_one (by norm_num) (by norm_num) h5).trans h3.le
    calc (1 : ℝ) = 4 ^ n₀ * (1 / 4) ^ n₀ := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

end IGBlueprint.Lib.N78_Mot
