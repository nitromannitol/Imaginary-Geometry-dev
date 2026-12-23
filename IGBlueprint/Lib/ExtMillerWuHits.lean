import IGBlueprint.Lib.ExtMillerWuPt

/-!
# Miller–Wu, intersection dimension: weighted hits of finitely many intervals
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtMillerWu

/-- The indicator with values in `ℝ`. -/
def ii {Ω : Type*} (H : Set Ω) (ω : Ω) : ℝ := if ω ∈ H then 1 else 0

section moment

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
theorem ii_nonneg (H : Set Ω) (ω : Ω) : 0 ≤ ii H ω := by unfold ii; split_ifs <;> norm_num

omit mΩ in
theorem ii_sq (H : Set Ω) (ω : Ω) : ii H ω * ii H ω = ii H ω := by unfold ii; split_ifs <;> norm_num

omit mΩ in
theorem ii_inter (H H' : Set Ω) (ω : Ω) : ii H ω * ii H' ω = ii (H ∩ H') ω := by
  unfold ii
  by_cases h1 : ω ∈ H <;> by_cases h2 : ω ∈ H' <;> simp [h1, h2]

theorem measurable_ii {H : Set Ω} (hH : MeasurableSet H) : Measurable (ii H) :=
  Measurable.ite hH measurable_const measurable_const

theorem integrable_ii [IsFiniteMeasure P] {H : Set Ω} (hH : MeasurableSet H) :
    Integrable (ii H) P :=
  Integrable.of_bound (measurable_ii hH).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    unfold ii; split_ifs <;> norm_num)

theorem integral_ii {H : Set Ω} (hH : MeasurableSet H) : ∫ ω, ii H ω ∂P = P.real H := by
  have : ii H = H.indicator fun _ => (1 : ℝ) := by ext ω; simp [ii, indicator]
  rw [this, integral_indicator_const _ hH, smul_eq_mul, mul_one]

/-- The weight of the hits. -/
def yS (T : Finset ℕ) (H : ℕ → Set Ω) (v : ℕ → ℝ) (ω : Ω) : ℝ := ∑ i ∈ T, v i * ii (H i) ω

/-- The energy of the hits. -/
def eS (T : Finset ℕ) (H : ℕ → Set Ω) (v : ℕ → ℝ) (e : ℕ → ℕ → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, (if i = j then 0 else v i * v j * e i j) * ii (H i ∩ H j) ω

/-- The diagonal of the hits. -/
def dS (T : Finset ℕ) (H : ℕ → Set Ω) (v : ℕ → ℝ) (ω : Ω) : ℝ := ∑ i ∈ T, v i ^ 2 * ii (H i) ω

/-- **Second moment method for weighted hits.** -/
theorem hit_moment [IsProbabilityMeasure P] {T : Finset ℕ} {H : ℕ → Set Ω} {v : ℕ → ℝ}
    {e : ℕ → ℕ → ℝ} (hH : ∀ i ∈ T, MeasurableSet (H i)) (hv : ∀ i ∈ T, 0 ≤ v i)
    (he : ∀ i j, 1 ≤ e i j) {μ K ε V : ℝ} (hμ : 0 < μ) (hK : 0 < K) (hε : 0 < ε) (hV : K + ε ≤ V)
    (h1 : μ ≤ ∑ i ∈ T, v i * P.real (H i))
    (h2 : ∑ i ∈ T, ∑ j ∈ T, (if i = j then 0 else v i * v j * e i j) * P.real (H i ∩ H j) ≤ K)
    (h3 : ∑ i ∈ T, v i ^ 2 * P.real (H i) ≤ ε) :
    μ ^ 2 / (8 * V) ≤ P.real {ω | μ / 2 ≤ yS T H v ω ∧
      eS T H v e ω ≤ 16 * K * V / μ ^ 2 ∧ dS T H v ω ≤ 16 * V / μ ^ 2 * ε} := by
  set G := {ω | μ / 2 ≤ yS T H v ω ∧ eS T H v e ω ≤ 16 * K * V / μ ^ 2 ∧
    dS T H v ω ≤ 16 * V / μ ^ 2 * ε} with hG
  have m1 : Measurable (yS T H v) := Finset.measurable_fun_sum _ fun i hi =>
    (measurable_ii (hH i hi)).const_mul _
  have m2 : Measurable (eS T H v e) := Finset.measurable_fun_sum _ fun i hi =>
    Finset.measurable_fun_sum _ fun j hj => (measurable_ii ((hH i hi).inter (hH j hj))).const_mul _
  have m3 : Measurable (dS T H v) := Finset.measurable_fun_sum _ fun i hi =>
    (measurable_ii (hH i hi)).const_mul _
  have hGm : MeasurableSet G := (measurableSet_le measurable_const m1).inter
    ((measurableSet_le m2 measurable_const).inter (measurableSet_le m3 measurable_const))
  have i1 : Integrable (yS T H v) P := integrable_finsetSum _ fun i hi =>
    (integrable_ii (hH i hi)).const_mul _
  have i2 : Integrable (eS T H v e) P := integrable_finsetSum _ fun i hi =>
    integrable_finsetSum _ fun j hj => (integrable_ii ((hH i hi).inter (hH j hj))).const_mul _
  have i3 : Integrable (dS T H v) P := integrable_finsetSum _ fun i hi =>
    (integrable_ii (hH i hi)).const_mul _
  have e1 : ∫ ω, yS T H v ω ∂P = ∑ i ∈ T, v i * P.real (H i) := by
    unfold yS
    rw [integral_finsetSum _ fun i hi => (integrable_ii (hH i hi)).const_mul _]
    exact Finset.sum_congr rfl fun i hi => by rw [integral_const_mul, integral_ii (hH i hi)]
  have e2 : ∫ ω, eS T H v e ω ∂P =
      ∑ i ∈ T, ∑ j ∈ T, (if i = j then 0 else v i * v j * e i j) * P.real (H i ∩ H j) := by
    unfold eS
    rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
      (integrable_ii ((hH i hi).inter (hH j hj))).const_mul _]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun j hj => (integrable_ii ((hH i hi).inter (hH j hj))).const_mul _]
    exact Finset.sum_congr rfl fun j hj => by
      rw [integral_const_mul, integral_ii ((hH i hi).inter (hH j hj))]
  have e3 : ∫ ω, dS T H v ω ∂P = ∑ i ∈ T, v i ^ 2 * P.real (H i) := by
    unfold dS
    rw [integral_finsetSum _ fun i hi => (integrable_ii (hH i hi)).const_mul _]
    exact Finset.sum_congr rfl fun i hi => by rw [integral_const_mul, integral_ii (hH i hi)]
  have y0 : ∀ ω, 0 ≤ yS T H v ω := fun ω => Finset.sum_nonneg fun i hi =>
    mul_nonneg (hv i hi) (ii_nonneg _ _)
  have c0 : ∀ i ∈ T, ∀ j ∈ T, 0 ≤ (if i = j then 0 else v i * v j * e i j) := fun i hi j hj => by
    have := hv i hi
    have := hv j hj
    have : 0 ≤ e i j := zero_le_one.trans (he i j)
    split_ifs <;> positivity
  have E0 : ∀ ω, 0 ≤ eS T H v e ω := fun ω => Finset.sum_nonneg fun i hi =>
    Finset.sum_nonneg fun j hj => mul_nonneg (c0 i hi j hj) (ii_nonneg _ _)
  have d0 : ∀ ω, 0 ≤ dS T H v ω := fun ω => Finset.sum_nonneg fun i hi =>
    mul_nonneg (sq_nonneg _) (ii_nonneg _ _)
  have sq : ∀ ω, yS T H v ω ^ 2 ≤ eS T H v e ω + dS T H v ω := fun ω => by
    unfold yS eS dS
    rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have : v i ^ 2 * ii (H i) ω = ∑ j ∈ T, if i = j then v i ^ 2 * ii (H i) ω else 0 := by
      rw [Finset.sum_ite_eq, ite_eq_left hi]
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, zero_mul, zero_add]
      have := ii_sq (H i) ω
      refine le_of_eq ?_
      linear_combination (v i ^ 2) * this
    · simp only [hij, ↓reduceIte, add_zero]
      rw [← ii_inter]
      have a1 := mul_nonneg (mul_nonneg (hv i hi) (hv j hj)) (mul_nonneg (ii_nonneg (H i) ω)
        (ii_nonneg (H j) ω))
      have := mul_le_mul_of_nonneg_left (he i j) a1
      linarith
  have hV0 : 0 < V := by linarith
  set p := μ ^ 2 / (4 * V) with hp
  have hp0 : 0 < p := by positivity
  have M1 : 16 * K * V / μ ^ 2 = 4 * K / p := by rw [hp]; field_simp; ring
  have M2 : 16 * V / μ ^ 2 * ε = 4 * ε / p := by rw [hp]; field_simp; ring
  set t := 2 * V / μ with ht
  have ht0 : 0 < t := by positivity
  have main : ∀ ω, yS T H v ω ≤ μ / 2 + t / 2 * (ii G ω + p / (4 * K) * eS T H v e ω +
      p / (4 * ε) * dS T H v ω) + 1 / (2 * t) * (eS T H v e ω + dS T H v ω) := fun ω => by
    have r1 : 0 ≤ p / (4 * K) * eS T H v e ω := mul_nonneg (by positivity) (E0 ω)
    have r2 : 0 ≤ p / (4 * ε) * dS T H v ω := mul_nonneg (by positivity) (d0 ω)
    have r3 := mul_le_mul_of_nonneg_left (sq ω) (show 0 ≤ 1 / (2 * t) by positivity)
    have r4 : 0 ≤ 1 / (2 * t) * yS T H v ω ^ 2 := by positivity
    have r5 := ii_nonneg G ω
    by_cases hy : μ / 2 ≤ yS T H v ω
    · have r6 : 1 ≤ ii G ω + p / (4 * K) * eS T H v e ω + p / (4 * ε) * dS T H v ω := by
        by_cases hω : ω ∈ G
        · have : ii G ω = 1 := by simp [ii, hω]
          linarith
        · have : ¬ (eS T H v e ω ≤ 4 * K / p ∧ dS T H v ω ≤ 4 * ε / p) := fun h =>
            hω ⟨hy, by rw [M1]; exact h.1, by rw [M2]; exact h.2⟩
          rcases not_and_or.1 this with h | h
          · push Not at h
            have := mul_le_mul_of_nonneg_left h.le (show 0 ≤ p / (4 * K) by positivity)
            have e : p / (4 * K) * (4 * K / p) = 1 := by field_simp
            linarith
          · push Not at h
            have := mul_le_mul_of_nonneg_left h.le (show 0 ≤ p / (4 * ε) by positivity)
            have e : p / (4 * ε) * (4 * ε / p) = 1 := by field_simp
            linarith
      have r7 := mul_le_mul_of_nonneg_left r6 (show 0 ≤ t / 2 by positivity)
      have r8 : yS T H v ω ≤ t / 2 + 1 / (2 * t) * yS T H v ω ^ 2 := by
        have := sq_nonneg (yS T H v ω - t)
        have e : t / 2 + 1 / (2 * t) * yS T H v ω ^ 2 - yS T H v ω =
          1 / (2 * t) * (yS T H v ω - t) ^ 2 := by field_simp; ring
        have : 0 ≤ 1 / (2 * t) * (yS T H v ω - t) ^ 2 := by positivity
        linarith
      linarith
    · push Not at hy
      have : 0 ≤ t / 2 * (ii G ω + p / (4 * K) * eS T H v e ω + p / (4 * ε) * dS T H v ω) := by
        positivity
      linarith
  have j1 : Integrable (fun ω => t / 2 * (ii G ω + p / (4 * K) * eS T H v e ω +
      p / (4 * ε) * dS T H v ω)) P :=
    (((integrable_ii hGm).add (i2.const_mul _)).add (i3.const_mul _)).const_mul _
  have j2 : Integrable (fun ω => 1 / (2 * t) * (eS T H v e ω + dS T H v ω)) P :=
    (i2.add i3).const_mul _
  have I := integral_mono i1 (((integrable_const (μ / 2)).add j1).add j2) main
  have I2 : ∫ ω, (((fun _ : Ω => μ / 2) + fun ω : Ω => t / 2 * (ii G ω + p / (4 * K) * eS T H v e ω +
      p / (4 * ε) * dS T H v ω)) + fun ω : Ω => 1 / (2 * t) * (eS T H v e ω + dS T H v ω)) ω ∂P =
      μ / 2 + t / 2 * (P.real G + p / (4 * K) * ∫ ω, eS T H v e ω ∂P +
        p / (4 * ε) * ∫ ω, dS T H v ω ∂P) +
        1 / (2 * t) * (∫ ω, eS T H v e ω ∂P + ∫ ω, dS T H v ω ∂P) := by
    have j3 : Integrable (fun ω => p / (4 * K) * eS T H v e ω) P := i2.const_mul _
    have j4 : Integrable (fun ω => p / (4 * ε) * dS T H v ω) P := i3.const_mul _
    have j5 : Integrable (fun ω => ii G ω + p / (4 * K) * eS T H v e ω) P := (integrable_ii hGm).add j3
    rw [integral_add' ((integrable_const _).add j1) j2, integral_add' (integrable_const _) j1,
      integral_const_mul, integral_const_mul, integral_add i2 i3, integral_add j5 j4,
      integral_add (integrable_ii hGm) j3, integral_const_mul, integral_const_mul,
      integral_ii hGm]
    simp
  rw [I2, e1] at I
  rw [← e2] at h2
  rw [← e3] at h3
  set IE := ∫ ω, eS T H v e ω ∂P
  set ID := ∫ ω, dS T H v ω ∂P
  have k1 : p / (4 * K) * IE ≤ p / 4 := by
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have k2 : p / (4 * ε) * ID ≤ p / 4 := by
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have k3 : 1 / (2 * t) * (IE + ID) ≤ μ / 4 := by
    refine (mul_le_mul_of_nonneg_left (show IE + ID ≤ V by linarith) (by positivity)).trans
      (le_of_eq ?_)
    rw [ht]; field_simp; ring
  have k4 : t / 2 * (P.real G + p / (4 * K) * IE + p / (4 * ε) * ID) ≤
      t / 2 * (P.real G + p / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k5 : μ / 4 = t / 2 * p := by rw [ht, hp]; field_simp
  have k6 : t / 2 * p ≤ t / 2 * (P.real G + p / 2) := by linarith
  have k7 := le_of_mul_le_mul_left k6 (by positivity)
  have : μ ^ 2 / (8 * V) = p / 2 := by rw [hp]; field_simp; ring
  rw [this]
  linarith

end moment

end IGBlueprint.Lib.ExtMillerWu
