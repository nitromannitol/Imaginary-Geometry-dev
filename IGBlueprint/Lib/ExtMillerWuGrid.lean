import IGBlueprint.Lib.ExtBeffaraSums

/-!
# Miller–Wu, boundary dimension: second moment for hits on a grid
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

section det

/-- Dyadic decomposition of a sum. -/
theorem sum_dyadic (f : ℕ → ℝ≥0∞) (Q : ℕ) :
    ∑ k ∈ Finset.Ico 1 (2 ^ Q), f k = ∑ q ∈ Finset.range Q, ∑ k ∈ Finset.Ico (2 ^ q) (2 * 2 ^ q), f k := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ, mul_comm (2 ^ Q) 2]
    exact (Finset.sum_Ico_consecutive f Nat.one_le_two_pow (by omega)).symm

/-- A geometric sum over the dyadic scales up to `N`. -/
theorem geom_dyadic {e : ℝ} (he : 0 < e) {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ Finset.range (Nat.log 2 N + 1), ((2 ^ q : ℕ) : ℝ) ^ e ≤
      2 ^ e / (2 ^ e - 1) * (N : ℝ) ^ e := by
  have hr : 1 < (2 : ℝ) ^ e := Real.one_lt_rpow one_lt_two he
  have h1 : ∀ q : ℕ, ((2 ^ q : ℕ) : ℝ) ^ e = ((2 : ℝ) ^ e) ^ q := fun q => by
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two, mul_comm]
  have h2 : ((2 : ℝ) ^ e) ^ Nat.log 2 N ≤ (N : ℝ) ^ e := by
    rw [← h1]
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ he.le
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  simp only [h1]
  rw [geom_sum_eq hr.ne', div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  rw [pow_succ]
  nlinarith [Real.rpow_pos_of_pos two_pos e]

end det

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The number of hits. -/
def cnt (H : ℕ → Set Ω) (N : ℕ) (ω : Ω) : ℝ≥0∞ := ∑ i ∈ Finset.Icc 1 N, (H i).indicator 1 ω

/-- The weight of a pair at distance `k`. -/
def wt (γ : ℝ) (N k : ℕ) : ℝ := ((N : ℝ) / (max 1 k : ℕ)) ^ γ

/-- The energy of the hits. -/
def enr (γ : ℝ) (H : ℕ → Set Ω) (N : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range (N + 1),
    ENNReal.ofReal (wt γ N k) * (H i ∩ H (i + k)).indicator 1 ω

theorem measurable_cnt {H : ℕ → Set Ω} (hH : ∀ i, 1 ≤ i → MeasurableSet (H i)) (N : ℕ) :
    Measurable (cnt H N) :=
  Finset.measurable_fun_sum _ fun i hi => measurable_one.indicator (hH i (Finset.mem_Icc.1 hi).1)

theorem measurable_enr (γ : ℝ) {H : ℕ → Set Ω} (hH : ∀ i, 1 ≤ i → MeasurableSet (H i)) (N : ℕ) :
    Measurable (enr γ H N) :=
  Finset.measurable_fun_sum _ fun i hi => Finset.measurable_fun_sum _ fun k _ =>
    (measurable_one.indicator ((hH i (Finset.mem_Icc.1 hi).1).inter
      (hH _ (by have := (Finset.mem_Icc.1 hi).1; omega)))).const_mul _

theorem one_le_wt {γ : ℝ} (hγ : 0 < γ) {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) : 1 ≤ wt γ N k := by
  refine Real.one_le_rpow ?_ hγ.le
  rw [one_le_div (by exact_mod_cast (le_max_left 1 k))]
  exact_mod_cast max_le hN hk

omit mΩ in
/-- **Pairs count.** Any sub-collection of hits has square at most twice its number of ordered pairs. -/
theorem sq_card_le (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    (S.card : ℝ≥0∞) ^ 2 ≤ 2 * ∑ i ∈ S, ∑ k ∈ Finset.range (N + 1),
      if i + k ∈ S then (1 : ℝ≥0∞) else 0 := by
  classical
  have h1 : ∀ i ∈ S, ∑ k ∈ Finset.range (N + 1), (if i + k ∈ S then (1 : ℝ≥0∞) else 0) =
      ∑ j ∈ S, if i ≤ j then (1 : ℝ≥0∞) else 0 := fun i hi => by
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
    congr 1
    refine Finset.card_bij (fun k _ => i + k) (fun k hk => ?_) (fun a _ b _ h => by omega)
      (fun j hj => ?_)
    · rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.2, by omega⟩
    · rw [Finset.mem_filter] at hj
      have := Finset.mem_Icc.1 (hS hj.1)
      exact ⟨j - i, by
        rw [Finset.mem_filter, Finset.mem_range, Nat.add_sub_cancel' hj.2]
        exact ⟨by omega, hj.1⟩, Nat.add_sub_cancel' hj.2⟩
  rw [Finset.sum_congr rfl h1, two_mul]
  nth_rewrite 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have h2 : (S.card : ℝ≥0∞) ^ 2 = ∑ i ∈ S, ∑ j ∈ S, (1 : ℝ≥0∞) := by
    simp [sq]
  rw [h2]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_total i j with h | h <;> simp [h]

omit mΩ in
open Classical in
theorem cnt_eq (H : ℕ → Set Ω) (N : ℕ) (ω : Ω) :
    cnt H N ω = (((Finset.Icc 1 N).filter fun i => ω ∈ H i).card : ℝ≥0∞) := by
  rw [cnt, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ω ∈ H i <;> simp [h]

omit mΩ in
theorem cnt_sq_le {γ : ℝ} (hγ : 0 < γ) (H : ℕ → Set Ω) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    cnt H N ω ^ 2 ≤ 2 * enr γ H N ω := by
  classical
  rw [cnt_eq]
  refine (sq_card_le _ (Finset.filter_subset _ _)).trans ?_
  gcongr
  rw [enr, Finset.sum_filter]
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs with h1
  · refine Finset.sum_le_sum fun k hk => ?_
    split_ifs with h2
    · rw [indicator_of_mem (Set.mem_inter h1 (Finset.mem_filter.1 h2).2), Pi.one_apply, mul_one,
        ENNReal.one_le_ofReal]
      exact one_le_wt hγ hN (by have := Finset.mem_range.1 hk; omega)
    · exact zero_le
  · exact zero_le

/-- The good event: many hits with bounded energy. -/
def Gd (α γ c L : ℝ) (H : ℕ → Set Ω) (N : ℕ) : Set Ω :=
  {ω | ENNReal.ofReal (c * (N : ℝ) ^ (1 - α)) ≤ cnt H N ω ∧
    enr γ H N ω ≤ ENNReal.ofReal (L * ((N : ℝ) ^ (1 - α)) ^ 2)}

theorem measurableSet_Gd (α γ c L : ℝ) {H : ℕ → Set Ω} (hH : ∀ i, 1 ≤ i → MeasurableSet (H i))
    (N : ℕ) : MeasurableSet (Gd α γ c L H N) :=
  (measurableSet_le measurable_const (measurable_cnt hH N)).inter
    (measurableSet_le (measurable_enr γ hH N) measurable_const)

/-- **Second moment on the grid.** -/
theorem grid_moment [IsProbabilityMeasure P] {α γ c C : ℝ} (hγ : 0 < γ)
    (hγα : γ < 1 - α) (hc : 0 < c) (hC : 0 < C) :
    ∃ L p : ℝ, 0 < L ∧ 0 < p ∧ ∀ (N : ℕ) (H : ℕ → Set Ω), 1 ≤ N →
      (∀ i, 1 ≤ i → MeasurableSet (H i)) →
      (∀ i ∈ Finset.Icc 1 N, ENNReal.ofReal (c * (N : ℝ) ^ (-α)) ≤ P (H i)) →
      (∀ i ∈ Finset.Icc 1 N, P (H i) ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-α))) →
      (∀ i ∈ Finset.Icc 1 N, ∀ m : ℕ, 1 ≤ m → m ≤ N → ∑ k ∈ Finset.Ico m (2 * m), P (H i ∩ H (i + k))
        ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-α) * (m : ℝ) ^ (1 - α))) →
      ENNReal.ofReal p ≤ P (Gd α γ (c / 2) L H N) := by
  set e := 1 - α - γ with he
  have he0 : 0 < e := by linarith
  set A : ℝ := 2 ^ e / (2 ^ e - 1) with hA
  have hA0 : 0 < A := by
    have := Real.one_lt_rpow one_lt_two he0
    have h2 := Real.rpow_pos_of_pos two_pos e
    exact div_pos h2 (by linarith)
  set D : ℝ := C * (1 + A) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨2 * (4 * D / c) ^ 2, c ^ 2 / (16 * 2 * D), by positivity, by positivity,
    fun N H hN hHm hl hu hs => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set X := (N : ℝ) ^ (1 - α) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hN0 _
  have hXN : (N : ℝ) * (N : ℝ) ^ (-α) = X := by
    rw [hX, sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
  have hi1 : ∀ {i}, i ∈ Finset.Icc 1 N → 1 ≤ i := fun hi => (Finset.mem_Icc.1 hi).1
  -- first moment
  have m1 : ENNReal.ofReal (c * X) ≤ ∫⁻ ω, cnt H N ω ∂P := by
    simp only [cnt]
    rw [lintegral_finsetSum _ fun i hi => measurable_one.indicator (hHm i (hi1 hi))]
    rw [Finset.sum_congr rfl fun i hi => lintegral_indicator_one (hHm i (hi1 hi))]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hl)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0.le, ← hXN]
    congr 1; ring
  -- energy
  have m2 : ∫⁻ ω, enr γ H N ω ∂P ≤ ENNReal.ofReal (D * X ^ 2) := by
    have hHH : ∀ i ∈ Finset.Icc 1 N, ∀ k, MeasurableSet (H i ∩ H (i + k)) := fun i hi k =>
      (hHm i (hi1 hi)).inter (hHm _ (by have := hi1 hi; omega))
    have h1 : ∀ i ∈ Finset.Icc 1 N, ∫⁻ ω, ∑ k ∈ Finset.range (N + 1),
        ENNReal.ofReal (wt γ N k) * (H i ∩ H (i + k)).indicator 1 ω ∂P ≤
        ENNReal.ofReal (D * ((N : ℝ) ^ (-α) * X)) := fun i hi => by
      rw [lintegral_finsetSum _ fun k _ => (measurable_one.indicator (hHH i hi k)).const_mul _]
      rw [Finset.sum_congr rfl fun k _ => by
        rw [lintegral_const_mul _ (measurable_one.indicator (hHH i hi k)),
          lintegral_indicator_one (hHH i hi k)]]
      set f : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (wt γ N k) * P (H i ∩ H (i + k)) with hf
      have s0 : ∑ k ∈ Finset.range (N + 1), f k = f 0 + ∑ k ∈ Finset.Ico 1 (N + 1), f k := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have s1 : f 0 ≤ ENNReal.ofReal (C * ((N : ℝ) ^ (-α) * X)) := by
        have e1 : wt γ N 0 = (N : ℝ) ^ γ := by simp [wt]
        simp only [hf, e1, add_zero, inter_self]
        refine (mul_le_mul_right (hu i hi) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (N : ℝ) ^ γ ≤ X := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        have h3 := mul_le_mul_of_nonneg_left this (show 0 ≤ C * (N : ℝ) ^ (-α) by positivity)
        linarith
      have s2 : ∑ k ∈ Finset.Ico 1 (N + 1), f k ≤ ENNReal.ofReal (C * A * ((N : ℝ) ^ (-α) * X)) := by
        have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self one_lt_two N
        refine (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt hlt))).trans ?_
        rw [sum_dyadic]
        have h2 : ∀ q ∈ Finset.range (Nat.log 2 N + 1),
            ∑ k ∈ Finset.Ico (2 ^ q) (2 * 2 ^ q), f k ≤
            ENNReal.ofReal (C * (N : ℝ) ^ (-α) * (N : ℝ) ^ γ * ((2 ^ q : ℕ) : ℝ) ^ e) := fun q hq => by
          have hq1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
          have hqN : 2 ^ q ≤ N := (Nat.pow_le_pow_right two_pos
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq))).trans (Nat.pow_log_le_self 2 (by omega))
          have hq0 : (0 : ℝ) < (2 ^ q : ℕ) := by exact_mod_cast hq1
          have h3 : ∀ k ∈ Finset.Ico (2 ^ q) (2 * 2 ^ q), f k ≤
              ENNReal.ofReal (((N : ℝ) / (2 ^ q : ℕ)) ^ γ) * P (H i ∩ H (i + k)) := fun k hk => by
            have hk1 := (Finset.mem_Ico.1 hk).1
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
            refine div_le_div_of_nonneg_left hN0.le hq0 ?_
            exact_mod_cast hk1.trans (le_max_right 1 k)
          refine (Finset.sum_le_sum h3).trans ?_
          rw [← Finset.mul_sum]
          refine (mul_le_mul_right (hs i hi _ hq1 hqN) _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [Real.div_rpow hN0.le hq0.le, show (1 - α) = γ + e by rw [he]; ring,
            Real.rpow_add hq0]
          have := (Real.rpow_pos_of_pos hq0 γ).ne'
          field_simp
        refine (Finset.sum_le_sum h2).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => by positivity, ← Finset.mul_sum]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_left (geom_dyadic he0 hN) (by positivity)).trans (le_of_eq ?_)
        have : X = (N : ℝ) ^ γ * (N : ℝ) ^ e := by
          rw [← Real.rpow_add hN0, hX]; congr 1; rw [he]; ring
        rw [this, hA]; ring
      rw [s0]
      refine (add_le_add s1 s2).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; rw [hD]; ring
    simp only [enr]
    rw [lintegral_finsetSum _ fun i hi => Finset.measurable_fun_sum _ fun k _ =>
      (measurable_one.indicator (hHH i hi k)).const_mul _]
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0.le]
    congr 1; rw [← hXN]; ring
  -- normalize
  have hr0 : 0 < X⁻¹ := inv_pos.2 hX0
  have h := ExtBeffara.second_moment (P := P) (Z := fun ω => ENNReal.ofReal X⁻¹ * cnt H N ω)
    (E := fun ω => ENNReal.ofReal (X⁻¹ ^ 2) * enr γ H N ω) ((measurable_cnt hHm N).const_mul _)
    ((measurable_enr γ hHm N).const_mul _) (M := 2) (C := D) (c := c) two_pos hD0 hc
    (fun ω => by
      rw [mul_pow, ← ENNReal.ofReal_pow hr0.le]
      refine (mul_le_mul_right (cnt_sq_le hγ H hN ω) _).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_ofNat]; ring)
    (by
      rw [lintegral_const_mul _ (measurable_cnt hHm N)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_right m1 _)
      rw [← ENNReal.ofReal_mul hr0.le]; congr 1; field_simp)
    (by
      rw [lintegral_const_mul _ (measurable_enr γ hHm N)]
      refine (mul_le_mul_right m2 _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp)
  refine h.trans (measure_mono fun ω hω => ?_)
  have hXX : ENNReal.ofReal X * ENNReal.ofReal X⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hX0.le, mul_inv_cancel₀ hX0.ne', ENNReal.ofReal_one]
  have hXX2 : ENNReal.ofReal (X ^ 2) * ENNReal.ofReal (X⁻¹ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hX0.ne', one_pow,
      ENNReal.ofReal_one]
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_right hω.1 (ENNReal.ofReal X)
    rw [← mul_assoc, hXX, one_mul, ← ENNReal.ofReal_mul hX0.le] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  · have := mul_le_mul_right hω.2 (ENNReal.ofReal (X ^ 2))
    rw [← mul_assoc, hXX2, one_mul, ← ENNReal.ofReal_mul (by positivity)] at this
    refine this.trans (le_of_eq ?_)
    congr 1; ring

end IGBlueprint.Lib.ExtMillerWu
