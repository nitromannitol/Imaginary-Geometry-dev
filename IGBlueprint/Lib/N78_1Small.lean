import IGBlueprint.Curves

/-! Sets whose neighbourhoods have area at most a power of their width (for `thin_trace`, node 78.1), and the
countable form of such a bound for a monotone quantity. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_1Small

/-- The neighbourhoods of `S` have area at most a power of their width. -/
def ThinSet (S : Set ℂ) : Prop :=
  ∃ α C : ℝ, 0 < α ∧ 0 ≤ C ∧
    ∀ ε ∈ Ioc (0 : ℝ) 1, volume (cthickening ε S) ≤ ENNReal.ofReal (C * ε ^ α)

theorem small_mono {S T : Set ℂ} (h : S ⊆ T) (hT : ThinSet T) : ThinSet S := by
  obtain ⟨α, C, hα, hC, hb⟩ := hT
  exact ⟨α, C, hα, hC, fun ε hε => (measure_mono (cthickening_subset_of_subset ε h)).trans (hb ε hε)⟩

theorem small_empty : ThinSet ∅ :=
  ⟨1, 0, one_pos, le_rfl, fun ε _ => by simp [cthickening_empty]⟩

theorem small_union {S T : Set ℂ} (hS : ThinSet S) (hT : ThinSet T) : ThinSet (S ∪ T) := by
  obtain ⟨α, C, hα, hC, hb⟩ := hS
  obtain ⟨β, D, hβ, hD, hd⟩ := hT
  refine ⟨min α β, C + D, lt_min hα hβ, add_nonneg hC hD, fun ε hε => ?_⟩
  have h1 : ε ^ α ≤ ε ^ min α β := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (min_le_left _ _)
  have h2 : ε ^ β ≤ ε ^ min α β := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (min_le_right _ _)
  rw [cthickening_union, add_mul,
    ENNReal.ofReal_add (mul_nonneg hC (Real.rpow_nonneg hε.1.le _)) (mul_nonneg hD (Real.rpow_nonneg hε.1.le _))]
  exact (measure_union_le _ _).trans (add_le_add
    ((hb ε hε).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 hC)))
    ((hd ε hε).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 hD))))

/-- A power bound at all small widths, on a bounded set, is enough. -/
theorem thinSet_of_eventually {S : Set ℂ} (hS : Bornology.IsBounded S) {δ α C : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hC : 0 ≤ C) (h : ∀ ε ∈ Ioc (0 : ℝ) 1, ε ≤ δ → volume (cthickening ε S) ≤ ENNReal.ofReal (C * ε ^ α)) :
    ThinSet S := by
  set V : ℝ := (volume (cthickening 1 S)).toReal
  have hV : volume (cthickening 1 S) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal hS.cthickening.measure_lt_top.ne).symm
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  have hV0 : 0 ≤ V / δ ^ α := div_nonneg ENNReal.toReal_nonneg hδα.le
  refine ⟨α, C + V / δ ^ α, hα, add_nonneg hC hV0, fun ε hε => ?_⟩
  have hεα : 0 ≤ ε ^ α := Real.rpow_nonneg hε.1.le α
  rcases le_or_gt ε δ with hεδ | hεδ
  · exact (h ε hε hεδ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV0) hεα))
  · refine (measure_mono (cthickening_mono hε.2 S)).trans (hV.le.trans (ENNReal.ofReal_le_ofReal ?_))
    have h1 : V / δ ^ α * δ ^ α ≤ V / δ ^ α * ε ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hεδ.le hα.le) hV0
    rw [div_mul_cancel₀ _ hδα.ne'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hεα)

/-- A neighbourhood bound on a set gives one, up to the area of `K`, for every family `N ε ⊆ K` which is in the
`ε`-neighbourhood of `S` for small `ε`. -/
theorem bound_of_small {S K : Set ℂ} (hK : IsCompact K) (h : ThinSet S) (N : ℝ → Set ℂ) (hNK : ∀ ε, N ε ⊆ K)
    (δ : ℝ) (hδ : 0 < δ) (hN : ∀ ε ∈ Ioc (0 : ℝ) 1, ε ≤ δ → N ε ⊆ cthickening ε S) :
    ∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, volume (N ε) ≤ ENNReal.ofReal (C * ε ^ α) := by
  obtain ⟨α, C, hα, hC, hb⟩ := h
  set V : ℝ := (volume K).toReal
  have hV : volume K = ENNReal.ofReal V := (ENNReal.ofReal_toReal hK.measure_lt_top.ne).symm
  refine ⟨α, C + V / δ ^ α, hα, fun ε hε => ?_⟩
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  have hεα : 0 ≤ ε ^ α := Real.rpow_nonneg hε.1.le α
  have hV0 : 0 ≤ V / δ ^ α := div_nonneg ENNReal.toReal_nonneg hδα.le
  rcases le_or_gt ε δ with hεδ | hεδ
  · exact (measure_mono (hN ε hε hεδ)).trans ((hb ε hε).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV0) hεα)))
  · refine (measure_mono (hNK ε)).trans (hV.le.trans (ENNReal.ofReal_le_ofReal ?_))
    have h1 : V / δ ^ α * δ ^ α ≤ V / δ ^ α * ε ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hεδ.le hα.le) hV0
    rw [div_mul_cancel₀ _ hδα.ne'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hεα)

/-- For a monotone quantity, a power bound is a countable condition. -/
theorem exists_bound_iff (V : ℝ → ℝ≥0∞) (hV : Monotone V) :
    (∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, V ε ≤ ENNReal.ofReal (C * ε ^ α)) ↔
      ∃ α : {q : ℚ // 0 < q}, ∃ C : ℚ, ∀ n : ℕ,
        V (1 / ((n : ℝ) + 1)) ≤ ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)) ^ ((α : ℚ) : ℝ)) := by
  have h1n : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := fun n =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
  constructor
  · rintro ⟨α, C, hα, h⟩
    obtain ⟨q, hq0, hqα⟩ := exists_rat_btwn hα
    obtain ⟨D, hD⟩ := exists_rat_gt (max C 0)
    refine ⟨⟨q, by exact_mod_cast hq0⟩, D, fun n => (h _ (h1n n)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul ((le_max_left _ _).trans hD.le)
      (Real.rpow_le_rpow_of_exponent_ge (h1n n).1 (h1n n).2 hqα.le) (Real.rpow_nonneg (h1n n).1.le _)
      ((le_max_right C 0).trans hD.le)
  · rintro ⟨⟨q, hq⟩, D, h⟩
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    refine ⟨q, max (D : ℝ) 0 * 2 ^ (q : ℝ), hq', fun ε hε => ?_⟩
    set m : ℕ := ⌊1 / ε⌋₊ with hm
    have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hε.1).2 hε.2)
    have hcast : (((m - 1 : ℕ)) : ℝ) + 1 = m := by
      rw [Nat.cast_sub hm1, Nat.cast_one, sub_add_cancel]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hle : (m : ℝ) ≤ 1 / ε := Nat.floor_le (one_div_nonneg.2 hε.1.le)
    have hlt : 1 / ε < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo : ε ≤ 1 / (m : ℝ) := by
      rw [le_div_iff₀ hm0, mul_comm]
      exact (le_div_iff₀ hε.1).1 hle
    have hhi : 1 / (m : ℝ) ≤ 2 * ε := by
      rw [div_le_iff₀ hm0]
      have h2 := (div_lt_iff₀ hε.1).1 hlt
      have h3 : ε ≤ ε * m := le_mul_of_one_le_right hε.1.le (by exact_mod_cast hm1)
      nlinarith
    have hn := h (m - 1)
    rw [hcast] at hn
    refine (hV hlo).trans (hn.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_assoc, ← Real.mul_rpow zero_le_two hε.1.le]
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (one_div_nonneg.2 hm0.le) hhi hq'.le)
      (Real.rpow_nonneg (one_div_nonneg.2 hm0.le) _) (le_max_right _ _)

end IGBlueprint.Lib.N78_1Small
