import IGBlueprint.Lib.MathlibAll

/-!
# Node 10.1: summation by parts for the coefficient bounds

IG.tex 3579-3582. The coefficients of the drift of `W` are weighted mark sums
`Σ ρ_i t_i` with weights `t_i = U/(V_i - W) ∈ [0, 1]` that decrease with the position `x_i` of the
mark (the images `V_i` increase with `x_i`), and `t_i = 1` for the marks at `0`. The cumulative
sums `cum z = Σ_{x_i ≤ z} ρ_i` are bounded. Writing `t_i = ∫₀¹ 1[s ≤ t_i] ds`, the weighted sum is
`∫₀¹ Σ_{s ≤ t_i} ρ_i ds`, and for each `s` the set `{i : s ≤ t_i}` is an initial segment
`{i : x_i ≤ z}` of the marks (`layer_eq`), so its sum is a cumulative sum.

* `sum_weight_le`: `cum z ≤ B` for every `z ≥ 0` gives `Σ ρ_i t_i ≤ B` (the bound `p ≤ B`).
* `sum_weight_ge`: `cum z ≥ r` for `z < X` and `cum z ≥ m` for `z ≥ X`, with `t_i ≤ τ` for the
  marks at `x_i ≥ X`, give `Σ ρ_i t_i ≥ r - max(r - m, 0) τ` (the bound `q ≥ r - C U/(P₂ - W)`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N10_1

/-- The indicator `1[s ≤ t]`. -/
def ind (t s : ℝ) : ℝ := (Iic t).indicator (fun _ => (1 : ℝ)) s

theorem ind_apply (t s : ℝ) : ind t s = if s ≤ t then 1 else 0 := by
  unfold ind
  by_cases h : s ≤ t
  · rw [indicator_of_mem (show s ∈ Iic t from h), if_pos h]
  · rw [indicator_of_notMem (show s ∉ Iic t from h), if_neg h]

theorem ind_nonneg (t s : ℝ) : 0 ≤ ind t s := by
  rw [ind_apply]
  split_ifs <;> norm_num

theorem integrableOn_const_Ioc (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ioc (0 : ℝ) 1) :=
  (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem integrableOn_ind (t : ℝ) : IntegrableOn (fun s => ind t s) (Ioc (0 : ℝ) 1) :=
  (integrableOn_const_Ioc 1).indicator measurableSet_Iic

theorem volume_real_Ioc01 : volume.real (Ioc (0 : ℝ) 1) = 1 := by
  rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem integral_ind {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ s in Ioc (0 : ℝ) 1, ind t s = t := by
  have e : ∫ s in Ioc (0 : ℝ) 1, ind t s =
      ∫ s in Ioc (0 : ℝ) 1, (Iic t).indicator (fun _ => (1 : ℝ)) s := rfl
  rw [e, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have e2 : Iic t ∩ Ioc (0 : ℝ) 1 = Ioc 0 t := by
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans ht1⟩
  rw [e2, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith), sub_zero]

theorem integral_const_Ioc (c : ℝ) : ∫ _ in Ioc (0 : ℝ) 1, c = c := by
  rw [setIntegral_const, volume_real_Ioc01, one_smul]

/-- A weighted sum as an integral of layer sums. -/
theorem sum_eq_integral {n : ℕ} (ρ t : Fin n → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) :
    ∑ i, ρ i * t i = ∫ s in Ioc (0 : ℝ) 1, ∑ i, ρ i * ind (t i) s := by
  rw [integral_finset_sum Finset.univ fun i _ => (integrableOn_ind (t i)).const_mul (ρ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_ind (ht0 i) (ht1 i)]

/-- **A layer is an initial segment of the marks.** For `s ∈ (0, 1]` the layer sum
`Σ_{s ≤ t_i} ρ_i` is a cumulative sum `Σ_{x_i ≤ z} ρ_i` at some `z ≥ 0`, and if `z` reaches a
level `X > 0` beyond which all weights are at most `τ`, then `s ≤ τ`. -/
theorem layer_eq {n : ℕ} (x t ρ : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hanti : ∀ i j, x i ≤ x j → t j ≤ t i) (h1 : ∀ i, x i = 0 → t i = 1) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ z, 0 ≤ z ∧
      (∑ i, ρ i * ind (t i) s = ∑ i ∈ Finset.univ.filter (fun i => x i ≤ z), ρ i) ∧
      ∀ X τ : ℝ, (∀ i, X ≤ x i → t i ≤ τ) → 0 < X → X ≤ z → s ≤ τ := by
  have hsum : ∑ i, ρ i * ind (t i) s = ∑ i ∈ Finset.univ.filter (fun i => s ≤ t i), ρ i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ind_apply]
    split_ifs <;> ring
  rcases (Finset.univ.filter (fun i => s ≤ t i)).eq_empty_or_nonempty with hE | hne
  · refine ⟨0, le_rfl, ?_, fun X τ _ hX hXz => absurd hXz (not_le.2 hX)⟩
    rw [hsum, hE, Finset.sum_empty]
    have h0 : Finset.univ.filter (fun i => x i ≤ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      have hx : x i = 0 := le_antisymm hi (hx0 i)
      have hiA : i ∈ Finset.univ.filter (fun i => s ≤ t i) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h1 i hx]; exact hs1⟩
      rw [hE] at hiA
      exact Finset.notMem_empty i hiA
    rw [h0, Finset.sum_empty]
  · obtain ⟨k, hkA, hk⟩ := (Finset.univ.filter (fun i => s ≤ t i)).exists_max_image x hne
    have hk' : s ≤ t k := (Finset.mem_filter.1 hkA).2
    refine ⟨x k, hx0 k, ?_, fun X τ hτ _ hXz => hk'.trans (hτ k hXz)⟩
    rw [hsum]
    have hset : Finset.univ.filter (fun i => s ≤ t i) =
        Finset.univ.filter (fun i => x i ≤ x k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        exact hk i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      · intro hi
        exact hk'.trans (hanti i k hi)
    rw [hset]

/-- **Upper bound by summation by parts** (the bound `p ≤ B`). -/
theorem sum_weight_le {n : ℕ} (x t ρ : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hanti : ∀ i j, x i ≤ x j → t j ≤ t i) (h1 : ∀ i, x i = 0 → t i = 1)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) {B : ℝ}
    (hB : ∀ z, 0 ≤ z → ∑ i ∈ Finset.univ.filter (fun i => x i ≤ z), ρ i ≤ B) :
    ∑ i, ρ i * t i ≤ B := by
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ∑ i, ρ i * ind (t i) s ≤ B := by
    intro s hs
    obtain ⟨z, hz0, heq, -⟩ := layer_eq x t ρ hx0 hanti h1 hs.1 hs.2
    rw [heq]
    exact hB z hz0
  have hint : IntegrableOn (fun s => ∑ i, ρ i * ind (t i) s) (Ioc (0 : ℝ) 1) :=
    integrable_finset_sum _ fun i _ => (integrableOn_ind (t i)).const_mul (ρ i)
  have hmono := setIntegral_mono_on hint (integrableOn_const_Ioc B) measurableSet_Ioc hpt
  rw [← sum_eq_integral ρ t ht0 ht1, integral_const_Ioc] at hmono
  exact hmono

/-- **Lower bound by summation by parts** (the bound `q ≥ r - C U/(P₂ - W)`). -/
theorem sum_weight_ge {n : ℕ} (x t ρ : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hanti : ∀ i j, x i ≤ x j → t j ≤ t i) (h1 : ∀ i, x i = 0 → t i = 1)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) {X τ r m : ℝ} (hX : 0 < X) (hτ0 : 0 ≤ τ)
    (hτ : ∀ i, X ≤ x i → t i ≤ τ)
    (hr : ∀ z, 0 ≤ z → z < X → r ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≤ z), ρ i)
    (hm : ∀ z, X ≤ z → m ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≤ z), ρ i) :
    r - max (r - m) 0 * τ ≤ ∑ i, ρ i * t i := by
  set C := max (r - m) 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hτ' : ∀ i, X ≤ x i → t i ≤ min τ 1 := fun i hi => le_min (hτ i hi) (ht1 i)
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, r - C * ind (min τ 1) s ≤ ∑ i, ρ i * ind (t i) s := by
    intro s hs
    obtain ⟨z, hz0, heq, hzX⟩ := layer_eq x t ρ hx0 hanti h1 hs.1 hs.2
    rw [heq]
    by_cases hzx : z < X
    · have h := hr z hz0 hzx
      have h' := mul_nonneg hC0 (ind_nonneg (min τ 1) s)
      linarith
    · have hXz : X ≤ z := not_lt.1 hzx
      have hsτ := hzX X (min τ 1) hτ' hX hXz
      rw [ind_apply, if_pos hsτ, mul_one]
      have h := hm z hXz
      have h' : r - m ≤ C := le_max_left _ _
      linarith
  have hint1 : IntegrableOn (fun s => r - C * ind (min τ 1) s) (Ioc (0 : ℝ) 1) :=
    (integrableOn_const_Ioc r).sub ((integrableOn_ind (min τ 1)).const_mul C)
  have hint2 : IntegrableOn (fun s => ∑ i, ρ i * ind (t i) s) (Ioc (0 : ℝ) 1) :=
    integrable_finset_sum _ fun i _ => (integrableOn_ind (t i)).const_mul (ρ i)
  have hmono := setIntegral_mono_on hint1 hint2 measurableSet_Ioc hpt
  have hL : ∫ s in Ioc (0 : ℝ) 1, (r - C * ind (min τ 1) s) = r - C * min τ 1 := by
    rw [integral_sub (integrableOn_const_Ioc r) ((integrableOn_ind (min τ 1)).const_mul C),
      integral_const_Ioc, integral_const_mul,
      integral_ind (le_min hτ0 zero_le_one) (min_le_right _ _)]
  rw [hL, ← sum_eq_integral ρ t ht0 ht1] at hmono
  have hmin : C * min τ 1 ≤ C * τ := mul_le_mul_of_nonneg_left (min_le_left _ _) hC0
  linarith

end IGBlueprint.Lib.N10_1
