import IGBlueprint.Lib.N26_2V

/-!
# Node 26.2, the local log bounds (E1)

The scale bound `ae_scale_bound` with the variance bound `var_bump` gives, on a compact `L`, almost
surely `|f z| ≤ α + β n` at clearance `2 δ₀ 2⁻ⁿ` from `K`. Choosing `n ≈ log₂(δ₀ / dist(z, K))`
gives the logarithmic bound (S); the compacts `Lₖ = B̄(0, k) \ thickening (1/(k+1)) Uᶜ` exhaust the
compact subsets of `U`, and a countable intersection gives (E1).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N26_2

open IGBlueprint

theorem logBound_mono {f : ℂ → ℝ} {L L' K : Set ℂ} (h : logBound f L' K) (hL : L ⊆ L') :
    logBound f L K :=
  let ⟨C, hC, hb⟩ := h
  ⟨C, hC, fun z hz => hb z ⟨hL hz.1, hz.2⟩⟩

/-- **(S) Choice of scale.** -/
theorem logBound_of_scale {f : ℂ → ℝ} {L K : Set ℂ} (hK : IsClosed K) {δ₀ α β : ℝ} {N : ℕ}
    (hδ₀ : 0 < δ₀)
    (h : ∀ n ≥ N, ∀ z ∈ L, (∀ w ∈ K, 2 * (δ₀ * (1 / 2) ^ n) < dist z w) → |f z| ≤ α + β * n) :
    logBound f L K := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set l := Real.log (2 * δ₀) with hl
  set A := |α| + |β| * (N + 1 + |l| / Real.log 2) with hA
  set B := |β| / Real.log 2 with hB
  have hA0 : 0 ≤ A := add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _)
    (add_nonneg (by positivity) (div_nonneg (abs_nonneg _) hl2.le)))
  have hB0 : 0 ≤ B := div_nonneg (abs_nonneg _) hl2.le
  refine ⟨max 1 (max A B), lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz => ?_⟩
  set X := max 0 (-Real.log (infDist z K)) with hXd
  have hX : 0 ≤ X := le_max_left _ _
  have key : |f z| ≤ A + B * X := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · have hb := h N le_rfl z hz.1 (by simp [hKe])
      have h1 : α + β * N ≤ |α| + |β| * N := add_le_add (le_abs_self _)
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))
      have h2 : |β| * N ≤ |β| * (N + 1 + |l| / Real.log 2) :=
        mul_le_mul_of_nonneg_left (by
          have := div_nonneg (abs_nonneg l) hl2.le
          linarith) (abs_nonneg _)
      have h3 := mul_nonneg hB0 hX
      linarith
    · have hd : 0 < infDist z K := (hK.notMem_iff_infDist_pos hKne).1 hz.2
      set d := infDist z K with hdd
      set t := (l - Real.log d) / Real.log 2 with ht
      have hkt : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one t
      set k : ℕ := ⌊t⌋₊ + 1 with hk
      have hk2 : 2 * δ₀ < d * 2 ^ k := by
        have h1 : l - Real.log d < k * Real.log 2 := by
          rw [ht, div_lt_iff₀ hl2] at hkt
          exact hkt
        have h2 : Real.log (2 * δ₀) < Real.log (d * 2 ^ k) := by
          rw [Real.log_mul hd.ne' (by positivity), Real.log_pow, ← hl]
          linarith
        exact (Real.log_lt_log_iff (by positivity) (by positivity)).1 h2
      have hclear : ∀ w ∈ K, 2 * (δ₀ * (1 / 2) ^ (N + k)) < dist z w := by
        intro w hw
        have h1 : (1 / 2 : ℝ) ^ (N + k) ≤ (1 / 2) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h2 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
        have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
        have h3 : 2 * δ₀ * (1 / 2) ^ k < d := by
          have := mul_lt_mul_of_pos_right hk2 hp
          nlinarith
        have h4 : d ≤ dist z w := infDist_le_dist_of_mem hw
        nlinarith
      have hb := h (N + k) (by omega) z hz.1 hclear
      push_cast at hb
      have hfl : (⌊t⌋₊ : ℝ) ≤ max t 0 := by
        rcases le_or_gt 0 t with h0 | h0
        · exact (Nat.floor_le h0).trans (le_max_left _ _)
        · rw [Nat.floor_of_nonpos h0.le]; simp
      have ht' : max t 0 ≤ (|l| + X) / Real.log 2 := by
        apply max_le
        · rw [ht]
          refine div_le_div_of_nonneg_right ?_ hl2.le
          have : -Real.log d ≤ X := le_max_right _ _
          linarith [le_abs_self l]
        · exact div_nonneg (add_nonneg (abs_nonneg _) hX) hl2.le
      have hkle : (k : ℝ) ≤ 1 + |l| / Real.log 2 + X / Real.log 2 := by
        rw [hk]
        push_cast
        rw [add_div] at ht'
        linarith
      have h1 : α + β * (N + k) ≤ |α| + |β| * (N + k) := add_le_add (le_abs_self _)
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      have h2 : |β| * (N + k) ≤ |β| * (N + 1 + |l| / Real.log 2 + X / Real.log 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have e : |β| * (N + 1 + |l| / Real.log 2 + X / Real.log 2) = (A - |α|) + B * X := by
        rw [hA, hB]; ring
      linarith
  have hAC : A ≤ max 1 (max A B) := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B ≤ max 1 (max A B) := (le_max_right _ _).trans (le_max_right _ _)
  have := mul_le_mul_of_nonneg_right hBC hX
  nlinarith

/-! ### The exhausting compacts -/

/-- `Lₖ = B̄(0, k) \ thickening (1/(k+1)) Uᶜ`. -/
def Lk (U : Window) (k : ℕ) : Set ℂ :=
  closedBall (0 : ℂ) k \ thickening (1 / ((k : ℝ) + 1)) (points U)ᶜ

theorem isCompact_Lk (U : Window) (k : ℕ) : IsCompact (Lk U k) :=
  (isCompact_closedBall _ _).diff isOpen_thickening

theorem cthickening_Lk_subset (U : Window) (k : ℕ) :
    cthickening (2 * (1 / (4 * ((k : ℝ) + 1)))) (Lk U k) ⊆ points U := by
  intro z' hz'
  by_contra hzU
  have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have h1 : ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ infEDist z' (Lk U k) := by
    refine le_infEDist.2 fun z hz => ?_
    have hz2 : ¬ infEDist z (points U)ᶜ < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      fun h => hz.2 (mem_thickening_iff_infEDist_lt.2 h)
    rw [not_lt] at hz2
    exact hz2.trans ((infEDist_le_edist_of_mem hzU).trans_eq (edist_comm _ _))
  have h2 := h1.trans (mem_cthickening_iff.1 hz')
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have e : 2 * (1 / (4 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) / 2 := by
    field_simp <;> ring
  rw [e] at h2
  linarith

theorem subset_Lk {U : Window} {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ points U) :
    ∃ k : ℕ, L ⊆ Lk U k := by
  obtain ⟨δ, hδ, hδU⟩ := hL.exists_thickening_subset_open U.isOpen hLU
  obtain ⟨r, hr⟩ := hL.isBounded.subset_closedBall 0
  obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hδ
  refine ⟨max ⌈r⌉₊ k₂, fun z hz => ⟨?_, fun hzt => ?_⟩⟩
  · have h0 := hr hz
    rw [mem_closedBall] at h0 ⊢
    have h1 : r ≤ ⌈r⌉₊ := Nat.le_ceil r
    have h2 : (⌈r⌉₊ : ℝ) ≤ ((max ⌈r⌉₊ k₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    linarith
  · have hle : 1 / (((max ⌈r⌉₊ k₂ : ℕ) : ℝ) + 1) ≤ δ := by
      refine le_trans ?_ hk₂.le
      exact one_div_le_one_div_of_le (by positivity)
        (by have : (k₂ : ℝ) ≤ ((max ⌈r⌉₊ k₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
            linarith)
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 (thickening_mono hle _ hzt)
    exact hw (hδU (mem_thickening_iff.2 ⟨z, hz, by rw [dist_comm]; exact hzw⟩))

/-- **(E1)**: the local log bounds, almost surely for every compact subset of `U`. -/
theorem E1 {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {U : Window}
    {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ} {m : ℂ → ℝ} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ K x ⊆ points U ∧ HarmonicDist (M x) (points U \ K x)) :
    ∀ᵐ x ∂P, ∀ L ⊆ points U, IsCompact L → logBound (hvalue (M x)) L (K x) := by
  have hk : ∀ k : ℕ, ∀ᵐ x ∂P, logBound (hvalue (M x)) (Lk U k) (K x) := by
    intro k
    have hδ₀ : (0 : ℝ) < 1 / (4 * ((k : ℝ) + 1)) := by positivity
    obtain ⟨V₀, V₁, hV⟩ := var_bump U hU (isCompact_Lk U k) hδ₀ (cthickening_Lk_subset U k)
    filter_upwards [ae_scale_bound G hm hP hC hK (isCompact_Lk U k) hδ₀
      (cthickening_Lk_subset U k) hV, hK] with x hx hKx
    obtain ⟨α, β, N, hN⟩ := hx
    exact logBound_of_scale hKx.1.isClosed hδ₀ hN
  filter_upwards [ae_all_iff.2 hk] with x hx L hLU hL
  obtain ⟨k, hkL⟩ := subset_Lk hL hLU
  exact logBound_mono (hx k) hkL

end IGBlueprint.Lib.N26_2
