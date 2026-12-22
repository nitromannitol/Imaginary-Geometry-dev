import IGBlueprint.Lib.ExtBeffaraSums

/-!
# Miller–Wu, intersection dimension: second moments of a random family on a grid
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

theorem sum_neg_rpow {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-σ) ≤ (n : ℝ) ^ (1 - σ) / (1 - σ) := by
  have hp : 0 < 1 - σ := by linarith
  induction n with
  | zero => simp [Real.zero_rpow hp.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (n : ℝ) ^ (1 - σ) ≤ ((n : ℝ) + 1) ^ (1 - σ) - (1 - σ) * ((n : ℝ) + 1) ^ (-σ) := by
      have h3 := _root_.rpow_one_add_le_one_add_mul_self (s := -1 / ((n : ℝ) + 1)) (by
        rw [le_div_iff₀ hn]; nlinarith) hp.le (by linarith)
      have h4 : 1 + -1 / ((n : ℝ) + 1) = (n : ℝ) / (n + 1) := by field_simp; ring
      rw [h4, Real.div_rpow n.cast_nonneg hn.le, div_le_iff₀ (by positivity)] at h3
      refine h3.trans (le_of_eq ?_)
      have h5 : ((n : ℝ) + 1) ^ (-σ) = ((n : ℝ) + 1) ^ (1 - σ) / (n + 1) := by
        rw [show -σ = (1 - σ) - 1 by ring, Real.rpow_sub_one hn.ne']
      rw [h5]; field_simp; ring
    have h6 : ((n : ℝ) + 1) ^ (-σ) ≤ (((n : ℝ) + 1) ^ (1 - σ) - (n : ℝ) ^ (1 - σ)) / (1 - σ) := by
      rw [le_div_iff₀ hp]; linarith
    push_cast
    calc _ ≤ (n : ℝ) ^ (1 - σ) / (1 - σ) + (((n : ℝ) + 1) ^ (1 - σ) - (n : ℝ) ^ (1 - σ)) / (1 - σ) :=
          add_le_add ih h6
      _ = _ := by ring

/-- A symmetric kernel summed over the grid. -/
theorem sum_kernel {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {n i : ℕ} (hi : i < n) :
    ∑ j ∈ Finset.range n, (if i = j then 0 else f ((i : ℤ) - j).natAbs) ≤
      2 * ∑ k ∈ Finset.range n, f (k + 1) := by
  have h1 : Finset.range n = Finset.range i ∪ ({i} ∪ Finset.Ico (i + 1) n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
  have hd1 : Disjoint (Finset.range i) ({i} ∪ Finset.Ico (i + 1) n) := by
    rw [Finset.disjoint_left]
    intro j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
  have hd2 : Disjoint ({i} : Finset ℕ) (Finset.Ico (i + 1) n) := by simp
  have e1 : ∑ j ∈ Finset.range i, (if i = j then 0 else f ((i : ℤ) - j).natAbs) =
      ∑ k ∈ Finset.range i, f (k + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [ite_eq_right (by omega)]
    congr 1; omega
  have e2 : ∑ j ∈ Finset.Ico (i + 1) n, (if i = j then 0 else f ((i : ℤ) - j).natAbs) =
      ∑ k ∈ Finset.range (n - (i + 1)), f (k + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (by omega)]
    congr 1; omega
  have hm : ∀ m ≤ n, ∑ k ∈ Finset.range m, f (k + 1) ≤ ∑ k ∈ Finset.range n, f (k + 1) := fun m hm =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun k _ _ => hf _
  calc ∑ j ∈ Finset.range n, (if i = j then 0 else f ((i : ℤ) - j).natAbs)
      = ∑ k ∈ Finset.range i, f (k + 1) + (0 + ∑ k ∈ Finset.range (n - (i + 1)), f (k + 1)) := by
        conv_lhs => rw [h1]
        rw [Finset.sum_union hd1, Finset.sum_union hd2, e1, e2]
        simp
    _ ≤ _ := by linarith [hm i hi.le, hm (n - (i + 1)) (by omega)]

theorem sum_grid {σ ℓ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) (hℓ : 0 < ℓ) {n i : ℕ} (hi : i < n) :
    ∑ j ∈ Finset.range n, (if i = j then 0 else |((i : ℝ) - j) * ℓ| ^ (-σ)) ≤
      2 * (ℓ ^ (-σ) * ((n : ℝ) ^ (1 - σ) / (1 - σ))) := by
  have h := sum_kernel (f := fun k : ℕ => ((k : ℝ) * ℓ) ^ (-σ)) (fun k => by positivity) hi
  have e : ∀ j : ℕ, ((((i : ℤ) - j).natAbs : ℕ) : ℝ) * ℓ = |((i : ℝ) - j) * ℓ| := fun j => by
    rw [abs_mul, abs_of_pos hℓ, Nat.cast_natAbs]; push_cast; rfl
  simp only [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have e2 : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) * ℓ) ^ (-σ) = ℓ ^ (-σ) * ((k : ℝ) + 1) ^ (-σ) := fun k => by
    push_cast; rw [Real.mul_rpow (by positivity) hℓ.le, mul_comm]
  simp only [e2, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_neg_rpow h0 h1 n) (by positivity)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Second moments of a random family on a grid.** -/
theorem rand_fam [IsProbabilityMeasure P] {A₁ A₂ C₃ c s₁ σ₀ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hC₃ : 0 < C₃) (hc : 0 < c) (hs : 0 ≤ s₁) (hσ : 0 ≤ σ₀) (hsσ : s₁ + σ₀ < 1) :
    ∃ p c₀ L₀ : ℝ, 0 < p ∧ 0 < c₀ ∧ 0 < L₀ ∧ ∀ (n : ℕ) (ℓ β : ℝ) (w : ℕ → Ω → ℝ) (e : ℕ → ℕ → Ω → ℝ),
      0 < ℓ → 1 / 2 ≤ n * ℓ → n * ℓ ≤ 1 → 0 ≤ β → β ≤ 1 →
      (∀ i, Measurable (w i)) → (∀ i ω, 0 ≤ w i ω) → (∀ i ω, w i ω ≤ β) →
      (∀ i j, Measurable (e i j)) → (∀ i j ω, 1 ≤ e i j ω) →
      (∀ i < n, ENNReal.ofReal (A₁ * (c * ℓ)) ≤ ∫⁻ ω, ENNReal.ofReal (w i ω) ∂P) →
      (∀ i < n, ∫⁻ ω, ENNReal.ofReal (w i ω) ∂P ≤ ENNReal.ofReal (A₂ * (c * ℓ))) →
      (∀ i < n, ∀ j < n, i ≠ j → ∫⁻ ω, ENNReal.ofReal (w i ω * w j ω * e i j ω) ∂P ≤
        ENNReal.ofReal (C₃ * (c * ℓ) ^ 2 * |((i : ℝ) - j) * ℓ| ^ (-s₁))) →
      ∃ G : Set Ω, MeasurableSet G ∧ ENNReal.ofReal p ≤ P G ∧ ∀ ω ∈ G,
        c₀ ≤ ∑ i ∈ Finset.range n, w i ω ∧
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if i = j then 0 else
          w i ω * w j ω * e i j ω * |((i : ℝ) - j) * ℓ| ^ (-σ₀)) ≤ L₀ ∧
        ∑ i ∈ Finset.range n, w i ω ^ 2 ≤ β * L₀ := by
  set C : ℝ := 2 * C₃ * c ^ 2 * 2 ^ (s₁ + σ₀) / (1 - (s₁ + σ₀)) + A₂ * c with hC
  have h1s : 0 < 1 - (s₁ + σ₀) := by linarith
  have hC0 : 0 < C := by positivity
  set b := A₁ * c / 2 with hb
  have hb0 : 0 < b := by positivity
  set L := 1 * (4 * C / b) ^ 2 with hL
  have hL0 : 0 < L := by positivity
  refine ⟨b ^ 2 / (16 * 1 * C), b / 2, L + 1, by positivity, by positivity, by positivity, ?_⟩
  intro n ℓ β w e hℓ hn1 hn2 hβ hβ1 hwm hw0 hwβ hem he1 h1 h2 h3
  set y := c * ℓ with hy
  have hy0 : 0 < y := by positivity
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hn1; norm_num at hn1
    · exact_mod_cast h
  have hyn : c / 2 ≤ n * y ∧ n * y ≤ c := by
    constructor <;> rw [hy] <;> nlinarith
  let F : ℕ → ℕ → Ω → ℝ := fun i j ω => if i = j then 0 else
    w i ω * w j ω * e i j ω * |((i : ℝ) - j) * ℓ| ^ (-σ₀)
  have hF0 : ∀ i j ω, 0 ≤ F i j ω := fun i j ω => by
    have := hw0 i ω
    have := hw0 j ω
    have := zero_le_one.trans (he1 i j ω)
    simp only [F]; split_ifs <;> positivity
  have hFm : ∀ i j, Measurable (F i j) := fun i j => by
    simp only [F]; split_ifs
    · exact measurable_const
    · exact (((hwm i).mul (hwm j)).mul (hem i j)).mul_const _
  let Z : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, w i ω
  let En : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j ω
  have hZm : Measurable Z := Finset.measurable_fun_sum _ fun i _ => hwm i
  have hEm : Measurable En := Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => hFm i j
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => Finset.sum_nonneg fun i _ => hw0 i ω
  have hE0 : ∀ ω, 0 ≤ En ω := fun ω => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hF0 i j ω
  have hdg : ∀ ω, ∑ i ∈ Finset.range n, w i ω ^ 2 ≤ β * Z ω := fun ω => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (hwβ i ω) (hw0 i ω)
  have hsq : ∀ ω, Z ω ^ 2 ≤ En ω + β * Z ω := fun ω => by
    refine le_trans ?_ (add_le_add_right (hdg ω) _)
    simp only [Z, En]
    rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have e1 : w i ω ^ 2 = ∑ j ∈ Finset.range n, if i = j then w i ω ^ 2 else 0 := by
      rw [Finset.sum_ite_eq, ite_eq_left hi]
    rw [e1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · subst hij; simp only [F, ↓reduceIte, zero_add, pow_two, le_refl]
    · simp only [F, hij, ↓reduceIte, add_zero]
      have hww := mul_nonneg (hw0 i ω) (hw0 j ω)
      have h4 : 1 ≤ |((i : ℝ) - j) * ℓ| ^ (-σ₀) := by
        have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
        have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
        have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
        have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
        refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.2 (mul_ne_zero
          (sub_ne_zero.2 (Nat.cast_injective.ne hij)) hℓ.ne')) ?_ (neg_nonpos.2 hσ)
        rw [abs_mul, abs_of_pos hℓ]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hℓ.le) hn2
        rw [abs_le]; constructor <;> linarith
      calc w i ω * w j ω ≤ w i ω * w j ω * e i j ω := le_mul_of_one_le_right hww (he1 i j ω)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hww (zero_le_one.trans (he1 i j ω))) h4
  -- the expectations
  have i1 : ENNReal.ofReal b ≤ ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P := by
    simp only [Z]
    simp_rw [ENNReal.ofReal_sum_of_nonneg fun i (_ : i ∈ Finset.range n) => hw0 i _]
    rw [lintegral_finsetSum _ fun i _ => (hwm i).ennreal_ofReal]
    refine le_trans ?_ (Finset.sum_le_sum fun i hi => h1 i (Finset.mem_range.1 hi))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hn0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hb]; nlinarith [hyn.1]
  have i2 : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P ≤ ENNReal.ofReal (A₂ * c) := by
    simp only [Z]
    simp_rw [ENNReal.ofReal_sum_of_nonneg fun i (_ : i ∈ Finset.range n) => hw0 i _]
    rw [lintegral_finsetSum _ fun i _ => (hwm i).ennreal_ofReal]
    refine (Finset.sum_le_sum fun i hi => h2 i (Finset.mem_range.1 hi)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hn0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [hyn.2]
  have i3 : ∫⁻ ω, ENNReal.ofReal (En ω) ∂P ≤
      ENNReal.ofReal (2 * C₃ * c ^ 2 * 2 ^ (s₁ + σ₀) / (1 - (s₁ + σ₀))) := by
    simp only [En]
    simp_rw [ENNReal.ofReal_sum_of_nonneg fun i (_ : i ∈ Finset.range n) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.range n) => hF0 i j _]
    simp_rw [ENNReal.ofReal_sum_of_nonneg fun j (_ : j ∈ Finset.range n) => hF0 _ j _]
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => (hFm i j).ennreal_ofReal]
    set Kc := C₃ * y ^ 2 with hKc
    have hKc0 : 0 ≤ Kc := by positivity
    have key : ∀ i ∈ Finset.range n, ∫⁻ ω, ∑ j ∈ Finset.range n, ENNReal.ofReal (F i j ω) ∂P ≤
        ENNReal.ofReal (Kc * (2 * (ℓ ^ (-(s₁ + σ₀)) * ((n : ℝ) ^ (1 - (s₁ + σ₀)) / (1 - (s₁ + σ₀)))))) := by
      intro i hi
      rw [lintegral_finsetSum _ fun j _ => (hFm i j).ennreal_ofReal]
      refine le_trans (Finset.sum_le_sum (g := fun j => ENNReal.ofReal (Kc *
        (if i = j then 0 else |((i : ℝ) - j) * ℓ| ^ (-(s₁ + σ₀))))) fun j hj => ?_) ?_
      · by_cases hij : i = j
        · simp [F, hij]
        · simp only [F, hij, ↓reduceIte]
          have hpos : 0 < |((i : ℝ) - j) * ℓ| := abs_pos.2 (mul_ne_zero
            (sub_ne_zero.2 (Nat.cast_injective.ne hij)) hℓ.ne')
          simp_rw [ENNReal.ofReal_mul' (Real.rpow_nonneg hpos.le (-σ₀))]
          rw [lintegral_mul_const _ (show Measurable fun ω => ENNReal.ofReal (w i ω * w j ω * e i j ω) from
            (((hwm i).mul (hwm j)).mul (hem i j)).ennreal_ofReal)]
          refine (mul_le_mul' (h3 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij) le_rfl).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [neg_add, Real.rpow_add hpos]; ring
      · rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by split_ifs <;> positivity, ← Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (sum_grid (by linarith) hsσ hℓ (Finset.mem_range.1 hi)) hKc0)
    refine (Finset.sum_le_sum key).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hn0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    set s := s₁ + σ₀ with hsd
    have e3 : (n : ℝ) * (Kc * (2 * (ℓ ^ (-s) * ((n : ℝ) ^ (1 - s) / (1 - s))))) =
        2 * C₃ * (n * y) ^ 2 * ((n : ℝ) * ℓ) ^ (-s) / (1 - s) := by
      rw [Real.mul_rpow hn0.le hℓ.le, hKc, show (1 - s) = -s + 1 by ring, Real.rpow_add_one hn0.ne']
      ring
    rw [e3]
    have e4 : ((n : ℝ) * ℓ) ^ (-s) ≤ 2 ^ s := by
      have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hn1 (neg_nonpos.2 (by linarith : 0 ≤ s))
      refine this.trans (le_of_eq ?_)
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
    have e5 : (n * y) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hyn.2 2
    gcongr
  have hEE : Measurable fun ω => ENNReal.ofReal (En ω + β * Z ω) :=
    (hEm.add (hZm.const_mul β)).ennreal_ofReal
  have hmom := ExtBeffara.second_moment (P := P) (Z := fun ω => ENNReal.ofReal (Z ω))
    (E := fun ω => ENNReal.ofReal (En ω + β * Z ω)) hZm.ennreal_ofReal hEE one_pos hC0 hb0
    (fun ω => by
      rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_pow (hZ0 ω)]
      exact ENNReal.ofReal_le_ofReal (hsq ω)) i1 (by
      refine (lintegral_mono (g := fun ω => ENNReal.ofReal (En ω) + ENNReal.ofReal (Z ω)) fun ω => ?_).trans ?_
      · beta_reduce
        rw [← ENNReal.ofReal_add (hE0 ω) (hZ0 ω)]
        exact ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_of_le_one_left (hZ0 ω) hβ1) _)
      · rw [lintegral_add_left hEm.ennreal_ofReal, hC, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add i3 i2)
  refine ⟨_, (measurableSet_le measurable_const hZm.ennreal_ofReal).inter
    (measurableSet_le hEE measurable_const), hmom, fun ω hω => ?_⟩
  obtain ⟨g1, g2⟩ := hω
  have g1' : b / 2 ≤ Z ω := (ENNReal.ofReal_le_ofReal_iff (hZ0 ω)).1 g1
  have g2' : En ω + β * Z ω ≤ L := (ENNReal.ofReal_le_ofReal_iff hL0.le).1 g2
  have g3 : 0 ≤ β * Z ω := mul_nonneg hβ (hZ0 ω)
  have g4 : Z ω ≤ L + 1 := by nlinarith [hsq ω, sq_nonneg (Z ω - 1)]
  exact ⟨g1', by linarith, (hdg ω).trans (mul_le_mul_of_nonneg_left g4 hβ)⟩

end IGBlueprint.Lib.ExtMillerWu
