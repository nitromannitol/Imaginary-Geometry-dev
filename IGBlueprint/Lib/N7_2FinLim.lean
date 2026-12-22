import IGBlueprint.Lib.N7_2FinPot

/-!
# Node 7.2: the limit of the logarithm of the density

`SideLim`: the limit data of one shore. `SideLim.of_scale` produces them from the renormalized
convergence of the marks and of the derivatives; the renormalizing scale cancels because the total
weight is unchanged. `pot_lim` adds the two shores; the mixed terms tend to `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint

variable {ι α : Type} [Fintype ι] {l : Filter α}

/-- The terms of the logarithm of the density inside one shore, with `H` the marks seen from the
driver. -/
def blk (k : ℝ) (ρ ρ' : ι → ℝ) (H L : ι → ℝ) : ℝ :=
  -(∑ i, (hExponent k (ρ' i) - hExponent k (ρ i)) * L i)
  + ∑ i, ∑ j, (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) * Real.log (H i - H j)

/-- The limit of `blk`: `y` the marks and `d` the derivatives in the limit chart. -/
def blkE (k : ℝ) (ρ ρ' y d : ι → ℝ) : ℝ :=
  ∑ i, (hExponent k (ρ' i) - hExponent k (ρ i)) * Real.log (d i)
  + ∑ i, ∑ j, (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) * Real.log (y i - y j)

/-- The total of the scaling exponents vanishes. -/
theorem scale_sum {k : ℝ} {ρ ρ' : ι → ℝ} (hsum : ∑ i, ρ' i = ∑ i, ρ i) :
    ∑ i, (hExponent k (ρ' i) - hExponent k (ρ i)) +
      ∑ i, ∑ j, (if i = j then 0 else (ρ' i * ρ' j - ρ i * ρ j) / (4 * k)) = 0 := by
  have e1 : ∀ i, ∑ j, (if i = j then 0 else (ρ' i * ρ' j - ρ i * ρ j) / (4 * k)) =
      ∑ j, (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) - (ρ' i * ρ' i - ρ i * ρ i) / (4 * k) := fun i => by
    rw [eq_sub_iff_add_eq, show (ρ' i * ρ' i - ρ i * ρ i) / (4 * k) = ∑ j, if i = j then
      (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) else 0 by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [h]
  have e2 : ∑ i, ∑ j, (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) = 0 := by
    have : ∀ i, ∑ j, (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) =
        (ρ' i * ∑ j, ρ j - ρ i * ∑ j, ρ j) / (4 * k) := fun i => by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    simp only [this]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum,
      sub_self, zero_div]
  simp only [e1, Finset.sum_sub_distrib, e2]
  have e3 : ∀ i, hExponent k (ρ' i) - hExponent k (ρ i) =
      (ρ' i * ρ' i - ρ i * ρ i) / (4 * k) + (4 - k) / (4 * k) * (ρ' i - ρ i) := fun i => by
    unfold hExponent; ring
  simp only [← Finset.sum_sub_distrib, e3, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, hsum]
  ring

omit [Fintype ι] in
theorem coef_zero {ρ ρ' : ι → ℝ} {k : ℝ} {i j : ι}
    (h : (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) ≠ 0) : ρ i ≠ ρ' i ∨ ρ j ≠ ρ' j := by
  by_contra hc
  push Not at hc
  exact h (by rw [hc.1, hc.2]; simp)

/-- **The limit inside one shore.** -/
theorem blk_lim {k : ℝ} {ρ ρ' y d : ι → ℝ} {H L : ι → α → ℝ} {lam mu : α → ℝ}
    (hlam : ∀ᶠ t in l, 0 < lam t) (hsum : ∑ i, ρ' i = ∑ i, ρ i)
    (hH : ∀ i, Tendsto (fun t => lam t * H i t + mu t) l (𝓝 (y i)))
    (hy : ∀ i, ρ i ≠ ρ' i → ∀ j, j ≠ i → y i ≠ y j)
    (hd : ∀ i, ρ i ≠ ρ' i → 0 < d i)
    (hL : ∀ i, ρ i ≠ ρ' i → Tendsto (fun t => lam t * Real.exp (-L i t)) l (𝓝 (d i))) :
    Tendsto (fun t => blk k ρ ρ' (fun i => H i t) fun i => L i t) l (𝓝 (blkE k ρ ρ' y d)) := by
  have h1 : ∀ i, Tendsto (fun t => (hExponent k (ρ' i) - hExponent k (ρ i)) *
      Real.log (lam t * Real.exp (-L i t))) l
      (𝓝 ((hExponent k (ρ' i) - hExponent k (ρ i)) * Real.log (d i))) := fun i => by
    by_cases h : ρ i = ρ' i
    · simp only [h, sub_self, zero_mul]; exact tendsto_const_nhds
    · exact ((hL i h).log (hd i h).ne').const_mul _
  have hne : ∀ i j, i ≠ j → (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) ≠ 0 → y i - y j ≠ 0 :=
    fun i j hij hc => by
      rcases coef_zero hc with h | h
      · exact sub_ne_zero.2 (hy i h j (Ne.symm hij))
      · exact sub_ne_zero.2 (hy j h i hij).symm
  have hHd : ∀ i j, Tendsto (fun t => lam t * H i t + mu t - (lam t * H j t + mu t)) l
      (𝓝 (y i - y j)) := fun i j => (hH i).sub (hH j)
  have h2 : ∀ i j, Tendsto (fun t => (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) *
      Real.log (lam t * H i t + mu t - (lam t * H j t + mu t))) l
      (𝓝 ((ρ' i * ρ' j - ρ i * ρ j) / (4 * k) * Real.log (y i - y j))) := fun i j => by
    by_cases hij : i = j
    · subst hij; simp only [sub_self, Real.log_zero, mul_zero]; exact tendsto_const_nhds
    by_cases hc : (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) = 0
    · simp only [hc, zero_mul]; exact tendsto_const_nhds
    · exact ((hHd i j).log (hne i j hij hc)).const_mul _
  have h3 := (tendsto_finsetSum Finset.univ fun i _ => h1 i).add
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => h2 i j)
  refine h3.congr' ?_
  have hev : ∀ᶠ t in l, ∀ i j, i ≠ j → (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) ≠ 0 →
      lam t * H i t + mu t - (lam t * H j t + mu t) ≠ 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i ≠ j ∧ (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) ≠ 0
    · exact ((hHd i j).eventually_ne (hne i j h.1 h.2)).mono fun t ht _ _ => ht
    · exact Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [hlam, hev] with t ht hn
  have e1 : ∀ i, (hExponent k (ρ' i) - hExponent k (ρ i)) *
      Real.log (lam t * Real.exp (-L i t)) = Real.log (lam t) *
        (hExponent k (ρ' i) - hExponent k (ρ i)) -
        (hExponent k (ρ' i) - hExponent k (ρ i)) * L i t := fun i => by
    rw [Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have e2 : ∀ i j, (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) *
      Real.log (lam t * H i t + mu t - (lam t * H j t + mu t)) =
        Real.log (lam t) * (if i = j then 0 else (ρ' i * ρ' j - ρ i * ρ j) / (4 * k)) +
        (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) * Real.log (H i t - H j t) := fun i j => by
    by_cases hij : i = j
    · subst hij; simp
    rw [ite_eq_right hij]
    by_cases hc : (ρ' i * ρ' j - ρ i * ρ j) / (4 * k) = 0
    · simp [hc]
    have h := hn i j hij hc
    have e : lam t * H i t + mu t - (lam t * H j t + mu t) = lam t * (H i t - H j t) := by ring
    rw [e] at h ⊢
    rw [Real.log_mul ht.ne' (right_ne_zero_of_mul h)]
    ring
  simp only [e1, e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have := scale_sum (k := k) hsum
  unfold blk
  simp only [Finset.sum_sub_distrib] at this ⊢
  linear_combination Real.log (lam t) * this

/-- **The terms with one variable shore cancel**, by the unchanged total. -/
theorem bracket_lim {c : ι → ℝ} (hc : ∑ i, c i = 0) {H : ι → α → ℝ} {D K : α → ℝ}
    (hD : ∀ᶠ t in l, 0 < D t) (hK : ∀ᶠ t in l, 0 ≤ K t)
    (hH : ∀ i, c i ≠ 0 → Tendsto (fun t => H i t / D t) l (𝓝 1)) :
    Tendsto (fun t => ∑ i, c i * Real.log (H i t + K t)) l (𝓝 0) := by
  have h1 : ∀ i, c i ≠ 0 → Tendsto (fun t => (H i t + K t) / (D t + K t)) l (𝓝 1) := fun i hi => by
    have hz : Tendsto (fun t => H i t / D t - 1) l (𝓝 0) := by
      simpa using (hH i hi).sub_const 1
    have hz2 : Tendsto (fun t => (H i t / D t - 1) * (D t / (D t + K t))) l (𝓝 0) := by
      refine hz.zero_mul_isBoundedUnder_le ⟨1, ?_⟩
      rw [eventually_map]
      filter_upwards [hD, hK] with t h1 h2
      have : 0 < D t + K t := by linarith
      simp only [Function.comp, Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg h1.le this.le), div_le_one this]
      linarith
    have := hz2.add_const 1
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hD, hK] with t h1 h2
    have : 0 < D t + K t := by linarith
    field_simp
    ring
  have h2 : ∀ i, Tendsto (fun t => c i * Real.log ((H i t + K t) / (D t + K t))) l (𝓝 0) :=
    fun i => by
      by_cases hi : c i = 0
      · simp only [hi, zero_mul]; exact tendsto_const_nhds
      · have := ((h1 i hi).log one_ne_zero).const_mul (c i)
        simpa using this
  have h3 := tendsto_finsetSum Finset.univ fun i _ => h2 i
  simp only [Finset.sum_const_zero] at h3
  refine h3.congr' ?_
  have hev : ∀ᶠ t in l, ∀ i, c i ≠ 0 → (H i t + K t) / (D t + K t) ≠ 0 := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : c i = 0
    · exact Eventually.of_forall fun t h => absurd hi h
    · exact ((h1 i hi).eventually_ne one_ne_zero).mono fun t ht _ => ht
  filter_upwards [hD, hK, hev] with t h1 h2 h3
  have hp : D t + K t ≠ 0 := by linarith
  have e : ∀ i, c i * Real.log ((H i t + K t) / (D t + K t)) =
      c i * Real.log (H i t + K t) - Real.log (D t + K t) * c i := fun i => by
    by_cases hi : c i = 0
    · simp [hi]
    · rw [Real.log_div (left_ne_zero_of_mul (div_eq_mul_inv (H i t + K t) _ ▸ h3 i hi)) hp]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
  ring

/-- **The limit data of one shore**: `e` is the sign of the shore, `H` the marks seen from the
driver, `L` the accumulated rates, `E` the limit. -/
structure SideLim (k : ℝ) (l : Filter α) (e : ℝ) (ρ ρ' : ι → ℝ) (H L : ι → α → ℝ) (E : ℝ) :
    Prop where
  block : Tendsto (fun t => blk k ρ ρ' (fun i => H i t) fun i => L i t) l (𝓝 E)
  sum : ∑ i, ρ' i = ∑ i, ρ i
  nonneg : ∀ i, ∀ᶠ t in l, 0 ≤ e * H i t
  scale : ∃ D : α → ℝ, (∀ᶠ t in l, 0 < D t) ∧
    ∀ i, ρ i ≠ ρ' i → Tendsto (fun t => e * H i t / D t) l (𝓝 1)

theorem SideLim.same (k e : ℝ) (ρ : ι → ℝ) {H : ι → α → ℝ} (L : ι → α → ℝ)
    (h : ∀ i, ∀ᶠ t in l, 0 ≤ e * H i t) : SideLim k l e ρ ρ H L 0 where
  block := by simp only [blk, sub_self, zero_mul, zero_div, Finset.sum_const_zero, neg_zero,
    add_zero]; exact tendsto_const_nhds
  sum := rfl
  nonneg := h
  scale := ⟨fun _ => 1, Eventually.of_forall fun _ => one_pos, fun i hi => absurd rfl hi⟩

theorem SideLim.of_scale {k e : ℝ} {ρ ρ' y d : ι → ℝ} {H L : ι → α → ℝ}
    {lam mu : α → ℝ} (hlam : ∀ᶠ t in l, 0 < lam t) (hmu : Tendsto (fun t => e * mu t) l atBot)
    (hsum : ∑ i, ρ' i = ∑ i, ρ i)
    (hH : ∀ i, Tendsto (fun t => lam t * H i t + mu t) l (𝓝 (y i)))
    (hy : ∀ i, ρ i ≠ ρ' i → ∀ j, j ≠ i → y i ≠ y j)
    (hd : ∀ i, ρ i ≠ ρ' i → 0 < d i)
    (hL : ∀ i, ρ i ≠ ρ' i → Tendsto (fun t => lam t * Real.exp (-L i t)) l (𝓝 (d i)))
    (hn : ∀ i, ∀ᶠ t in l, 0 ≤ e * H i t) : SideLim k l e ρ ρ' H L (blkE k ρ ρ' y d) where
  block := blk_lim hlam hsum hH hy hd hL
  sum := hsum
  nonneg := hn
  scale := by
    refine ⟨fun t => -(e * mu t) / lam t, ?_, fun i _ => ?_⟩
    · filter_upwards [hlam, hmu.eventually_lt_atBot 0] with t h1 h2
      exact div_pos (by linarith) h1
    · have h1 : Tendsto (fun t => e * (lam t * H i t + mu t) * (-(e * mu t))⁻¹) l
          (𝓝 (e * y i * 0)) :=
        ((hH i).const_mul e).mul (tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp hmu))
      have h2 := h1.add_const 1
      rw [mul_zero, zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [hlam, hmu.eventually_lt_atBot 0] with t h1 h2
      have h3 : e * mu t ≠ 0 := h2.ne
      have h4 : e ≠ 0 := left_ne_zero_of_mul h3
      have h5 : mu t ≠ 0 := right_ne_zero_of_mul h3
      field_simp
      ring

/-- **The limit of the logarithm of the density**, from the two shores. -/
theorem pot_lim {κ : Type} [Fintype κ] {k : ℝ} {ρ ρ' : ι → ℝ} {σ σ' : κ → ℝ}
    {H L : ι → α → ℝ} {K M : κ → α → ℝ} {E F : ℝ} (h1 : SideLim k l (-1) ρ ρ' H L E)
    (h2 : SideLim k l 1 σ σ' K M F) {W : α → ℝ} {A : α → ι ⊕ κ → ℝ} {S : α → ℝ × (ι ⊕ κ → ℝ)}
    (hAl : ∀ t i, ρ i ≠ ρ' i → A t (.inl i) = L i t) (hAr : ∀ t i, σ i ≠ σ' i → A t (.inr i) = M i t)
    (hW : ∀ t, (S t).1 = W t) (hSl : ∀ t i, (S t).2 (.inl i) - W t = H i t)
    (hSr : ∀ t i, (S t).2 (.inr i) - W t = K i t) :
    Tendsto (fun t => pot k (Sum.elim ρ σ) (Sum.elim ρ' σ') (A t) (S t)) l (𝓝 (E + F)) := by
  obtain ⟨D, hD, hDH⟩ := h1.scale
  obtain ⟨D', hD', hDK⟩ := h2.scale
  have hHn := eventually_all.2 h1.nonneg
  have hKn := eventually_all.2 h2.nonneg
  have c1 : ∑ i, (ρ' i - ρ i) = 0 := by rw [Finset.sum_sub_distrib, h1.sum, sub_self]
  have c2 : ∑ i, (σ' i - σ i) = 0 := by rw [Finset.sum_sub_distrib, h2.sum, sub_self]
  have b1 : ∀ K : α → ℝ, (∀ᶠ t in l, 0 ≤ K t) →
      Tendsto (fun t => ∑ i, (ρ' i - ρ i) * Real.log (-1 * H i t + K t)) l (𝓝 0) := fun K hK =>
    bracket_lim c1 hD hK fun i hi => hDH i fun h => hi (by rw [h, sub_self])
  have b2 : ∀ H : α → ℝ, (∀ᶠ t in l, 0 ≤ H t) →
      Tendsto (fun t => ∑ i, (σ' i - σ i) * Real.log (1 * K i t + H t)) l (𝓝 0) := fun K hK =>
    bracket_lim c2 hD' hK fun i hi => hDK i fun h => hi (by rw [h, sub_self])
  have t1 := (b1 (fun _ => 0) (Eventually.of_forall fun _ => le_rfl)).const_mul (1 / k)
  have t2 := (b2 (fun _ => 0) (Eventually.of_forall fun _ => le_rfl)).const_mul (1 / k)
  have t3 := (tendsto_finsetSum Finset.univ fun j _ =>
    (b1 (fun t => 1 * K j t) (h2.nonneg j)).const_mul (σ' j / (2 * k)))
  have t4 := (tendsto_finsetSum Finset.univ fun i _ =>
    (b2 (fun t => -1 * H i t) (h1.nonneg i)).const_mul (ρ i / (2 * k)))
  have h := ((((h1.block.add h2.block).add t1).add t2).add t3).add t4
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
  refine h.congr fun t => ?_
  have hWl : ∀ i, Real.log (W t - (S t).2 (.inl i)) = Real.log (-1 * H i t) := fun i => by
    rw [← hSl]; congr 1; ring
  have hWr : ∀ i, Real.log (W t - (S t).2 (.inr i)) = Real.log (1 * K i t) := fun i => by
    rw [← hSr, ← Real.log_neg_eq_log]; congr 1; ring
  have hll : ∀ i j, (S t).2 (.inl i) - (S t).2 (.inl j) = H i t - H j t := fun i j => by
    rw [← hSl, ← hSl]; ring
  have hrr : ∀ i j, (S t).2 (.inr i) - (S t).2 (.inr j) = K i t - K j t := fun i j => by
    rw [← hSr, ← hSr]; ring
  have hlr : ∀ i j, Real.log ((S t).2 (.inl i) - (S t).2 (.inr j)) =
      Real.log (-1 * H i t + 1 * K j t) := fun i j => by
    rw [← hSl, ← hSr, ← Real.log_neg_eq_log]; congr 1; ring
  have hrl : ∀ i j, Real.log ((S t).2 (.inr j) - (S t).2 (.inl i)) =
      Real.log (-1 * H i t + 1 * K j t) := fun i j => by
    rw [← hSl, ← hSr]; congr 1; ring
  have hLl : ∀ i, (hExponent k (ρ' i) - hExponent k (ρ i)) * A t (.inl i) =
      (hExponent k (ρ' i) - hExponent k (ρ i)) * L i t := fun i => by
    by_cases hi : ρ i = ρ' i
    · simp [hi]
    · rw [hAl t i hi]
  have hLr : ∀ i, (hExponent k (σ' i) - hExponent k (σ i)) * A t (.inr i) =
      (hExponent k (σ' i) - hExponent k (σ i)) * M i t := fun i => by
    by_cases hi : σ i = σ' i
    · simp [hi]
    · rw [hAr t i hi]
  simp only [pot, blk, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hW, hWl, hWr, hll, hrr,
    hlr, hrl, hLl, hLr, Finset.sum_add_distrib, add_zero]
  have x1 : ∑ i, (ρ' i - ρ i) / k * Real.log (-1 * H i t) =
      1 / k * ∑ i, (ρ' i - ρ i) * Real.log (-1 * H i t) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have x2 : ∑ i, (σ' i - σ i) / k * Real.log (1 * K i t) =
      1 / k * ∑ i, (σ' i - σ i) * Real.log (1 * K i t) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have x3 : ∑ i, ∑ j, (ρ' i * σ' j - ρ i * σ j) / (4 * k) * Real.log (-1 * H i t + 1 * K j t) =
      1 / 2 * (∑ j, σ' j / (2 * k) * ∑ i, (ρ' i - ρ i) * Real.log (-1 * H i t + 1 * K j t) +
        ∑ i, ρ i / (2 * k) * ∑ j, (σ' j - σ j) * Real.log (1 * K j t + -1 * H i t)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := κ)), mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (1 * K j t)]
    ring
  have x4 : ∑ j, ∑ i, (σ' j * ρ' i - σ j * ρ i) / (4 * k) * Real.log (-1 * H i t + 1 * K j t) =
      ∑ i, ∑ j, (ρ' i * σ' j - ρ i * σ j) / (4 * k) * Real.log (-1 * H i t + 1 * K j t) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [x1, x2, x4, x3]
  ring

end IGBlueprint.Lib.N7_2Fin
