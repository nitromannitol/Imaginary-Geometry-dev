import IGBlueprint.Lib.ExtMillerWuFam

/-!
# Miller–Wu, intersection dimension: images of families of intervals
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.ExtMillerWu

/-- The grid point just above. -/
def gu (M a : ℝ) : ℝ := (⌊a * M⌋ + 1) / M

/-- The grid point just below. -/
def gd (M b : ℝ) : ℝ := (⌈b * M⌉ - 1) / M

theorem gu_gt {M : ℝ} (hM : 0 < M) (a : ℝ) : a < gu M a := by
  rw [gu, lt_div_iff₀ hM]; exact Int.lt_floor_add_one _

theorem gu_le {M : ℝ} (hM : 0 < M) (a : ℝ) : gu M a ≤ a + 1 / M := by
  rw [gu, div_le_iff₀ hM, add_mul, one_div, inv_mul_cancel₀ hM.ne']
  linarith [Int.floor_le (a * M)]

theorem gd_lt {M : ℝ} (hM : 0 < M) (b : ℝ) : gd M b < b := by
  rw [gd, div_lt_iff₀ hM]; linarith [Int.ceil_lt_add_one (b * M)]

theorem le_gd {M : ℝ} (hM : 0 < M) (b : ℝ) : b - 1 / M ≤ gd M b := by
  rw [gd, le_div_iff₀ hM, sub_mul, one_div, inv_mul_cancel₀ hM.ne']
  linarith [Int.le_ceil (b * M)]

variable {α η x₀ x₁ c₀ L₀ ε c₁ δ₀ a₁ M : ℝ} {S : Finset ℕ} {l r w : ℕ → ℝ} {e : ℕ → ℕ → ℝ} {φ : ℝ → ℝ}

/-- A map which contracts, but not by more than `c₁`. -/
structure Ctr (φ : ℝ → ℝ) (x₀ x₁ c₁ δ₀ a₁ : ℝ) : Prop where
  c0 : 0 < c₁
  c1 : c₁ ≤ 1
  d0 : 0 < δ₀
  lo : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc x₀ x₁, x ≤ y → c₁ * (y - x) ≤ φ y - φ x
  hi : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc x₀ x₁, x ≤ y → φ y - φ x ≤ y - x
  st : δ₀ ≤ φ x₀
  en : φ x₁ ≤ a₁

theorem Fam.mem (h : Fam α η x₀ x₁ c₀ L₀ ε S l r w e) {i : ℕ} (hi : i ∈ S) :
    l i ∈ Icc x₀ x₁ ∧ r i ∈ Icc x₀ x₁ ∧ x₀ ∈ Icc x₀ x₁ ∧ x₁ ∈ Icc x₀ x₁ := by
  have h1 := h.lo i hi
  have h2 := h.lr i hi
  have h3 := h.hi i hi
  exact ⟨⟨h1, by linarith⟩, ⟨by linarith, h3⟩, ⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩

theorem Fam.len (h : Fam α η x₀ x₁ c₀ L₀ ε S l r w e) (hφ : Ctr φ x₀ x₁ c₁ δ₀ a₁) (hM : 0 < M)
    (hMl : ∀ i ∈ S, 1 / M ≤ c₁ * (r i - l i) / 4) {i : ℕ} (hi : i ∈ S) :
    c₁ / 2 * (r i - l i) ≤ gd M (φ (r i)) - gu M (φ (l i)) ∧
      gd M (φ (r i)) - gu M (φ (l i)) ≤ r i - l i := by
  obtain ⟨h1, h2, -, -⟩ := h.mem hi
  have h3 := hφ.lo _ h1 _ h2 (h.lr i hi).le
  have h4 := hφ.hi _ h1 _ h2 (h.lr i hi).le
  have h5 := hMl i hi
  have := gu_gt hM (φ (l i))
  have := gu_le hM (φ (l i))
  have := gd_lt hM (φ (r i))
  have := le_gd hM (φ (r i))
  constructor <;> linarith

/-- **The image of a family.** -/
theorem Fam.img (h : Fam α η x₀ x₁ c₀ L₀ ε S l r w e) (hφ : Ctr φ x₀ x₁ c₁ δ₀ a₁) (hM : 0 < M)
    (hα : 0 < α) (hη : 0 < η) (hMl : ∀ i ∈ S, 1 / M ≤ c₁ * (r i - l i) / 4)
    (hs : ∀ i ∈ S, r i - l i ≤ δ₀ / 8) :
    Fam α η δ₀ a₁ c₀ ((c₁ / 2) ^ (-(α + η)) * L₀) ((c₁ / 2) ^ (-α) * ε) S
      (fun i => gu M (φ (l i))) (fun i => gd M (φ (r i))) w e := by
  have hc := hφ.c0
  have hc2 : 0 < c₁ / 2 := by positivity
  have hd : ∀ i ∈ S, 0 < r i - l i := fun i hi => sub_pos.2 (h.lr i hi)
  have key : ∀ i ∈ S, ∀ j ∈ S, r i ≤ l j →
      c₁ / 2 * (r j - r i) ≤ gd M (φ (r j)) - gd M (φ (r i)) ∧ 0 < r j - r i := by
    intro i hi j hj hij
    have h1 := h.mem hi
    have h2 := h.mem hj
    have h3 := h.lr j hj
    have h4 := hφ.lo _ h1.2.1 _ h2.2.1 (by linarith)
    have h5 := hMl j hj
    have := gd_lt hM (φ (r i))
    have := le_gd hM (φ (r j))
    have h6 : c₁ * (r j - l j) ≤ c₁ * (r j - r i) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    have h7 : 0 ≤ c₁ * (r j - r i) := mul_nonneg hc.le (by linarith)
    constructor <;> linarith
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij => ?_,
    h.w0, h.e1, h.mass, ?_, ?_⟩
  · have h1 := h.mem hi
    have h2 := hφ.lo _ h1.2.2.1 _ h1.1 h1.1.1
    have h3 := gu_gt hM (φ (l i))
    have h4 : 0 ≤ c₁ * (l i - x₀) := mul_nonneg hc.le (by linarith [h1.1.1])
    linarith [hφ.st]
  · have h1 := (h.len hφ hM hMl hi).1
    have := mul_pos hc2 (hd i hi)
    linarith
  · have h1 := h.mem hi
    have h2 := hφ.lo _ h1.2.1 _ h1.2.2.2 h1.2.1.2
    have h3 := gd_lt hM (φ (r i))
    have h4 : 0 ≤ c₁ * (x₁ - r i) := mul_nonneg hc.le (by linarith [h1.2.1.2])
    linarith [hφ.en]
  · have h0 := h.mem hi
    have h1 := h.len hφ hM hMl hi
    have h2 := hφ.lo _ h0.2.2.1 _ h0.1 h0.1.1
    have h3 := gu_gt hM (φ (l i))
    have h4 : 0 ≤ c₁ * (l i - x₀) := mul_nonneg hc.le (by linarith [h0.1.1])
    have h5 := mul_pos hc2 (hd i hi)
    have := hs i hi
    linarith [hφ.st]
  · have aux : ∀ i ∈ S, ∀ j ∈ S, r i ≤ l j → gd M (φ (r i)) ≤ gu M (φ (l j)) := by
      intro i hi j hj hij
      have h1 := h.mem hi
      have h2 := h.mem hj
      have h4 := hφ.lo _ h1.2.1 _ h2.1 hij
      have h5 : 0 ≤ c₁ * (l j - r i) := mul_nonneg hc.le (by linarith)
      linarith [gd_lt hM (φ (r i)), gu_gt hM (φ (l j))]
    rcases h.dis i hi j hj hij with h1 | h1
    · exact Or.inl (aux i hi j hj h1)
    · exact Or.inr (aux j hj i hi h1)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h.en (Real.rpow_nonneg hc2.le _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · simp [hij]
    simp only [hij, ↓reduceIte]
    have hA : 0 ≤ w i * w j * e i j := mul_nonneg (mul_nonneg (h.w0 i hi) (h.w0 j hj))
      (zero_le_one.trans (h.e1 i j))
    have hB : |gd M (φ (r i)) - gd M (φ (r j))| ^ (-(α + η)) ≤
        (c₁ / 2) ^ (-(α + η)) * |r i - r j| ^ (-(α + η)) := by
      have hab : c₁ / 2 * |r i - r j| ≤ |gd M (φ (r i)) - gd M (φ (r j))| ∧ 0 < |r i - r j| := by
        rcases h.dis i hi j hj hij with h1 | h1
        · obtain ⟨k1, k2⟩ := key i hi j hj h1
          rw [abs_sub_comm, abs_of_pos k2, abs_sub_comm]
          exact ⟨k1.trans (le_abs_self _), k2⟩
        · obtain ⟨k1, k2⟩ := key j hj i hi h1
          rw [abs_of_pos k2]
          exact ⟨k1.trans (le_abs_self _), k2⟩
      rw [← Real.mul_rpow hc2.le hab.2.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hc2 hab.2) hab.1 (by linarith)
    refine (mul_le_mul_of_nonneg_left hB hA).trans (le_of_eq (by ring))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h.dg (Real.rpow_nonneg hc2.le _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := (h.len hφ hM hMl hi).1
    have h2 : (gd M (φ (r i)) - gu M (φ (l i))) ^ (-α) ≤ (c₁ / 2) ^ (-α) * (r i - l i) ^ (-α) := by
      rw [← Real.mul_rpow hc2.le (hd i hi).le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hc2 (hd i hi)) h1 (by linarith)
    exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_of_eq (by ring))

/-- A subfamily of hit intervals carrying mass with bounded energy. -/
def Rich (α c L ε : ℝ) (S : Finset ℕ) (l r w : ℕ → ℝ) (e : ℕ → ℕ → ℝ) (A : Set ℝ) : Prop :=
  ∃ S' ⊆ S, (∀ i ∈ S', (A ∩ Icc (l i) (r i)).Nonempty) ∧ c ≤ ∑ i ∈ S', vv α l r w i ∧
    ∑ i ∈ S', ∑ j ∈ S', (if i = j then 0 else vv α l r w i * vv α l r w j * e i j) ≤ L ∧
    ∑ i ∈ S', vv α l r w i ^ 2 ≤ L * ε

/-- **The good event of the image family gives a rich family of hit intervals.** -/
theorem rich_of_ev (hα : 0 < α) (hc : 0 < c₁) {c L : ℝ} {l' r' : ℕ → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (he : ∀ i j, 0 ≤ e i j) (hd : ∀ i ∈ S, l i < r i)
    (hlen : ∀ i ∈ S, c₁ / 2 * (r i - l i) ≤ r' i - l' i ∧ r' i - l' i ≤ r i - l i)
    {Ω : Type*} {H : ℝ → ℝ → Set Ω} {f : Ω} (hf : f ∈ FamEv α c L ε S l' r' w e H) {A : Set ℝ}
    (hA : ∀ i ∈ S, f ∈ H (l' i) (r' i) → (A ∩ Icc (l i) (r i)).Nonempty) :
    Rich α ((c₁ / 2) ^ α * c) L ε S l r w e A := by
  classical
  have hc2 : 0 < c₁ / 2 := by positivity
  have v1 : ∀ i ∈ S, vv α l r w i ≤ vv α l' r' w i := fun i hi =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ((mul_pos hc2 (sub_pos.2 (hd i hi))).trans_le
      (hlen i hi).1) (hlen i hi).2 (by linarith)) (hw i hi)
  have v2 : ∀ i ∈ S, (c₁ / 2) ^ α * vv α l' r' w i ≤ vv α l r w i := fun i hi => by
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hc2 (sub_pos.2 (hd i hi))) (hlen i hi).1
      (show -α ≤ 0 by linarith)
    rw [Real.mul_rpow hc2.le (sub_pos.2 (hd i hi)).le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg hc2.le α) (hw i hi))
    have h3 : (c₁ / 2) ^ α * (c₁ / 2) ^ (-α) = 1 := by
      rw [← Real.rpow_add hc2, add_neg_cancel, Real.rpow_zero]
    unfold vv
    calc _ = (c₁ / 2) ^ α * w i * (r' i - l' i) ^ (-α) := by ring
      _ ≤ _ := h2
      _ = ((c₁ / 2) ^ α * (c₁ / 2) ^ (-α)) * (w i * (r i - l i) ^ (-α)) := by ring
      _ = _ := by rw [h3, one_mul]
  have v0 : ∀ i ∈ S, 0 ≤ vv α l r w i := fun i hi =>
    mul_nonneg (hw i hi) (Real.rpow_nonneg (sub_pos.2 (hd i hi)).le _)
  obtain ⟨h1, h2, h3⟩ := hf
  set S' := S.filter fun i => f ∈ H (l' i) (r' i) with hS'
  have hsub : S' ⊆ S := Finset.filter_subset _ _
  have ei : ∀ (g : ℕ → ℝ), ∑ i ∈ S, g i * ii (H (l' i) (r' i)) f = ∑ i ∈ S', g i := fun g => by
    rw [hS', Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ii
    by_cases h : f ∈ H (l' i) (r' i) <;> simp [h]
  refine ⟨S', hsub, fun i hi => hA i (hsub hi) (Finset.mem_filter.1 hi).2, ?_, ?_, ?_⟩
  · rw [yS, ei] at h1
    calc _ ≤ (c₁ / 2) ^ α * ∑ i ∈ S', vv α l' r' w i :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc2.le _)
      _ ≤ _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi => v2 i (hsub hi)
  · refine le_trans ?_ h2
    have : eS S (fun i => H (l' i) (r' i)) (vv α l' r' w) e f =
        ∑ i ∈ S', ∑ j ∈ S', (if i = j then 0 else vv α l' r' w i * vv α l' r' w j * e i j) := by
      unfold eS
      rw [← ei]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ei, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ii_inter]; ring
    rw [this]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    split_ifs with hij
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (mul_le_mul (v1 i (hsub hi)) (v1 j (hsub hj)) (v0 j (hsub hj))
        ((v0 i (hsub hi)).trans (v1 i (hsub hi)))) (he i j)
  · refine le_trans ?_ h3
    rw [dS, ei]
    exact Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (v0 i (hsub hi)) (v1 i (hsub hi)) 2

end IGBlueprint.Lib.ExtMillerWu
