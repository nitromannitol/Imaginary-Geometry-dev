import IGBlueprint.Lib.ExtMillerWuWinB
import IGBlueprint.Lib.ExtMillerWuFam

/-!
# Miller–Wu, intersection dimension: the window event has positive probability
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open QuantumZipper QuantumZipper.RS InteractingSLE
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- **The window**: a weighted family of short intervals over which the images of the points at
height `y` under `h` carry finite energy, stay off the real line and stay bounded. -/
def Win (h : ℂ → ℂ) (α η a x₀ x₁ c₀ L₀ b R ε : ℝ) : Prop :=
  ∃ (y : ℝ) (S : Finset ℕ) (l r w : ℕ → ℝ), 0 < y ∧ y ≤ ε ∧
    Fam α η x₀ x₁ c₀ L₀ ε S l r w (fun i j => ek a (h (zp (l i) y)) (h (zp (l j) y))) ∧
    ∀ i ∈ S, (r i - l i ≤ ε ∧ b ≤ (h (zp (l i) y)).im ∧ ‖h (zp (l i) y)‖ ≤ R) ∧ ∀ j ∈ S, r i - l i = r j - l j

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {κ r : ℝ}

/-- The left ends of the intervals. -/
def gx (ℓ : ℝ) (i : ℕ) : ℝ := 4 + i * ℓ

theorem four_le_gx {ℓ : ℝ} (hℓ : 0 < ℓ) (i : ℕ) : 4 ≤ gx ℓ i := by
  unfold gx; linarith [mul_nonneg i.cast_nonneg hℓ.le]

theorem gx_le {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} (hn : n * ℓ ≤ 1) {i : ℕ} (hi : i < n) : gx ℓ i + ℓ ≤ 5 := by
  have : ((i : ℝ) + 1) * ℓ ≤ n * ℓ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hℓ.le
  unfold gx; linarith

/-- Existence of a small height. -/
theorem exists_height {c K ε a' α U L₀ : ℝ} (hc : 0 < c) (hK : 0 < K) (hε : 0 < ε) (ha : a' < 1)
    (hα : a' + α < 1) : ∃ y : ℝ, 0 < y ∧ y ≤ c / 2 ∧ K * y ≤ 1 ∧ y ≤ ε ∧ y / c ≤ ε ∧
      U * y ^ (1 - a') ≤ 1 ∧ U * y ^ (1 - a') * L₀ * (y / c / 2) ^ (-α) ≤ ε := by
  have hlim : ∀ s : ℝ, 0 < s → Tendsto (fun y : ℝ => y ^ s) (𝓝[>] 0) (𝓝 0) := fun s hs => by
    have := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
    rw [Real.zero_rpow hs.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun y : ℝ => U * y ^ (1 - a')) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlim (1 - a') (by linarith)).const_mul U
  have hlim2 : Tendsto (fun y => U * y ^ (1 - a') * L₀ * (y / c / 2) ^ (-α)) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (hlim (1 - a' - α) (by linarith)).const_mul (U * L₀ * (c * 2) ^ α)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : 0 < y := hy
    rw [div_div, Real.div_rpow hy.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ c * 2),
      div_inv_eq_mul, Real.rpow_sub hy, Real.rpow_neg hy.le]
    ring
  have k1 : ∀ s : ℝ, 0 < s → ∀ᶠ y : ℝ in 𝓝[>] 0, y ≤ s := fun s hs =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hs)
  have hev : ∀ᶠ y : ℝ in 𝓝[>] 0, y ≤ c / 2 ∧ K * y ≤ 1 ∧ y ≤ ε ∧ y / c ≤ ε ∧
      U * y ^ (1 - a') ≤ 1 ∧ U * y ^ (1 - a') * L₀ * (y / c / 2) ^ (-α) ≤ ε := by
    filter_upwards [k1 (c / 2) (by positivity), k1 (1 / K) (by positivity), k1 ε hε,
      k1 (ε * c) (by positivity), hlim1.eventually_le_const one_pos, hlim2.eventually_le_const hε]
      with y a1 a2 a3 a4 a5 a6
    refine ⟨a1, ?_, a3, (div_le_iff₀ hc).2 a4, a5, a6⟩
    rw [le_div_iff₀ hK] at a2; linarith
  obtain ⟨y, h1, hy⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨y, hy, h1⟩

variable {η' d : ℝ} {m : Prm}

/-- The pair bound on the grid. -/
theorem pair_grid (hm : m.Ok κ r η' d 6) (h : Gb P B) (hκ : 0 < κ) (hr : 0 ≤ r)
    (hag : gg κ r < rsLam κ r) {c Cg ε C₃ : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4)
    (hC1 : 12 * m.Λ / (1 - m.δ) ≤ Cg) (hC2 : 32 / gC m.Λ m.δ ≤ Cg ^ 2) (hC3 : 2 * yU m.T₂ ≤ Cg)
    (hε : 16 * c ^ 2 * rsLam κ r + (rsLam κ r + 2 * r - gg κ r) * m.δ / (1 - m.δ) ≤ ε)
    (hC₃ : (1 + (2 * nB m) ^ rsLam κ r) * |cUp κ c r m.Λ m.δ m.T₁ Cg m.T₂| * 6 ^ (2 * r) ≤ C₃)
    {y ℓ : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hK : m.K * y ≤ 1) (hℓ : 0 < ℓ) (hcℓ : c * ℓ = y)
    {n : ℕ} (hn : n * ℓ ≤ 1) {i j : ℕ} (hj : j < n) (hi : i < n) (hij : i ≠ j) :
    ∫⁻ ω, ENNReal.ofReal (wI m κ r B y (gx ℓ i) ω * wI m κ r B y (gx ℓ j) ω *
      ek (rsLam κ r) (revMap (drive κ B ω) m.T₂ (zp (gx ℓ i) y))
        (revMap (drive κ B ω) m.T₂ (zp (gx ℓ j) y))) ∂P ≤
      ENNReal.ofReal (C₃ * (c * ℓ) ^ 2 * |((i : ℝ) - j) * ℓ| ^ (-(rsLam κ r - gg κ r + ε))) := by
  wlog hlt : i < j generalizing i j
  · have h2 := this hi hj hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    rw [← abs_neg, show -(((i : ℝ) - j) * ℓ) = ((j : ℝ) - i) * ℓ by ring]
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h2
    rw [ek_comm, mul_comm (wI m κ r B y (gx ℓ i) ω)]
  have hji : (1 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    linarith
  obtain ⟨D, hD⟩ : ∃ D, D = ((j : ℝ) - i) * ℓ := ⟨_, rfl⟩
  have eD : gx ℓ j = gx ℓ i + D := by simp only [gx, hD]; ring
  have h5 := gx_le hℓ hn hj
  have h4 := four_le_gx hℓ i
  have hD1 : D ≤ 1 := by rw [eD] at h5; linarith
  have hD0 : 0 < D := hD ▸ mul_pos (by linarith) hℓ
  have e1 : |((i : ℝ) - j) * ℓ| = D := by
    rw [← abs_neg, show -(((i : ℝ) - j) * ℓ) = D by rw [hD]; ring, abs_of_pos hD0]
  rw [e1, eD, hcℓ]
  refine (pair_lt hm h hκ hr hag hc hc4 hC1 hC2 hC3 hε (by linarith)
    (by rw [← eD]; linarith) hy hy1 hK hD0 hD1 ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [← hcℓ, hD]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hℓ.le hji) hc.le
  · gcongr

/-- From the bounds on the sums to the window. -/
theorem win_of_sums (hm : m.Ok κ r η' d 6) (h : Gb P B) {α η : ℝ} {y ℓ β c₀ L₀ ε : ℝ} (hy : 0 < y) (hy1 : y ≤ 1)
    (hK : m.K * y ≤ 1) (hℓ : 0 < ℓ) {n : ℕ} (hn : n * ℓ ≤ 1) (hyε : y ≤ ε) (hℓε : ℓ ≤ ε)
    (hdg : β * L₀ * (ℓ / 2) ^ (-α) ≤ ε) {ω : Ω}
    (b1 : c₀ ≤ ∑ i ∈ Finset.range n, wI m κ r B y (gx ℓ i) ω)
    (b2 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if i = j then 0 else
      wI m κ r B y (gx ℓ i) ω * wI m κ r B y (gx ℓ j) ω *
        ek (rsLam κ r) (revMap (drive κ B ω) m.T₂ (zp (gx ℓ i) y)) (revMap (drive κ B ω) m.T₂ (zp (gx ℓ j) y)) *
          |((i : ℝ) - j) * ℓ| ^ (-(α + η))) ≤ L₀)
    (b3 : ∑ i ∈ Finset.range n, wI m κ r B y (gx ℓ i) ω ^ 2 ≤ β * L₀) :
    Win (revMap (drive κ B ω) m.T₂) α η (rsLam κ r) 4 5 c₀ L₀ (yL m.Λ m.δ m.T₁ m.T₂) (nB m) ε := by
  classical
  set S := (Finset.range n).filter fun i => ω ∈ m.ev κ B (zp (gx ℓ i) y) with hSd
  have hSn : ∀ i ∈ S, i < n := fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  have hw0 : ∀ i ∈ Finset.range n, i ∉ S → wI m κ r B y (gx ℓ i) ω = 0 := fun i hi hiS => by
    have : ω ∉ m.ev κ B (zp (gx ℓ i) y) := fun h => hiS (Finset.mem_filter.2 ⟨hi, h⟩)
    rw [wI, indicator_of_notMem this, mul_zero]
  have hwn : ∀ i, 0 ≤ wI m κ r B y (gx ℓ i) ω := fun i => wI_nonneg hy _ ω
  have h4 := four_le_gx hℓ
  have h5 : ∀ i ∈ S, gx ℓ i + ℓ ≤ 5 := fun i hi => gx_le hℓ hn (hSn i hi)
  refine ⟨y, S, gx ℓ, fun i => gx ℓ i + ℓ / 2, fun i => wI m κ r B y (gx ℓ i) ω, hy, hyε, ⟨fun i _ => h4 i,
    fun i _ => by linarith, fun i hi => by linarith [h5 i hi], fun i hi => by linarith [h4 i, h5 i hi],
    fun i _ j _ hij => ?_, fun i _ => hwn i, fun i j => one_le_ek _ _ _, ?_, ?_, ?_⟩, fun i hi => ?_⟩
  · rcases lt_or_gt_of_ne hij with h1 | h1
    · left
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h1
      simp only [gx]; nlinarith
    · right
      have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h1
      simp only [gx]; nlinarith
  · rw [Finset.sum_subset (Finset.filter_subset _ _) fun i hi hiS => hw0 i hi hiS]
    exact b1
  · have hnn : ∀ i j, 0 ≤ (if i = j then 0 else wI m κ r B y (gx ℓ i) ω * wI m κ r B y (gx ℓ j) ω *
        ek (rsLam κ r) (revMap (drive κ B ω) m.T₂ (zp (gx ℓ i) y)) (revMap (drive κ B ω) m.T₂ (zp (gx ℓ j) y)) *
          |((i : ℝ) - j) * ℓ| ^ (-(α + η))) := fun i j => by
      have := hwn i
      have := hwn j
      have := zero_le_one.trans (one_le_ek (rsLam κ r) (revMap (drive κ B ω) m.T₂ (zp (gx ℓ i) y))
        (revMap (drive κ B ω) m.T₂ (zp (gx ℓ j) y)))
      split_ifs <;> positivity
    refine le_trans ?_ b2
    have e : ∀ i j : ℕ, gx ℓ i + ℓ / 2 - (gx ℓ j + ℓ / 2) = ((i : ℝ) - j) * ℓ := fun i j => by
      simp only [gx]; ring
    simp only [e]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
      Finset.sum_nonneg fun j _ => hnn i j).trans (Finset.sum_le_sum fun i _ => ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hnn i j
  · have e : ∀ i, gx ℓ i + ℓ / 2 - gx ℓ i = ℓ / 2 := fun i => by ring
    simp only [e, ← Finset.sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ b3) (by positivity)) hdg
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => sq_nonneg _
  · have h1 := ev_facts hm h (by linarith [h4 i]) (by linarith [h5 i hi]) hy hy1 hK
      (Finset.mem_filter.1 hi).2
    exact ⟨⟨by linarith, h1.1, h1.2⟩, fun j _ => by ring⟩

/-- One scale, with all constants fixed. -/
theorem win_step (hm : m.Ok κ r η' d 6) (h : Gb P B) (hκ : 0 < κ) (hr0 : 0 ≤ r)
    (hag : gg κ r < rsLam κ r) (ha0 : 0 ≤ rsLam κ r) {α η c Cg ε₁ C₃ A₂ c₀ L₀ : ℝ} {p : ℝ}
    (hs : rsLam κ r - gg κ r + α < 1) (hs1 : rsLam κ r - gg κ r < 1) (hK : 0 < m.K) (hc0 : 0 < c) (hc4 : c ≤ 1 / 4)
    (hC1 : 12 * m.Λ / (1 - m.δ) ≤ Cg) (hC2 : 32 / gC m.Λ m.δ ≤ Cg ^ 2) (hC3 : 2 * yU m.T₂ ≤ Cg)
    (hε : 16 * c ^ 2 * rsLam κ r + (rsLam κ r + 2 * r - gg κ r) * m.δ / (1 - m.δ) ≤ ε₁)
    (hA₂ : yL m.Λ m.δ m.T₁ m.T₂ ^ (-(2 * r)) * yU m.T₂ ^ gg κ r * 6 ^ (2 * r) = A₂)
    (hC₃ : (1 + (2 * nB m) ^ rsLam κ r) * |cUp κ c r m.Λ m.δ m.T₁ Cg m.T₂| * 6 ^ (2 * r) ≤ C₃)
    (hrand : ∀ (n : ℕ) (ℓ β : ℝ) (w : ℕ → Ω → ℝ) (e : ℕ → ℕ → Ω → ℝ),
      0 < ℓ → 1 / 2 ≤ n * ℓ → n * ℓ ≤ 1 → 0 ≤ β → β ≤ 1 →
      (∀ i, Measurable (w i)) → (∀ i ω, 0 ≤ w i ω) → (∀ i ω, w i ω ≤ β) →
      (∀ i j, Measurable (e i j)) → (∀ i j ω, 1 ≤ e i j ω) →
      (∀ i < n, ENNReal.ofReal (m.cLow κ r * (c * ℓ)) ≤ ∫⁻ ω, ENNReal.ofReal (w i ω) ∂P) →
      (∀ i < n, ∫⁻ ω, ENNReal.ofReal (w i ω) ∂P ≤ ENNReal.ofReal (A₂ * (c * ℓ))) →
      (∀ i < n, ∀ j < n, i ≠ j → ∫⁻ ω, ENNReal.ofReal (w i ω * w j ω * e i j ω) ∂P ≤
        ENNReal.ofReal (C₃ * (c * ℓ) ^ 2 * |((i : ℝ) - j) * ℓ| ^ (-(rsLam κ r - gg κ r + ε₁)))) →
      ∃ G : Set Ω, MeasurableSet G ∧ ENNReal.ofReal p ≤ P G ∧ ∀ ω ∈ G,
        c₀ ≤ ∑ i ∈ Finset.range n, w i ω ∧
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if i = j then 0 else
          w i ω * w j ω * e i j ω * |((i : ℝ) - j) * ℓ| ^ (-(α + η))) ≤ L₀ ∧
        ∑ i ∈ Finset.range n, w i ω ^ 2 ≤ β * L₀) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ A : Set Ω, MeasurableSet A ∧ ENNReal.ofReal p ≤ P A ∧
      ∀ ω ∈ A, Win (revMap (drive κ B ω) m.T₂) α η (rsLam κ r) 4 5 c₀ L₀ (yL m.Λ m.δ m.T₁ m.T₂) (nB m) ε := by
  have hU := one_le_yU m.T₂.coe_nonneg
  obtain ⟨y, hy, hyc, hKy, hyε, hℓε, hβ1, hdg⟩ := exists_height (c := c) (K := m.K) (a' := rsLam κ r - gg κ r)
    (α := α) (U := yU m.T₂ ^ rsLam κ r) (L₀ := L₀) hc0 hK hε0 (by linarith) (by linarith)
  have hy1 : y ≤ 1 := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = y / c := ⟨_, rfl⟩
  rw [← hℓ] at hℓε hdg
  have hℓ0 : 0 < ℓ := hℓ ▸ by positivity
  have hℓ2 : ℓ ≤ 1 / 2 := by rw [hℓ, div_le_iff₀ hc0]; linarith
  have hcℓ : c * ℓ = y := by rw [hℓ]; field_simp
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊1 / ℓ⌋₊ := ⟨_, rfl⟩
  have hn2 : n * ℓ ≤ 1 := by
    have := Nat.floor_le (show 0 ≤ 1 / ℓ by positivity)
    rwa [← hn, le_div_iff₀ hℓ0] at this
  have hn1 : 1 / 2 ≤ n * ℓ := by
    have := (Nat.lt_floor_add_one (1 / ℓ)).le
    rw [← hn, div_le_iff₀ hℓ0] at this
    nlinarith
  have h4 := four_le_gx hℓ0
  have h5 : ∀ i < n, gx ℓ i + ℓ ≤ 5 := fun i hi => gx_le hℓ0 hn2 hi
  obtain ⟨A, hAm, hAp, hA⟩ := hrand n ℓ (yU m.T₂ ^ rsLam κ r * y ^ (1 - (rsLam κ r - gg κ r))) (fun i => wI m κ r B y (gx ℓ i))
    (fun i j ω => ek (rsLam κ r) (revMap (drive κ B ω) m.T₂ (zp (gx ℓ i) y)) (revMap (drive κ B ω) m.T₂ (zp (gx ℓ j) y)))
    hℓ0 hn1 hn2 (by positivity) hβ1 (fun i => wI_meas hm h hy _) (fun i ω => wI_nonneg hy _ ω)
    (fun i ω => wI_le h ha0 hy hy1 _ ω) (fun i j => ek_meas h hy (rsLam κ r) _ _) (fun i j ω => one_le_ek _ _ _)
    (fun i hi => by
      rw [hcℓ]
      exact wI_lower hm h hκ hr0 ha0 (by linarith [h4 i]) (by linarith [h5 i hi]) hy hy1 hKy)
    (fun i hi => by
      rw [hcℓ]
      rw [← hA₂]
      exact wI_upper hm h hκ hr0 (by linarith [h4 i]) (by linarith [h5 i hi]) hy hy1 hKy)
    (fun i hi j hj hij => pair_grid hm h hκ hr0 hag hc0 hc4 hC1 hC2 hC3 hε hC₃ hy hy1 hKy hℓ0 hcℓ
      hn2 hj hi hij)
  refine ⟨A, hAm, hAp, fun ω hω => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hA ω hω
  exact win_of_sums hm h hy hy1 hKy hℓ0 hn2 hyε hℓε hdg b1 b2 b3

/-- **The window event has positive probability at every small scale.** -/
theorem win_prob [hPp : IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ < 4) (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (hag : gg κ r < rsLam κ r) {α η : ℝ} (hα : 0 ≤ α) (hη : 0 ≤ η)
    (hs : rsLam κ r - gg κ r + α + η < 1) :
    ∃ (T : ℝ≥0) (c₀ L₀ b R p : ℝ), 0 < T ∧ 0 < c₀ ∧ 0 < L₀ ∧ 0 < b ∧ 0 < p ∧ ∀ B : ℝ≥0 → Ω → ℝ, Gb P B →
      ∀ ε : ℝ, 0 < ε → ∃ A : Set Ω, MeasurableSet A ∧ ENNReal.ofReal p ≤ P A ∧
        ∀ ω ∈ A, Win (revMap (drive κ B ω) T) α η (rsLam κ r) 4 5 c₀ L₀ b R ε := by
  set a := rsLam κ r with ha
  set g := gg κ r with hg
  have hg0 : 0 ≤ g := gg_nonneg hκ.le r
  have ha0 : 0 < a := hg0.trans_lt hag
  set ε₁ := (1 - (a - g + α + η)) / 2 with hε₁
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; linarith
  -- the parameters
  set c := min (1 / 4) (ε₁ / (32 * (a + 1))) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc4 : c ≤ 1 / 4 := min_le_left _ _
  have hca : 16 * c ^ 2 * a ≤ ε₁ / 2 := by
    have h1 : c ≤ ε₁ / (32 * (a + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : c ^ 2 ≤ c := by nlinarith
    have h3 : c ^ 2 * a ≤ c * (a + 1) := mul_le_mul h2 (by linarith) ha0.le hc0.le
    linarith
  set δ₀ := min (1 / 2) (ε₁ / (4 * (a + 2 * r + 1))) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  obtain ⟨m, η', d, hm, hmδ, -, hK1⟩ := Prm.exists_ok hκ hκ4 hr (δ₀ := δ₀) (R := 6) (K₀ := 1) hδ₀0
  have hδ := hm.B.hδ
  have hδ1 := hm.B.hδ1
  have hε : 16 * c ^ 2 * a + (a + 2 * r - g) * m.δ / (1 - m.δ) ≤ ε₁ := by
    have h1 : m.δ ≤ 1 / 2 := hmδ.trans (min_le_left _ _)
    have h2 : m.δ ≤ ε₁ / (4 * (a + 2 * r + 1)) := hmδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : (a + 2 * r - g) * m.δ / (1 - m.δ) ≤ ε₁ / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have h4 : (a + 2 * r - g) * m.δ ≤ (a + 2 * r + 1) * m.δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ.le
      nlinarith
    linarith
  have hΛ := lam_pos hm
  have hT : (m.T₁ : ℝ) < m.T₂ := NNReal.coe_lt_coe.2 hm.hTT
  have hU := one_le_yU m.T₂.coe_nonneg
  have hL := yL_pos (T₁ := m.T₁) (T := m.T₂) hΛ hδ1 hT
  have hgC := gC_pos hΛ hδ1
  have h1δ : 0 < 1 - m.δ := by linarith
  set Cg := 1 + 12 * m.Λ / (1 - m.δ) + 32 / gC m.Λ m.δ + 2 * yU m.T₂ with hCg
  have t1 : 0 ≤ 12 * m.Λ / (1 - m.δ) := by positivity
  have t2 : 0 ≤ 32 / gC m.Λ m.δ := by positivity
  have hCg1 : 1 ≤ Cg := by rw [hCg]; linarith
  have hC1 : 12 * m.Λ / (1 - m.δ) ≤ Cg := by rw [hCg]; linarith
  have hC2 : 32 / gC m.Λ m.δ ≤ Cg ^ 2 := by
    have : 32 / gC m.Λ m.δ ≤ Cg := by rw [hCg]; linarith
    nlinarith
  have hC3 : 2 * yU m.T₂ ≤ Cg := by rw [hCg]; linarith
  have hcL : 0 < m.cLow κ r := by unfold Prm.cLow; positivity
  set A₂ := yL m.Λ m.δ m.T₁ m.T₂ ^ (-(2 * r)) * yU m.T₂ ^ g * 6 ^ (2 * r) with hA₂
  set C₃ := (1 + (2 * nB m) ^ a) * |cUp κ c r m.Λ m.δ m.T₁ Cg m.T₂| * 6 ^ (2 * r) with hC₃
  have hnB : 0 ≤ nB m := by unfold nB; positivity
  have hC₃0 : 0 ≤ C₃ := by positivity
  obtain ⟨p, c₀, L₀, hp, hc₀, hL₀, hrand⟩ := rand_fam (P := P) (A₁ := m.cLow κ r) (A₂ := A₂)
    (C₃ := C₃ + 1) (c := c) (s₁ := a - g + ε₁) (σ₀ := α + η) hcL (by positivity) (by positivity) hc0
    (by linarith) (by linarith) (by rw [hε₁]; linarith)
  refine ⟨m.T₂, c₀, L₀, yL m.Λ m.δ m.T₁ m.T₂, nB m, p, (zero_le.trans_lt hm.hTT), hc₀, hL₀, hL, hp,
    fun B h ε hε0 => ?_⟩
  exact win_step hm h hκ hr0 hag ha0.le (by linarith) (by linarith) (by linarith) hc0 hc4 hC1 hC2 hC3 hε hA₂.symm
    (by rw [← ha, ← hC₃]; linarith) hrand hε0

end IGBlueprint.Lib.ExtMillerWu
