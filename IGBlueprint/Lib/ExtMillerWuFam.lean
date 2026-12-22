import IGBlueprint.Lib.ExtMillerWuHits

/-!
# Miller–Wu, intersection dimension: families of intervals hit by a one-force process
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- A finite family of weighted disjoint intervals with mass and energy bounds. -/
structure Fam (α η x₀ x₁ c₀ L₀ ε : ℝ) (T : Finset ℕ) (l r w : ℕ → ℝ) (e : ℕ → ℕ → ℝ) : Prop where
  lo : ∀ i ∈ T, x₀ ≤ l i
  lr : ∀ i ∈ T, l i < r i
  hi : ∀ i ∈ T, r i ≤ x₁
  short : ∀ i ∈ T, 8 * (r i - l i) ≤ r i
  dis : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → r i ≤ l j ∨ r j ≤ l i
  w0 : ∀ i ∈ T, 0 ≤ w i
  e1 : ∀ i j, 1 ≤ e i j
  mass : c₀ ≤ ∑ i ∈ T, w i
  en : ∑ i ∈ T, ∑ j ∈ T, (if i = j then 0 else w i * w j * e i j * |r i - r j| ^ (-(α + η))) ≤ L₀
  dg : ∑ i ∈ T, w i ^ 2 * (r i - l i) ^ (-α) ≤ ε

/-- The weight of a hit. -/
def vv (α : ℝ) (l r w : ℕ → ℝ) (i : ℕ) : ℝ := w i * (r i - l i) ^ (-α)

/-- The good event of a family. -/
def FamEv (α c L ε : ℝ) (T : Finset ℕ) (l r w : ℕ → ℝ) (e : ℕ → ℕ → ℝ) {Ω : Type*}
    (H : ℝ → ℝ → Set Ω) : Set Ω :=
  {ω | c ≤ yS T (fun i => H (l i) (r i)) (vv α l r w) ω ∧
    eS T (fun i => H (l i) (r i)) (vv α l r w) e ω ≤ L ∧
    dS T (fun i => H (l i) (r i)) (vv α l r w) ω ≤ L * ε}

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ}

/-- **Families are hit with their mass and energy with positive probability.** -/
theorem Sys.fam_prob (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hn2 : ρ + 4 - κ / 2 < 2)
    (hκ4 : κ ≤ 4) (hfin : ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → ∃ t : ℝ≥0, ¬ Alive (dr T V ω) x t)
    {η x₀ x₁ c₀ L₀ : ℝ} (hη : 0 < η) (hη1 : η < al κ ρ) (hx0 : 0 < x₀) (hc0 : 0 < c₀) (hL0 : 0 < L₀) :
    ∃ p c L : ℝ, 0 < p ∧ 0 < c ∧ 0 < L ∧ ∀ (ε : ℝ) (S : Finset ℕ) (l r w : ℕ → ℝ) (e : ℕ → ℕ → ℝ),
      0 < ε → ε ≤ 1 → Fam (al κ ρ) η x₀ x₁ c₀ L₀ ε S l r w e →
      p ≤ P.real (FamEv (al κ ρ) c L ε S l r w e (Hv T V)) := by
  have hPp := h.bm.isProbabilityMeasure'
  have hα := al_pos h.hκ h.hρ hn
  obtain ⟨c, hc, hlow⟩ := h.le_prob hn hn2 hfin
  obtain ⟨C, hC, htwo⟩ := h.two_hits hn hκ4 hη hη1
  set α := al κ ρ with hαd
  set X := max x₁ x₀ with hX
  have hX0 : 0 < X := hx0.trans_le (le_max_right _ _)
  set K₁ := x₀ ^ (-α) with hK1
  have hK10 : 0 < K₁ := by positivity
  set K₂ := 2 * C * x₀ ^ (-α) * X ^ η with hK2
  have hK20 : 0 < K₂ := by positivity
  set μ := c * X ^ (-α) * c₀ with hμ
  have hμ0 : 0 < μ := by positivity
  set K := K₂ * L₀ with hK
  have hK0 : 0 < K := by positivity
  set M := K + K₁ with hM
  have hM0 : 0 < M := by positivity
  refine ⟨μ ^ 2 / (8 * M), μ / 2, max (16 * K * M / μ ^ 2) (16 * M / μ ^ 2 * K₁), by positivity,
    by positivity, lt_max_of_lt_left (by positivity), fun ε S l r w e hε hε1 hF => ?_⟩
  have hl0 : ∀ i ∈ S, 0 < l i := fun i hi => hx0.trans_le (hF.lo i hi)
  have hr0 : ∀ i ∈ S, 0 < r i := fun i hi => (hl0 i hi).trans (hF.lr i hi)
  have hd0 : ∀ i ∈ S, 0 < r i - l i := fun i hi => sub_pos.2 (hF.lr i hi)
  have hrX : ∀ i ∈ S, r i ≤ X := fun i hi => (hF.hi i hi).trans (le_max_left _ _)
  have hrx : ∀ i ∈ S, x₀ ≤ r i := fun i hi => (hF.lo i hi).trans (hF.lr i hi).le
  have hda : ∀ i ∈ S, 0 < (r i - l i) ^ α := fun i hi => Real.rpow_pos_of_pos (hd0 i hi) _
  have hinv : ∀ i ∈ S, (r i - l i) ^ (-α) * (r i - l i) ^ α = 1 := fun i hi => by
    rw [← Real.rpow_add (hd0 i hi), neg_add_cancel, Real.rpow_zero]
  have hm : ∀ i ∈ S, MeasurableSet (Hv T V (l i) (r i)) := fun i hi => h.meas_Hv (hl0 i hi) (hr0 i hi)
  have hv : ∀ i ∈ S, 0 ≤ vv α l r w i := fun i hi =>
    mul_nonneg (hF.w0 i hi) (Real.rpow_nonneg (hd0 i hi).le _)
  have p1 : ∀ i ∈ S, P.real (Hv T V (l i) (r i)) ≤ (r i - l i) ^ α * K₁ := fun i hi => by
    refine ENNReal.toReal_le_of_le_ofReal (mul_pos (hda i hi) hK10).le
      ((h.prob_le hn (hl0 i hi) (hF.lr i hi)).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx0 (hrx i hi)
      (neg_nonpos.2 hα.le)) (hda i hi).le
  have p2 : ∀ i ∈ S, c * X ^ (-α) * (r i - l i) ^ α ≤ P.real (Hv T V (l i) (r i)) := fun i hi => by
    have k := hlow (l i) (r i) (hl0 i hi) (hF.lr i hi) (hF.short i hi)
    refine le_trans ?_ ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 k)
    have := Real.rpow_le_rpow_of_nonpos (hr0 i hi) (hrX i hi) (neg_nonpos.2 hα.le)
    have := mul_le_mul_of_nonneg_left this (mul_pos hc (hda i hi)).le
    linarith
  have p3 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → P.real (Hv T V (l i) (r i) ∩ Hv T V (l j) (r j)) ≤
      (r i - l i) ^ α * (r j - l j) ^ α * (K₂ * |r i - r j| ^ (-(α + η))) := by
    have key : ∀ i ∈ S, ∀ j ∈ S, r i ≤ l j → P.real (Hv T V (l i) (r i) ∩ Hv T V (l j) (r j)) ≤
        (r i - l i) ^ α * (r j - l j) ^ α * (K₂ * |r i - r j| ^ (-(α + η))) := fun i hi j hj hij => by
      have hD : 0 < r j - r i := by have := hF.lr j hj; linarith
      have k := htwo (l i) (r i) (l j) (r j) (hl0 i hi) (hF.lr i hi) hij (hF.lr j hj)
      have hA := mul_pos (hda i hi) (hda j hj)
      have hDα := Real.rpow_pos_of_pos hD (-α)
      have hDη := Real.rpow_pos_of_pos hD (-η)
      have hXη := Real.rpow_pos_of_pos hX0 η
      rw [abs_sub_comm, abs_of_pos hD]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (k.trans (ENNReal.ofReal_le_ofReal ?_))
      have q1 : r i ^ (-α) ≤ x₀ ^ (-α) := Real.rpow_le_rpow_of_nonpos hx0 (hrx i hi)
        (neg_nonpos.2 hα.le)
      have q2 : 1 + (r i / (r j - r i)) ^ η ≤ 2 * (X ^ η * (r j - r i) ^ (-η)) := by
        have e : X ^ η * (r j - r i) ^ (-η) = (X / (r j - r i)) ^ η := by
          rw [Real.div_rpow hX0.le hD.le, Real.rpow_neg hD.le, div_eq_mul_inv]
        have a1 : 1 ≤ (X / (r j - r i)) ^ η := Real.one_le_rpow ((one_le_div hD).2 (by
          have := hr0 i hi; have := hrX j hj; linarith)) hη.le
        have a2 : (r i / (r j - r i)) ^ η ≤ (X / (r j - r i)) ^ η :=
          Real.rpow_le_rpow (div_pos (hr0 i hi) hD).le
            (div_le_div_of_nonneg_right (hrX i hi) hD.le) hη.le
        rw [e]; linarith
      have q0 : 0 ≤ 1 + (r i / (r j - r i)) ^ η := by
        have := Real.rpow_nonneg (div_pos (hr0 i hi) hD).le η
        linarith
      have q3 := mul_le_mul_of_nonneg_left (mul_le_mul q1 q2 q0 hK10.le)
        (mul_pos (mul_pos hC hA) hDα).le
      refine le_trans (le_of_eq (by ring)) (q3.trans (le_of_eq ?_))
      have e : (r j - r i) ^ (-(α + η)) = (r j - r i) ^ (-α) * (r j - r i) ^ (-η) := by
        rw [← Real.rpow_add hD]; congr 1; ring
      rw [e, hK2]; ring
    intro i hi j hj hij
    rcases hF.dis i hi j hj hij with h1 | h1
    · exact key i hi j hj h1
    · rw [inter_comm, abs_sub_comm, mul_comm ((r i - l i) ^ α)]
      exact key j hj i hi h1
  have main := hit_moment (P := P) (T := S) (H := fun i => Hv T V (l i) (r i)) (v := vv α l r w)
    (e := e) (μ := μ) (K := K) (ε := K₁ * ε) (V := M) hm hv hF.e1 hμ0 hK0 (by positivity)
    (by rw [hM]; have := mul_le_mul_of_nonneg_left hε1 hK10.le; linarith) ?_ ?_ ?_
  · refine main.trans (measureReal_mono (fun ω hω => ⟨hω.1, hω.2.1.trans (le_max_left _ _),
      hω.2.2.trans ?_⟩) (measure_ne_top _ _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
  · calc μ ≤ c * X ^ (-α) * ∑ i ∈ S, w i := mul_le_mul_of_nonneg_left hF.mass (by positivity)
      _ = ∑ i ∈ S, vv α l r w i * (c * X ^ (-α) * (r i - l i) ^ α) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [vv]
          linear_combination -(c * X ^ (-α) * w i) * hinv i hi
      _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (p2 i hi) (hv i hi)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hF.en hK20.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have he := zero_le_one.trans (hF.e1 i j)
      refine (mul_le_mul_of_nonneg_left (p3 i hi j hj hij) (mul_nonneg (mul_nonneg (hv i hi)
        (hv j hj)) he)).trans (le_of_eq ?_)
      rw [vv, vv]
      have h1 := hinv i hi
      have h2 := hinv j hj
      calc _ = w i * w j * e i j * (K₂ * |r i - r j| ^ (-(α + η))) *
            ((r i - l i) ^ (-α) * (r i - l i) ^ α) * ((r j - l j) ^ (-α) * (r j - l j) ^ α) := by ring
        _ = _ := by rw [h1, h2]; ring
  · calc _ ≤ ∑ i ∈ S, vv α l r w i ^ 2 * ((r i - l i) ^ α * K₁) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (p1 i hi) (sq_nonneg _)
      _ = K₁ * ∑ i ∈ S, w i ^ 2 * (r i - l i) ^ (-α) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [vv]
          linear_combination (w i ^ 2 * (r i - l i) ^ (-α) * K₁) * hinv i hi
      _ ≤ _ := mul_le_mul_of_nonneg_left hF.dg hK10.le

end IGBlueprint.Lib.ExtMillerWu
