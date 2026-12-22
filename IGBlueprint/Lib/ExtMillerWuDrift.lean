import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Miller–Wu, boundary dimension: the drift inequalities

Real inequalities in `φ = b/A ∈ (0,1]`, `w = (b - T)/T ≥ 0`, with `n = ρ + 4 - κ/2`, `s = ρ + 2`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.ExtMillerWu

/-- A linear term in `w` is a small constant plus a multiple of `(w/(1+w))^e w`. -/
theorem wsplit {R m d e : ℝ} (hR : 0 ≤ R) (hm : 0 < m) (hd : 0 < d) (he : 0 ≤ e) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w : ℝ, 0 ≤ w → R * w ≤ m + L * (w / (1 + w)) ^ e * (d * w) := by
  have hR1 : 0 < R + 1 := by linarith
  set w₀ := m / (R + 1) with hw₀
  have hw0 : 0 < w₀ := by positivity
  set u := (w₀ / (1 + w₀)) ^ e with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨R / (d * u), by positivity, fun w hw => ?_⟩
  have hY : 0 ≤ (w / (1 + w)) ^ e := Real.rpow_nonneg (by positivity) _
  rcases le_total w w₀ with h | h
  · have h1 : R * w ≤ m := by
      have : (R + 1) * w ≤ m := by rw [hw₀, le_div_iff₀ hR1] at h; linarith
      nlinarith
    have : 0 ≤ R / (d * u) * (w / (1 + w)) ^ e * (d * w) := by positivity
    linarith
  · have h1 : u ≤ (w / (1 + w)) ^ e := by
      refine Real.rpow_le_rpow (by positivity) ?_ he
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : R / (d * u) * u * (d * w) ≤ R / (d * u) * (w / (1 + w)) ^ e * (d * w) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    have h3 : R / (d * u) * u * (d * w) = R * w := by field_simp
    linarith

/-- The share of the exponent put on `ψ`. -/
theorem exists_share {ρ : ℝ} (_hρ : -2 < ρ) : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ρ < t * (ρ + 2) := by
  rcases le_or_gt ρ (-1) with h | h
  · exact ⟨0, le_rfl, one_pos, by linarith⟩
  · refine ⟨(ρ + 1) / (ρ + 2), by have : 0 < ρ + 1 := by linarith
                                  have : 0 < ρ + 2 := by linarith
                                  positivity, ?_, ?_⟩
    · rw [div_lt_one (by linarith)]; linarith
    · rw [div_mul_cancel₀ _ (by linarith)]; linarith

theorem sq_share {κ q t : ℝ} (hκ : 0 < κ) (hq : 0 < q) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    κ * (q - t * q) ^ 2 ≤ κ * q ^ 2 := by
  refine mul_le_mul_of_nonneg_left ?_ hκ.le
  have h1 : t * q ≤ q := by nlinarith
  have h2 : 0 ≤ t * q := mul_nonneg ht0 hq.le
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

theorem abs_term {ρ q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) : ρ * q * w ≤ q * |ρ| * w := by
  have := mul_le_mul_of_nonneg_right (le_abs_self ρ) (mul_nonneg hq.le hw)
  linarith

theorem sep_k1 {κ ρ n q η φ w : ℝ} (hq : 0 < q) (hη : 0 < η) (hη1 : η ≤ q * n / 16)
    (hκ : κ * q ^ 2 ≤ q * n / 2) (hφ : φ ≤ 1) (hw : 0 ≤ w) :
    -(q * (n + 2)) + κ * q ^ 2 / 2 + ρ * q * w + 2 * (q + η) * φ ≤
      -(q * n) * (5 / 8) + q * |ρ| * w := by
  have h1 := abs_term (ρ := ρ) hq hw
  have h2 : (q + η) * φ ≤ q + η := mul_le_of_le_one_right (by linarith) hφ
  linarith

theorem sep_k2 {κ ρ n q t η φ w : ℝ} (hκ : 0 < κ) (hq : 0 < q) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hη : 0 < η) (hη1 : η ≤ q * n * (1 - t) / 16) (hκq : κ * q ^ 2 ≤ q * n * (1 - t) / 2)
    (_hqn : 0 < q * n * (1 - t)) (hφ : φ ≤ 1) :
    -(2 * (t * q)) - (q - t * q) * (n + 2) + κ * (q - t * q) ^ 2 / 2
      + (ρ * (q - t * q) - 2 * (t * q)) * w + 2 * (q + η) * φ ≤
      -(q * (t * (ρ + 2) - ρ) * w) := by
  have e1 : (ρ * (q - t * q) - 2 * (t * q)) * w = -(q * (t * (ρ + 2) - ρ) * w) := by ring
  have e2 := sq_share hκ hq ht0 ht1
  have e3 : -(2 * (t * q)) - (q - t * q) * (n + 2) = -(q * n * (1 - t)) - 2 * q := by ring
  have h2 : (q + η) * φ ≤ q + η := mul_le_of_le_one_right (by linarith) hφ
  rw [e1, e3]
  linarith

/-- **Separation after the approach of the left point.** -/
theorem drift_sep {κ ρ n t : ℝ} (hκ : 0 < κ) (hn : 0 < n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hts : ρ < t * (ρ + 2)) {q : ℝ} (hq : 0 < q) (hqκ : κ * q ≤ n * (1 - t) / 2) :
    ∃ η L : ℝ, 0 < η ∧ 0 ≤ L ∧ ∀ φ w X : ℝ, φ ≤ 1 → φ ≤ X → 0 ≤ φ → 0 ≤ w →
      2 * η * φ + X * ((-(q * (n + 2)) + κ * q ^ 2 / 2 + ρ * q * w + 2 * (q + η) * φ) +
        L * (w / (1 + w)) ^ (t * q) * (-(2 * (t * q)) - (q - t * q) * (n + 2)
          + κ * (q - t * q) ^ 2 / 2 + (ρ * (q - t * q) - 2 * (t * q)) * w + 2 * (q + η) * φ)) ≤ 0 := by
  have hu : 0 < 1 - t := by linarith
  have hd0 : 0 < q * (t * (ρ + 2) - ρ) := mul_pos hq (by linarith)
  have hqn : 0 < q * n := by positivity
  have hqnt : 0 < q * n * (1 - t) := by positivity
  obtain ⟨L, hL0, hL⟩ := wsplit (R := q * |ρ|) (m := q * n / 8) (e := t * q) (by positivity)
    (by positivity) hd0 (mul_nonneg ht0 hq.le)
  have hle : q * n * (1 - t) ≤ q * n := by
    have : 0 ≤ q * n * t := by positivity
    linarith
  have hκq : κ * q ^ 2 ≤ q * n * (1 - t) / 2 := by
    have := mul_le_mul_of_nonneg_left hqκ hq.le
    linarith
  refine ⟨q * n * (1 - t) / 16, L, by positivity, hL0, fun φ w X hφ hX hφ0 hw => ?_⟩
  have hX0 : 0 ≤ X := hφ0.trans hX
  have hY : 0 ≤ (w / (1 + w)) ^ (t * q) := Real.rpow_nonneg (by positivity) _
  have k1 := sep_k1 (κ := κ) (ρ := ρ) (n := n) (w := w) hq (show 0 < q * n * (1 - t) / 16 by positivity)
    (by linarith) (by linarith) hφ hw
  have k2 := sep_k2 (ρ := ρ) (n := n) (w := w) hκ hq ht0 ht1
    (show 0 < q * n * (1 - t) / 16 by positivity) le_rfl hκq hqnt hφ
  have k3 := mul_le_mul_of_nonneg_left k2 (mul_nonneg hL0 hY)
  have k4 := hL w hw
  have k5 : 2 * (q * n * (1 - t) / 16) * φ ≤ X * (q * n / 8) := by
    have h1 : X * (q * n * (1 - t)) ≤ X * (q * n) := mul_le_mul_of_nonneg_left hle hX0
    have h2 : φ * (q * n * (1 - t)) ≤ X * (q * n * (1 - t)) :=
      mul_le_mul_of_nonneg_right hX hqnt.le
    linarith
  have k6 := mul_le_mul_of_nonneg_left (add_le_add k1 k3) hX0
  have k7 : X * (-(q * n) * (5 / 8) + q * |ρ| * w + L * (w / (1 + w)) ^ (t * q) *
      -(q * (t * (ρ + 2) - ρ) * w)) ≤ X * (-(q * n) / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hX0
    linarith
  have k8 : 0 ≤ X * (q * n) := by positivity
  linarith

/-- **The angle is not small at a given scale.** -/
theorem drift_angle {κ s n : ℝ} (hs : 0 < s) (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    (hpκ : κ * p ≤ n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w : ℝ, 0 < w →
      (w / (1 + w)) ^ (-p) * ((2 + s * p) * w - p * n + κ * p ^ 2 / 2) - L * (2 * w) ≤ 0 := by
  set w₀ := p * n / 2 / (2 + s * p) with hw₀
  have h2 : 0 < 2 + s * p := by positivity
  have hw0 : 0 < w₀ := by positivity
  set u := (w₀ / (1 + w₀)) ^ (-p) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨u * (2 + s * p) / 2, by positivity, fun w hw => ?_⟩
  have hY : 0 < (w / (1 + w)) ^ (-p) := Real.rpow_pos_of_pos (by positivity) _
  have hκ2 : κ * p ^ 2 ≤ p * n := by nlinarith
  rcases le_total w w₀ with h | h
  · have h1 : (2 + s * p) * w ≤ p * n / 2 := by
      rw [hw₀, le_div_iff₀ h2] at h; linarith
    have h3 : (w / (1 + w)) ^ (-p) * ((2 + s * p) * w - p * n + κ * p ^ 2 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hY.le (by linarith)
    have : 0 ≤ u * (2 + s * p) / 2 * (2 * w) := by positivity
    linarith
  · have h1 : (w / (1 + w)) ^ (-p) ≤ u := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : (w / (1 + w)) ^ (-p) * ((2 + s * p) * w - p * n + κ * p ^ 2 / 2) ≤
        (w / (1 + w)) ^ (-p) * ((2 + s * p) * w) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hY.le
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (2 + s * p) * w by positivity)
    nlinarith

theorem eat_a1 {n m φ : ℝ} (h1 : m ≤ n) (h2 : m ≤ 2 - n) (h0 : 0 ≤ φ) (hφ : φ ≤ 1) :
    (n - 2) - 2 * n * φ + 2 * φ ≤ -m := by
  have a1 := mul_le_mul_of_nonneg_left h1 h0
  have a2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - φ by linarith)
  linarith

theorem eat_eta {η φ w : ℝ} (hη : 0 < η) (hφ : φ ≤ 1) (hw : 0 ≤ w) :
    2 * η * φ * (1 + w) - 2 * η * φ ^ 2 ≤ 2 * η + 2 * η * w := by
  have h1 : φ * (η * (1 + w)) ≤ η * (1 + w) := mul_le_of_le_one_left (by positivity) hφ
  have h3 : 0 ≤ 2 * η * φ ^ 2 := by positivity
  linarith

theorem eat_k1 {κ ρ n m p d η φ w : ℝ} (hp : 0 < p) (hη : 0 < η) (hη1 : η ≤ p * m / 16)
    (hηd : η ≤ d / 4) (hκ : κ * p ^ 2 ≤ p * m / 2) (h1 : m ≤ n) (h2 : m ≤ 2 - n)
    (h0 : 0 ≤ φ) (hφ : φ ≤ 1) (hw : 0 ≤ w) :
    p * (n - 2) + κ * p ^ 2 / 2 + ρ * p * w - 2 * n * p * φ + 2 * p * φ
      + (2 * η * φ * (1 + w) - 2 * η * φ ^ 2) ≤ -(p * m) * (5 / 8) + (p * |ρ| + d / 2) * w := by
  have a1 := mul_le_mul_of_nonneg_left (eat_a1 h1 h2 h0 hφ) hp.le
  have a2 := abs_term (ρ := ρ) hp hw
  have a3 := eat_eta (w := w) hη hφ hw
  have a4 := mul_le_mul_of_nonneg_right hηd hw
  linarith

theorem eat_k2 {κ ρ n m p t η φ w : ℝ} (hκ0 : 0 < κ) (hp : 0 < p) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hη : 0 < η) (hη1 : η ≤ p * m * (1 - t) / 16) (hηd : η ≤ p * (t * (ρ + 2) - ρ) / 4)
    (hκ : κ * p ^ 2 ≤ p * m * (1 - t) / 2) (h1 : m ≤ n) (h2 : m ≤ 2 - n)
    (_hpm : 0 < p * m * (1 - t)) (h0 : 0 ≤ φ) (hφ : φ ≤ 1) (hw : 0 ≤ w) :
    (p - t * p) * (n - 2) - 2 * (t * p) + κ * (p - t * p) ^ 2 / 2
      + (ρ * (p - t * p) - 2 * (t * p)) * w - 2 * n * (p - t * p) * φ + 2 * p * φ
      + (2 * η * φ * (1 + w) - 2 * η * φ ^ 2) ≤ -(p * (t * (ρ + 2) - ρ) / 2 * w) := by
  have a1 := mul_le_mul_of_nonneg_left (eat_a1 h1 h2 h0 hφ)
    (show 0 ≤ p * (1 - t) from mul_nonneg hp.le (by linarith))
  have e1 : (ρ * (p - t * p) - 2 * (t * p)) * w = -(p * (t * (ρ + 2) - ρ) * w) := by ring
  have e2 := sq_share hκ0 hp ht0 ht1
  have a3 := eat_eta (w := w) hη hφ hw
  have a4 := mul_le_mul_of_nonneg_right hηd hw
  have a5 : 0 ≤ 2 * (t * p) * (1 - φ) := mul_nonneg (by positivity) (by linarith)
  rw [e1]
  linarith

/-- **The left point is swallowed soon after the approach of the right point.** -/
theorem drift_eat {κ ρ n t : ℝ} (hκ : 0 < κ) (hn : 0 < n) (hn2 : n < 2) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hts : ρ < t * (ρ + 2)) {p : ℝ} (hp : 0 < p)
    (hpκ : κ * p ≤ min n (2 - n) * (1 - t) / 2) :
    ∃ η L : ℝ, 0 < η ∧ 0 ≤ L ∧ ∀ φ w X : ℝ, φ ≤ 1 → φ ≤ X → 0 ≤ φ → 0 ≤ w →
      2 * η * φ * (1 + w) - 2 * η * φ ^ 2 + X * ((p * (n - 2) + κ * p ^ 2 / 2 + ρ * p * w
          - 2 * n * p * φ + 2 * p * φ + (2 * η * φ * (1 + w) - 2 * η * φ ^ 2)) +
        L * (w / (1 + w)) ^ (t * p) * ((p - t * p) * (n - 2) - 2 * (t * p)
          + κ * (p - t * p) ^ 2 / 2 + (ρ * (p - t * p) - 2 * (t * p)) * w
          - 2 * n * (p - t * p) * φ + 2 * p * φ + (2 * η * φ * (1 + w) - 2 * η * φ ^ 2))) ≤ 0 := by
  have hu : 0 < 1 - t := by linarith
  set m := min n (2 - n)
  have hm0 : 0 < m := lt_min hn (by linarith)
  have hmn : m ≤ n := min_le_left _ _
  have hmn' : m ≤ 2 - n := min_le_right _ _
  set d := p * (t * (ρ + 2) - ρ) with hd
  have hd0 : 0 < d := mul_pos hp (by linarith)
  have hpm : 0 < p * m := by positivity
  have hpmt : 0 < p * m * (1 - t) := by positivity
  have hle : p * m * (1 - t) ≤ p * m := by
    have : 0 ≤ p * m * t := by positivity
    linarith
  obtain ⟨L, hL0, hL⟩ := wsplit (R := p * |ρ| + d) (m := p * m / 8) (d := d / 2) (e := t * p)
    (by positivity) (by positivity) (by positivity) (mul_nonneg ht0 hp.le)
  have hη0 : 0 < min (d / 4) (p * m * (1 - t) / 16) := lt_min (by positivity) (by positivity)
  have hηd : min (d / 4) (p * m * (1 - t) / 16) ≤ d / 4 := min_le_left _ _
  have hηm : min (d / 4) (p * m * (1 - t) / 16) ≤ p * m * (1 - t) / 16 := min_le_right _ _
  set η := min (d / 4) (p * m * (1 - t) / 16)
  have hκp : κ * p ^ 2 ≤ p * m * (1 - t) / 2 := by
    have := mul_le_mul_of_nonneg_left hpκ hp.le
    linarith
  refine ⟨η, L, hη0, hL0, fun φ w X hφ hX hφ0 hw => ?_⟩
  have hX0 : 0 ≤ X := hφ0.trans hX
  have hY : 0 ≤ (w / (1 + w)) ^ (t * p) := Real.rpow_nonneg (by positivity) _
  have k1 := eat_k1 (κ := κ) (ρ := ρ) (w := w) hp hη0 (by linarith) hηd (by linarith) hmn hmn'
    hφ0 hφ hw
  have k2 := eat_k2 (ρ := ρ) (w := w) hκ hp ht0 ht1 hη0 hηm hηd hκp hmn hmn' hpmt hφ0 hφ hw
  rw [← hd] at k2
  have k3 := mul_le_mul_of_nonneg_left k2 (mul_nonneg hL0 hY)
  have k4 := hL w hw
  have h2 : 2 * η + 2 * η * w ≤ p * m / 8 + d / 2 * w := by
    have := mul_le_mul_of_nonneg_right hηd hw
    linarith
  have h3 : 0 ≤ 2 * η + 2 * η * w := by positivity
  have k5 : 2 * η * φ * (1 + w) - 2 * η * φ ^ 2 ≤ X * (p * m / 8 + d / 2 * w) := by
    have h1 : 2 * η * φ * (1 + w) - 2 * η * φ ^ 2 ≤ φ * (2 * η + 2 * η * w) := by
      have : 0 ≤ 2 * η * φ ^ 2 := by positivity
      linarith
    exact h1.trans (mul_le_mul hX h2 h3 hX0)
  have k6 := mul_le_mul_of_nonneg_left (add_le_add k1 k3) hX0
  have k7 : X * (p * m / 8 + d / 2 * w) + X * (-(p * m) * (5 / 8) + (p * |ρ| + d / 2) * w
      + L * (w / (1 + w)) ^ (t * p) * (-(d / 2 * w))) ≤ 0 := by
    rw [← mul_add]
    refine mul_nonpos_of_nonneg_of_nonpos hX0 ?_
    linarith
  linarith

end IGBlueprint.Lib.ExtMillerWu
