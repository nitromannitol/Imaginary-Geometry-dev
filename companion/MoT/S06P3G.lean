import MoT.S06P3A
import MoT.Sk06Def
import MoT.S06P4Def

/-!
# 6.P3, part G: the net of centers

`net_point`: near each point of `[1,2] × [0,π]` there is a point of the grid of mesh `δ` with distance at least `3δ` from the two sides.
`refl_ge`: "each contains (after reflection if necessary) a disk of comparable radius". `net_sum`: the union bound.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P3

open Anc6

/-- The point `δ (a + i b)` of the grid. -/
def grid (δ : ℝ) (a b : ℕ) : ℂ := ⟨δ * a, δ * b⟩

theorem net_point {z : ℂ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 16) (hx : z.re ∈ Icc (1 : ℝ) 2) (hy : z.im ∈ Icc 0 π) :
    ∃ a b : ℕ, Mid (grid δ a b) δ ∧ ‖grid δ a b - z‖ ≤ 7 * δ ∧ δ * a ≤ 4 ∧ δ * b ≤ 4 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_le_four
  have fl : ∀ x : ℝ, 0 ≤ x → δ * ⌊x / δ⌋₊ ≤ x ∧ x - δ ≤ δ * ⌊x / δ⌋₊ := fun x hx => by
    have a1 := Nat.floor_le (div_nonneg hx h0.le)
    have a2 := (Nat.lt_floor_add_one (x / δ)).le
    rw [le_div_iff₀ h0] at a1
    rw [div_le_iff₀ h0] at a2
    constructor <;> linarith
  have key : ∀ y : ℝ, 0 ≤ y → |y - z.im| ≤ 5 * δ → 4 * δ ≤ y → y ≤ π - 3 * δ →
      ∃ a b : ℕ, Mid (grid δ a b) δ ∧ ‖grid δ a b - z‖ ≤ 7 * δ ∧ δ * a ≤ 4 ∧ δ * b ≤ 4 := fun y y0 y1 y2 y3 => by
    obtain ⟨a1, a2⟩ := fl z.re (by linarith [hx.1])
    obtain ⟨b1, b2⟩ := fl y y0
    rw [abs_le] at y1
    have k1 := hx.1; have k2 := hx.2
    refine ⟨⌊z.re / δ⌋₊, ⌊y / δ⌋₊, ⟨h0, h1, ?_, ?_, ?_, ?_⟩, ?_, by linarith, by linarith⟩
    · show 1 / 2 ≤ δ * _; linarith
    · show δ * _ ≤ 3; linarith
    · show 3 * δ ≤ δ * _; linarith
    · show δ * _ ≤ π - 3 * δ; linarith
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have r1 : |(grid δ ⌊z.re / δ⌋₊ ⌊y / δ⌋₊ - z).re| ≤ δ := by
        rw [Complex.sub_re, abs_le]; show -δ ≤ δ * _ - z.re ∧ δ * _ - z.re ≤ δ; constructor <;> linarith
      have r2 : |(grid δ ⌊z.re / δ⌋₊ ⌊y / δ⌋₊ - z).im| ≤ 6 * δ := by
        rw [Complex.sub_im, abs_le]; show -(6 * δ) ≤ δ * _ - z.im ∧ δ * _ - z.im ≤ 6 * δ; constructor <;> linarith [y1.1, y1.2]
      linarith
  rcases le_total z.im (π / 2) with h | h
  · refine key (z.im + 5 * δ) (by linarith [hy.1]) ?_ (by linarith [hy.1]) (by linarith)
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]
  · refine key (z.im - 5 * δ) (by linarith) ?_ (by linarith) (by linarith [hy.2])
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]

/-- **Every ball contains, after reflection if necessary, a disk of comparable radius around a point of the grid.** -/
theorem refl_ge {γ δ s : ℝ} (G : Fld rightStrip) {z : ℂ} (hz : z ∈ S06P4.cBand) (h0 : 0 < δ) (h1 : δ ≤ 1 / 16) (hs : 8 * δ < s) :
    ∃ a b : ℕ, Mid (grid δ a b) δ ∧ δ * a ≤ 4 ∧ δ * b ≤ 4 ∧ qArea γ G (Metric.ball (grid δ a b) δ) ≤ Sk06.reflArea γ G (S06P4.cylBall z s) := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z.im (-π)
  rw [zsmul_eq_mul] at hk
  set z₁ : ℂ := z + (k * (2 * π) : ℝ) * Complex.I with hz₁
  have r1 : z₁.re = z.re := by simp [hz₁]
  have i1 : z₁.im = z.im + k * (2 * π) := by simp [hz₁]
  have hmem : ∀ w : ℂ, ‖w - z₁‖ < s → w ∈ S06P4.cylBall z s := fun w hw => by
    refine ⟨-k, mem_ball_iff_norm.2 ?_⟩
    have e : w + ((-k : ℤ) * (2 * π) : ℝ) * Complex.I - z = w - z₁ := by rw [hz₁]; push_cast; ring
    rw [e]; exact hw
  unfold Sk06.reflArea
  rcases le_total 0 z₁.im with h | h
  · obtain ⟨a, b, hm, hd, ha, hb⟩ := net_point (z := z₁) h0 h1 (by rw [r1]; exact hz) ⟨h, by rw [i1]; linarith [hk.2]⟩
    refine ⟨a, b, hm, ha, hb, ?_⟩
    rw [Measure.add_apply]
    refine le_trans (measure_mono fun w hw => hmem w ?_) le_self_add
    have := norm_sub_le_norm_sub_add_norm_sub w (grid δ a b) z₁
    have := mem_ball_iff_norm.1 hw
    linarith
  · have i2 : (star z₁).im = -z₁.im := Complex.conj_im _
    have r2 : (star z₁).re = z₁.re := Complex.conj_re _
    obtain ⟨a, b, hm, hd, ha, hb⟩ := net_point (z := star z₁) h0 h1 (by rw [r2, r1]; exact hz)
      ⟨by rw [i2]; linarith, by rw [i2, i1]; linarith [hk.1]⟩
    refine ⟨a, b, hm, ha, hb, ?_⟩
    rw [Measure.add_apply]
    refine le_trans ((measure_mono fun w hw => ?_).trans (Measure.le_map_apply continuous_star.measurable.aemeasurable _)) le_add_self
    refine hmem (star w) ?_
    have e : star w - z₁ = star (w - star z₁) := by simp
    rw [e, norm_star]
    have := norm_sub_le_norm_sub_add_norm_sub w (grid δ a b) (star z₁)
    have := mem_ball_iff_norm.1 hw
    linarith

/-- Markov's inequality for the inverse. -/
theorem markov_inv {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ≥0∞} (hf : Measurable f) {t : ℝ≥0∞} (h0 : t ≠ 0) (h1 : t ≠ ⊤) :
    μ {x | f x < t} ≤ t * ∫⁻ x, (f x)⁻¹ ∂μ := by
  have h := mul_meas_ge_le_lintegral hf.inv t⁻¹ (μ := μ)
  have h2 : μ {x | f x < t} ≤ μ {x | t⁻¹ ≤ (f x)⁻¹} := measure_mono fun x hx => ENNReal.inv_le_inv.2 (le_of_lt hx)
  calc μ {x | f x < t} ≤ μ {x | t⁻¹ ≤ (f x)⁻¹} := h2
    _ = t * (t⁻¹ * μ {x | t⁻¹ ≤ (f x)⁻¹}) := by rw [← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
    _ ≤ _ := by gcongr; exact h

/-- **The union bound**, over the scales `2^{-n}` and the grids of mesh `2^{-(n+4)}`. -/
theorem net_sum {μ : Measure (Fld rightStrip)} {f : ℕ → ℕ → ℕ → Fld rightStrip → ℝ≥0∞} (hf : ∀ n a b, Measurable (f n a b)) {C Z : ℝ} (hC : 0 ≤ C)
    (hZ : 0 < Z) (p : ℕ → ℕ → ℕ → Prop)
    (h : ∀ n a b, p n a b → ∫⁻ G, (f n a b G)⁻¹ ∂μ ≤ ENNReal.ofReal (C * (((1 / 2 : ℝ) ^ (n + 4)) ^ 8)⁻¹)) :
    μ {G | ∃ n a b : ℕ, a < 2 ^ (n + 7) ∧ b < 2 ^ (n + 7) ∧ p n a b ∧ f n a b G < ENNReal.ofReal (Z * ((1 / 2 : ℝ) ^ n) ^ 11)} ≤
      ENNReal.ofReal (Z * C * 2 ^ 47) := by
  let E : ℕ → ℕ → ℕ → Set (Fld rightStrip) := fun n a b => {G | p n a b ∧ f n a b G < ENNReal.ofReal (Z * ((1 / 2 : ℝ) ^ n) ^ 11)}
  have hE : ∀ n a b, μ (E n a b) ≤ ENNReal.ofReal (Z * C * 2 ^ 32 * (1 / 8 : ℝ) ^ n) := fun n a b => by
    by_cases hp : p n a b
    · have e : E n a b = {G | f n a b G < ENNReal.ofReal (Z * ((1 / 2 : ℝ) ^ n) ^ 11)} := by simp [E, hp]
      rw [e]
      refine (markov_inv (hf n a b) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_
      refine (mul_le_mul_right (h n a b hp) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e1 : (1 / 8 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
      rw [e1, pow_add]
      field_simp
    · have e : E n a b = ∅ := by simp [E, hp]
      rw [e, measure_empty]; exact zero_le
  have hsub : {G | ∃ n a b : ℕ, a < 2 ^ (n + 7) ∧ b < 2 ^ (n + 7) ∧ p n a b ∧ f n a b G < ENNReal.ofReal (Z * ((1 / 2 : ℝ) ^ n) ^ 11)} ⊆
      ⋃ n : ℕ, ⋃ a ∈ Finset.range (2 ^ (n + 7)), ⋃ b ∈ Finset.range (2 ^ (n + 7)), E n a b := by
    rintro G ⟨n, a, b, ha, hb, hp, hG⟩
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨n, a, ha, b, hb, hp, hG⟩
  have hn : ∀ n : ℕ, μ (⋃ a ∈ Finset.range (2 ^ (n + 7)), ⋃ b ∈ Finset.range (2 ^ (n + 7)), E n a b) ≤
      ENNReal.ofReal (Z * C * 2 ^ 46 * (1 / 2 : ℝ) ^ n) := fun n => by
    calc _ ≤ ∑ a ∈ Finset.range (2 ^ (n + 7)), ∑ b ∈ Finset.range (2 ^ (n + 7)), μ (E n a b) :=
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ => measure_biUnion_finset_le _ _)
      _ ≤ ∑ _a ∈ Finset.range (2 ^ (n + 7)), ∑ _b ∈ Finset.range (2 ^ (n + 7)), ENNReal.ofReal (Z * C * 2 ^ 32 * (1 / 8 : ℝ) ^ n) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hE n a b
      _ = ENNReal.ofReal (Z * C * 2 ^ 46 * (1 / 2 : ℝ) ^ n) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e1 : (1 / 8 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have e2 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
          push_cast
          rw [e1, pow_add]
          calc _ = Z * C * 2 ^ 46 * (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) ^ 2 := by ring
            _ = _ := by rw [e2]; ring
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hn).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
  congr 1; ring

end MoT.S06P3
