import IGBlueprint.Lib.N29_4WeightedQV

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open InteractingSLE.Ito.GenCont MathFin MathFin.LevyQuadraticSums

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ} {K L : ℝ}

/-- The general bounded-bracket quadratic estimate also works with a
uniform bound on total variation, without assuming an increasing clock. -/
theorem integral_quadError_sq_le_variation (hM : Martingale M F P)
    (hM2 : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hK : ∀ t ω, |M t ω| ≤ K) (hL : ∀ t ω, |A t ω| ≤ L)
    {V : ℝ} {π : ℕ → ℝ≥0} (hπ : Monotone π) (n : ℕ)
    (hvar : ∀ ω, (∑ k ∈ range n, |A (π (k+1)) ω-A (π k) ω|) ≤ V)
    {δ ε : Ω → ℝ} (hδm : Measurable δ) (hεm : Measurable ε)
    (hδ0 : ∀ ω, 0 ≤ δ ω) (hδb : ∀ ω, δ ω ≤ 2 * K)
    (hε0 : ∀ ω, 0 ≤ ε ω) (hεb : ∀ ω, ε ω ≤ 2 * L)
    (hδ : ∀ ω, ∀ k ∈ range n, |M (π (k + 1)) ω - M (π k) ω| ≤ δ ω)
    (hε : ∀ ω, ∀ k ∈ range n, |A (π (k + 1)) ω - A (π k) ω| ≤ ε ω) :
    (∫ ω, quadError M A π n ω ^ 2 ∂P) ≤
      4 * (∫ ω, δ ω ^ 4 ∂P) + 8 * L * (∫ ω, δ ω ^ 2 ∂P) +
        4 * V * ∫ ω, ε ω ∂P := by
  let Y : ℕ → Ω → ℝ := fun k ω => (M (π (k + 1)) ω - M (π k) ω) ^ 2 -
    (A (π (k + 1)) ω - A (π k) ω)
  have hY (k : ℕ) : MemLp (Y k) 2 P := memLp_centred hM hM2 hK hL _ _ 2
  have hiS : Integrable (fun ω => (∑ k ∈ range n, Y k ω) ^ 2) P :=
    (memLp_finsetSum _ fun k _ => hY k).integrable_sq
  have hiδ (p : ℕ) : Integrable (fun ω => δ ω ^ p) P :=
    (memLp_of_abs_le (hδm.pow_const p).aestronglyMeasurable
      (C := (2 * K) ^ p) (fun ω => by
        rw [abs_pow, abs_of_nonneg (hδ0 ω)]
        exact pow_le_pow_left₀ (hδ0 ω) (hδb ω) p) 1).integrable le_rfl
  have hiε : Integrable ε P := (memLp_of_abs_le hεm.aestronglyMeasurable
    (fun ω => by rw [abs_of_nonneg (hε0 ω)]; exact hεb ω) 1).integrable le_rfl
  have htel (ω : Ω) : (∑ k ∈ range n, (A (π (k + 1)) ω - A (π k) ω)) =
      A (π n) ω - A (π 0) ω := sum_range_sub (fun k => A (π k) ω) n
  have hAb (ω : Ω) : A (π n) ω - A (π 0) ω ≤ 2 * L :=
    (le_abs_self _).trans (abs_sub_le_two_mul hL _ _ ω)
  have hpt (ω : Ω) : (∑ k ∈ range n, Y k ω ^ 2) ≤
      2 * δ ω ^ 4 + (∑ k ∈ range n, Y k ω) ^ 2 / 2 +
        4 * L * δ ω ^ 2 + 2 * V * ε ω := by
    have hcell (k : ℕ) (hk : k ∈ range n) : Y k ω ^ 2 ≤
        2 * δ ω ^ 2 * (M (π (k + 1)) ω - M (π k) ω) ^ 2 +
          2 * ε ω * |A (π (k + 1)) ω - A (π k) ω| := by
      have ha0 := abs_nonneg (A (π (k + 1)) ω - A (π k) ω)
      have haε := hε ω k hk
      have hx : (M (π (k + 1)) ω - M (π k) ω) ^ 2 ≤ δ ω ^ 2 :=
        sq_le_sq' (abs_le.1 (hδ ω k hk)).1 (abs_le.1 (hδ ω k hk)).2
      dsimp only [Y]
      nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (M (π (k + 1)) ω - M (π k) ω)),
        mul_le_mul_of_nonneg_right haε ha0, sq_abs (A (π (k + 1)) ω - A (π k) ω),
        sq_nonneg ((M (π (k + 1)) ω - M (π k) ω) ^ 2 +
          (A (π (k + 1)) ω - A (π k) ω))]
    have hsum : (∑ k ∈ range n, (M (π (k + 1)) ω - M (π k) ω) ^ 2) =
        (∑ k ∈ range n, Y k ω) + (A (π n) ω - A (π 0) ω) := by
      simp only [Y, sum_sub_distrib, htel, sub_add_cancel]
    calc
      (∑ k ∈ range n, Y k ω ^ 2) ≤ ∑ k ∈ range n,
          (2 * δ ω ^ 2 * (M (π (k + 1)) ω - M (π k) ω) ^ 2 +
            2 * ε ω * |A (π (k + 1)) ω - A (π k) ω|) := sum_le_sum hcell
      _ = 2 * δ ω ^ 2 * ((∑ k ∈ range n, Y k ω) + (A (π n) ω - A (π 0) ω)) +
          2 * ε ω * (∑ k ∈ range n, |A (π (k+1)) ω-A (π k) ω|) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum]
      _ ≤ _ := by
        nlinarith [sq_nonneg (2 * δ ω ^ 2 - ∑ k ∈ range n, Y k ω),
          mul_le_mul_of_nonneg_right (hAb ω) (sq_nonneg (δ ω)),
          mul_le_mul_of_nonneg_right (hvar ω) (hε0 ω)]
  have i₁ : Integrable (fun ω => 2 * δ ω ^ 4 + (∑ k ∈ range n, Y k ω) ^ 2 / 2) P :=
    ((hiδ 4).const_mul 2).add (hiS.div_const 2)
  have i₂ : Integrable (fun ω => 2 * δ ω ^ 4 + (∑ k ∈ range n, Y k ω) ^ 2 / 2 +
      4 * L * δ ω ^ 2) P := i₁.add ((hiδ 2).const_mul (4 * L))
  have i₃ : Integrable (fun ω => 2 * δ ω ^ 4 + (∑ k ∈ range n, Y k ω) ^ 2 / 2 +
      4 * L * δ ω ^ 2 + 2 * V * ε ω) P := i₂.add (hiε.const_mul (2 * V))
  have hi := integral_mono (integrable_finsetSum _ fun k _ => (hY k).integrable_sq) i₃ hpt
  rw [integral_finsetSum _ fun k _ => (hY k).integrable_sq,
    integral_add i₂ (hiε.const_mul (2 * V)), integral_add i₁ ((hiδ 2).const_mul (4 * L)),
    integral_add ((hiδ 4).const_mul 2) (hiS.div_const 2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_div] at hi
  have he := integral_sq_sum_centred hM hM2 hK hL hπ n
  change (∫ ω, (∑ k ∈ range n, Y k ω) ^ 2 ∂P) = _ at he
  rw [← he] at hi
  change (∫ ω, (∑ k ∈ range n, Y k ω) ^ 2 ∂P) ≤ _
  linarith

theorem tendsto_integral_quadError_sq_variation (hM : Martingale M F P)
    (hM2 : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hK : ∀ t ω, |M t ω| ≤ K) (hL : ∀ t ω, |A t ω| ≤ L)
    (hMc : ∀ ω, Continuous (M · ω))
    (hAc : ∀ ω, Continuous (A · ω)) (s t : ℝ≥0) {V : ℝ}
    (hvar : ∀ ω n, (∑ k ∈ range n, |A (unifPartIcc s t n (k+1)) ω-A (unifPartIcc s t n k) ω|) ≤ V) :
    Tendsto (fun n => ∫ ω, quadError M A (unifPartIcc s t n) n ω ^ 2 ∂P) atTop (𝓝 0) := by
  have hMm (r : ℝ≥0) := ((hM.stronglyAdapted r).mono (F.le r)).measurable
  have hAmeas (r : ℝ≥0) :=
    ((stronglyAdapted_of_martingale_sq_sub hM hM2 r).mono (F.le r)).measurable
  have hlim : Tendsto (fun n =>
      4 * (∫ ω, maxIncr M s t n ω ^ 4 ∂P) +
        8 * L * (∫ ω, maxIncr M s t n ω ^ 2 ∂P) +
          4 * V * ∫ ω, maxIncr A s t n ω ∂P) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero, add_zero] using
      (((tendsto_integral_maxIncr_pow hMm hK hMc s t four_ne_zero).const_mul 4).add
        ((tendsto_integral_maxIncr_pow hMm hK hMc s t two_ne_zero).const_mul (8 * L))).add
        ((tendsto_integral_maxIncr_pow hAmeas hL hAc s t one_ne_zero).const_mul (4 * V))
  refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) ?_ hlim
  exact fun n => integral_quadError_sq_le_variation hM hM2 hK hL (unifPartIcc_mono s t n) n (fun ω => hvar ω n)
    (measurable_maxIncr hMm s t n) (measurable_maxIncr hAmeas s t n)
    (maxIncr_nonneg s t n) (maxIncr_le hK s t n)
    (maxIncr_nonneg s t n) (maxIncr_le hL s t n)
    (fun ω k hk => abs_le_maxIncr s t hk ω) (fun ω k hk => abs_le_maxIncr s t hk ω)

end IGBlueprint.Lib.N29_4
