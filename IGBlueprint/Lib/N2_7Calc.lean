import IGBlueprint.Chordal
import IGBlueprint.Lib.BesselRec

/-!
# Node 2.7: pieces of the swallowing calculation (IG.tex 957-990)

Steps of the printed route that do not need the time change:

* `abel_id`, `abel_lower` (step 4, lines 975-978): summation by parts against decreasing
  weights `w_i` with `w_m = 0`; nearer partial sums at least `-2 + ε` give
  `2 w_0 + Σ r_i w_i ≥ ε w_0`.
* `exists_margin`: nearer cumulatives above `-2` are at least `-2 + ε` for one `ε > 0`
  (the cumulative takes finitely many values).
* `ae_exists_zero_after`, `ae_frequently_nonpos` (Brownian recurrence, lines 985 and 990):
  almost surely a Brownian motion is `≤ 0` at arbitrarily late times. Proof through the
  recurrence of Bessel paths of `BesselRec`: at a zero of `X = B + ∫ c/X` one has `B ≤ 0`.
* `not_tendsto_zero_of_osc`, `ae_not_tendsto_zero` (step 6, lines 989-990): if
  `log Y = -a β + c τ + R` with `c ≥ 0`, `R` bounded below and `β ≤ 0` at arbitrarily late
  times, then `Y` does not tend to `0`.
* `avoid_le_iff`: `c = s + 2 - q/2 ≥ 0` is `s ≥ avoid q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE.Bessel
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_7Calc

open IGBlueprint

/-! ## Summation by parts (step 4) -/

theorem abel_id (r w : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), r i * w i =
      ∑ j ∈ Finset.range m, (∑ i ∈ Finset.range (j + 1), r i) * (w j - w (j + 1)) +
        (∑ i ∈ Finset.range (m + 1), r i) * w m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i => r i * w i) (n + 1), ih,
      Finset.sum_range_succ (fun j => (∑ i ∈ Finset.range (j + 1), r i) * (w j - w (j + 1))) n,
      Finset.sum_range_succ r (n + 1)]
    ring

/-- **Summation by parts** (IG.tex 975-978): with `w` decreasing on `0..m`, `w m = 0`, and every
nearer partial sum at least `-2 + ε`, one has `ε w 0 ≤ 2 w 0 + Σ_{i ≤ m} r i w i`. -/
theorem abel_lower (r w : ℕ → ℝ) (m : ℕ) (ε : ℝ) (hw : ∀ j < m, w (j + 1) ≤ w j)
    (hwm : w m = 0) (hS : ∀ j < m, -2 + ε ≤ ∑ i ∈ Finset.range (j + 1), r i) :
    ε * w 0 ≤ 2 * w 0 + ∑ i ∈ Finset.range (m + 1), r i * w i := by
  rw [abel_id, hwm, mul_zero, add_zero]
  have h1 : ∑ j ∈ Finset.range m, (-2 + ε) * (w j - w (j + 1)) ≤
      ∑ j ∈ Finset.range m, (∑ i ∈ Finset.range (j + 1), r i) * (w j - w (j + 1)) :=
    Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (hS j (Finset.mem_range.1 hj))
        (sub_nonneg.2 (hw j (Finset.mem_range.1 hj)))
  have h2 : ∑ j ∈ Finset.range m, (w j - w (j + 1)) = w 0 - w m := Finset.sum_range_sub' w m
  rw [← Finset.mul_sum, h2, hwm] at h1
  linarith

/-! ## A uniform margin above `-2` -/

/-- The nearer cumulatives of a side, all above `-2`, are at least `-2 + ε` for one `ε > 0`. -/
theorem exists_margin (w : Word) (s : Side) (x : ℝ) (h : w.nearerLegal s x) :
    ∃ ε > 0, ∀ r, 0 ≤ r → r < |x| → -2 + ε ≤ w.cum s r := by
  set l := w.atSide s with hl
  set V : Finset ℝ := (Finset.univ : Finset (Finset (Fin l.length))).image
    (fun S => ∑ i ∈ S, (l.get i).2) with hV
  have hmem : ∀ r, w.cum s r ∈ V := fun r => by
    refine Finset.mem_image.2 ⟨Finset.univ.filter (fun i : Fin l.length => |(l.get i).1| ≤ r),
      Finset.mem_univ _, ?_⟩
    rw [Finset.sum_filter]
    simp only [Word.cum, hl]
    try exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  set V' := V.filter (fun v => -2 < v) with hV'
  by_cases hne : V'.Nonempty
  · obtain ⟨v0, hv0, hmin⟩ := V'.exists_min_image id hne
    have hv0' : -2 < v0 := (Finset.mem_filter.1 hv0).2
    refine ⟨v0 + 2, by linarith, fun r hr hrx => ?_⟩
    have hc : w.cum s r ∈ V' := Finset.mem_filter.2 ⟨hmem r, h r hr hrx⟩
    have := hmin _ hc
    simp only [id] at this
    linarith
  · refine ⟨1, one_pos, fun r hr hrx => ?_⟩
    exact absurd ⟨_, Finset.mem_filter.2 ⟨hmem r, h r hr hrx⟩⟩ hne

/-- `c = s + 2 - q/2 ≥ 0` is `s ≥ avoid q`. -/
theorem avoid_le_iff (q s : ℝ) : avoid q ≤ s ↔ 0 ≤ s + 2 - q / 2 := by
  unfold avoid
  constructor <;> intro h <;> linarith

/-! ## Brownian recurrence through Bessel paths -/

section Recurrence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {c : ℝ}

/-- The increments of `B` after time `s₀`. -/
def shiftAt (s₀ : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := fun u ω => B (s₀ + u) ω - B s₀ ω

/-- For `0 < c < 1/2` the Bessel process of drift `c` from `0` vanishes after any fixed time,
almost surely. -/
theorem ae_exists_zero_after (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (hc : 0 < c) (hc2 : c < 1 / 2) (s₀ : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ t : ℝ≥0, s₀ < t ∧ besselProc c 0 B t ω = 0 := by
  have hB' : IsPreBrownianReal (shiftAt s₀ B) P := hB.shift s₀
  have hBc' : ∀ ω, Continuous (shiftAt s₀ B · ω) := fun ω =>
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hBm' : ∀ r, Measurable (shiftAt s₀ B r) := fun r => (hBm _).sub (hBm _)
  have hB0' : ∀ ω, shiftAt s₀ B 0 ω = 0 := fun ω => by simp [shiftAt]
  have hm : ∀ᵐ ω ∂P, ∀ m : ℕ,
      IsBesselPath c ((m : ℝ) + 1) (fun t => shiftAt s₀ B t ω)
        (fun t => besselProc c ((m : ℝ) + 1) (shiftAt s₀ B) t ω) ∧
      ∃ t : ℝ≥0, 0 < t ∧ besselProc c ((m : ℝ) + 1) (shiftAt s₀ B) t ω = 0 := by
    refine ae_all_iff.2 fun m => ?_
    filter_upwards [ae_isBesselPath hB' hBc' hBm' hc (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
      BesselRec.ae_exists_zero_of_pos hB' hBc' hBm' hB0' hc hc2
        (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      with ω h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hm, ae_isBesselPath hB hBc hBm hc le_rfl] with ω hmω hX
  obtain ⟨m, hmx⟩ := exists_nat_ge (besselProc c 0 B s₀ ω)
  obtain ⟨hY', u, hu, hzu⟩ := hmω m
  have hY := IGBlueprint.Lib.BesselRec.IsBesselPath.shift hX s₀
  have hle := hY.le hc le_rfl (by linarith) hY' u
  refine ⟨s₀ + u, lt_add_of_pos_right _ hu, le_antisymm ?_ (hX.2.1 _)⟩
  have : besselProc c 0 B (s₀ + u) ω ≤ besselProc c ((m : ℝ) + 1) (shiftAt s₀ B) u ω := hle
  rw [hzu] at this
  exact this

/-- **Brownian recurrence**: almost surely `B ≤ 0` at arbitrarily late times. -/
theorem ae_frequently_nonpos (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ t : ℝ≥0, T < t ∧ B t ω ≤ 0 := by
  have hc : (0 : ℝ) < 1 / 4 := by norm_num
  have hc2 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ≥0) < t ∧ besselProc (1 / 4) 0 B t ω = 0 :=
    ae_all_iff.2 fun n => ae_exists_zero_after hB hBc hBm hc hc2 n
  filter_upwards [hall, ae_isBesselPath hB hBc hBm hc le_rfl] with ω hω hX T
  obtain ⟨n, hn⟩ := exists_nat_ge T
  obtain ⟨t, ht, hz⟩ := hω n
  refine ⟨t, lt_of_le_of_lt hn ht, ?_⟩
  have heq := hX.2.2.2.2 t
  have hI : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), (1 / 4 : ℝ) / besselProc (1 / 4) 0 B s.toNNReal ω :=
    intervalIntegral.integral_nonneg t.coe_nonneg fun s _ => div_nonneg hc.le (hX.2.1 _)
  have h0 : besselProc (1 / 4) 0 B t ω = 0 + B t ω +
      ∫ s in (0 : ℝ)..(t : ℝ), (1 / 4 : ℝ) / besselProc (1 / 4) 0 B s.toNNReal ω := heq
  rw [hz] at h0
  linarith

end Recurrence

/-! ## Oscillation (step 6) -/

/-- If `log Y = -a β + c τ + R` with `a, c ≥ 0`, `R ≥ -C`, and `β ≤ 0` at arbitrarily late
times, then `Y` does not tend to `0` (IG.tex 989-990, contrapositive form: `Y → 0` forces
`c < 0`). -/
theorem not_tendsto_zero_of_osc {Y β R : ℝ≥0 → ℝ} {a c C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hR : ∀ τ, -C ≤ R τ) (hY : ∀ τ, 0 < Y τ)
    (hrep : ∀ τ, Real.log (Y τ) = -a * β τ + c * τ + R τ)
    (hβ : ∀ T : ℝ≥0, ∃ τ : ℝ≥0, T < τ ∧ β τ ≤ 0) :
    ¬ Tendsto Y atTop (𝓝 0) := by
  intro h
  have hev : ∀ᶠ τ in atTop, Y τ < Real.exp (-C) := h.eventually (Iio_mem_nhds (Real.exp_pos _))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  obtain ⟨τ, hτ, hβτ⟩ := hβ T
  have hlt := hT τ hτ.le
  have hlog : -C ≤ Real.log (Y τ) := by
    rw [hrep τ]
    have h1 : 0 ≤ -a * β τ := by nlinarith
    have h2 : 0 ≤ c * (τ : ℝ) := mul_nonneg hc τ.coe_nonneg
    linarith [hR τ]
  have : Real.exp (-C) ≤ Y τ := by
    rw [← Real.exp_log (hY τ)]
    exact Real.exp_le_exp.2 hlog
  linarith

/-- **Step 6 almost surely**: for a Brownian motion `B`, almost surely no positive path with
`log Y = -a B + c τ + R`, `a, c ≥ 0`, `R` bounded below, tends to `0`. -/
theorem ae_not_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) :
    ∀ᵐ ω ∂P, ∀ (Y R : ℝ≥0 → ℝ) (a c C : ℝ), 0 ≤ a → 0 ≤ c → (∀ τ, -C ≤ R τ) →
      (∀ τ, 0 < Y τ) → (∀ τ, Real.log (Y τ) = -a * B τ ω + c * τ + R τ) →
      ¬ Tendsto Y atTop (𝓝 0) := by
  filter_upwards [ae_frequently_nonpos hB hBc hBm] with ω hω Y R a c C ha hc hR hY hrep
  exact not_tendsto_zero_of_osc ha hc hR hY hrep hω

end IGBlueprint.Lib.N2_7Calc
