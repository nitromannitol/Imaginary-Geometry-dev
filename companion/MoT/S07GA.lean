import MoT.S07FG

/-! # S07G, file A: the integral of the cotangent and the noise as measurable functionals of the gap path

For a path `x : ℝ≥0 → ℝ` (the gap after a cut, with its own clock) `cotI x s = ∫₀ˢ cot (x/2)` and
`noise k w x s = (x_s - x_0 - (w/2) ∫₀ˢ cot (x/2)) / √k`. In the integral `x` is replaced by a limit of step paths, which is
the same for continuous paths; so both are measurable, and at time `s` they read only the path up to `s`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace MoT.S07G

open S07F (startAt stopAt)

/-- The step time below `r`. -/
def stepT (n : ℕ) (r : ℝ≥0) : ℝ≥0 := (⌊r * (n + 1)⌋₊ : ℝ≥0) / (n + 1)

theorem stepT_le (n : ℕ) (r : ℝ≥0) : stepT n r ≤ r := by
  unfold stepT
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

theorem tendsto_stepT (r : ℝ≥0) : Tendsto (fun n => stepT n r) atTop (𝓝 r) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => (r : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := (r : ℝ))).sub h0
  refine NNReal.tendsto_coe.1 (tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
    fun n => NNReal.coe_le_coe.2 (stepT_le n r))
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h2 : ((r * (n + 1) : ℝ≥0) : ℝ) < ⌊r * (n + 1)⌋₊ + 1 := by
    have := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one (r * ((n : ℝ≥0) + 1)))
    simpa using this
  have h3 : ((stepT n r : ℝ≥0) : ℝ) = (⌊r * (n + 1)⌋₊ : ℝ) / (n + 1) := by simp [stepT]
  simp only [h3]
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
  push_cast at h2
  exact h2.le

/-- The limit of the step paths. -/
def reg (x : ℝ≥0 → ℝ) (r : ℝ≥0) : ℝ := limUnder atTop fun n => x (stepT n r)

theorem reg_eq {x : ℝ≥0 → ℝ} (h : Continuous x) (r : ℝ≥0) : reg x r = x r :=
  ((h.tendsto r).comp (tendsto_stepT r)).limUnder_eq

theorem measurable_reg : Measurable fun z : (ℝ≥0 → ℝ) × ℝ≥0 => reg z.1 z.2 := by
  refine (StronglyMeasurable.limUnder (l := atTop) fun n => Measurable.stronglyMeasurable ?_).measurable
  have h1 : Measurable fun q : (ℝ≥0 → ℝ) × ℕ => q.1 ((q.2 : ℝ≥0) / (n + 1)) :=
    measurable_from_prod_countable_left fun m =>
      (measurable_pi_apply ((m : ℝ≥0) / (n + 1)) : Measurable fun x : ℝ≥0 → ℝ => x ((m : ℝ≥0) / (n + 1)))
  have h2 : Measurable fun z : (ℝ≥0 → ℝ) × ℝ≥0 => (z.1, ⌊z.2 * (n + 1)⌋₊) :=
    measurable_fst.prodMk (Nat.measurable_floor.comp (measurable_snd.mul_const _))
  exact h1.comp h2

/-- `∫₀ˢ cot (x/2)`. -/
def cotI (x : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := ∫ u in (0 : ℝ)..s, Real.cot (reg x u.toNNReal / 2)

/-- The noise of the gap equation. -/
def noise (k w : ℝ) (x : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := (x s - x 0 - w / 2 * cotI x s) / √k

theorem measurable_cotI (s : ℝ≥0) : Measurable fun x => cotI x s := by
  have h : Measurable fun z : (ℝ≥0 → ℝ) × ℝ => Real.cot (reg z.1 z.2.toNNReal / 2) :=
    S07F.measurable_cot_half.comp (measurable_reg.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
  simp only [cotI, intervalIntegral.integral_of_le (NNReal.coe_nonneg s)]
  exact (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 (s : ℝ)))
    (f := fun (x : ℝ≥0 → ℝ) (u : ℝ) => Real.cot (reg x u.toNNReal / 2)) h.stronglyMeasurable).measurable

theorem measurable_noise (k w : ℝ) : Measurable (noise k w) := Measurable.of_eval fun s =>
  (((measurable_pi_apply s).sub (measurable_pi_apply 0)).sub ((measurable_cotI s).const_mul _)).div_const _

/-- The path stopped at `s`. -/
def cutAt (s : ℝ≥0) (x : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := fun u => x (min u s)

theorem cotI_cutAt (x : ℝ≥0 → ℝ) (s : ℝ≥0) : cotI (cutAt s x) s = cotI x s := by
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (NNReal.coe_nonneg s)] at hu
  have hu' : u.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hu.2
  have : reg (cutAt s x) u.toNNReal = reg x u.toNNReal := by
    simp only [reg, cutAt]
    congr 1
    funext n
    rw [min_eq_left ((stepT_le n _).trans hu')]
  simp only [this]

theorem noise_cutAt (k w : ℝ) (x : ℝ≥0 → ℝ) (s : ℝ≥0) : noise k w (cutAt s x) s = noise k w x s := by
  simp [noise, cotI_cutAt, cutAt]

theorem cotI_eq {x : ℝ≥0 → ℝ} (h : Continuous x) (s : ℝ≥0) : cotI x s = IGBlueprint.cotInt x s := by
  simp only [cotI, IGBlueprint.cotInt, reg_eq h]

@[simp] theorem noise_zero (k w : ℝ) (x : ℝ≥0 → ℝ) : noise k w x 0 = 0 := by simp [noise, cotI]

/-- Two-sided path read after `s`. -/
theorem cotI_startAt {x : ℝ → ℝ} (h : Continuous x) (s : ℝ) (u : ℝ≥0) :
    cotI (startAt s x) u = ∫ r in s..s + u, Real.cot (x r / 2) := by
  have hc : Continuous (startAt s x) := h.comp (continuous_const.add NNReal.continuous_coe)
  have h1 : cotI (startAt s x) u = ∫ r in (0 : ℝ)..u, Real.cot (x (s + r) / 2) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg u)] at hr
    simp only [reg_eq hc, startAt, Real.coe_toNNReal _ hr.1]
  rw [h1, intervalIntegral.integral_comp_add_left (fun r => Real.cot (x r / 2)), add_zero]

/-- The noise after `s + u` is the increment of the noise after `s`. -/
theorem noise_startAt_add {x : ℝ → ℝ} (h : Continuous x)
    (hi : ∀ s t : ℝ, IntervalIntegrable (fun u => Real.cot (x u / 2)) volume s t) (k w s : ℝ) (u v : ℝ≥0) :
    noise k w (startAt s x) (u + v) - noise k w (startAt s x) u = noise k w (startAt (s + u) x) v := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi s (s + u)) (hi (s + u) (s + u + v))
  simp only [noise, cotI_startAt h]
  rw [NNReal.coe_add, ← add_assoc, ← h1]
  simp only [startAt, NNReal.coe_add, NNReal.coe_zero, add_zero, ← add_assoc]
  ring

theorem continuous_noise_startAt {x : ℝ → ℝ} (h : Continuous x)
    (hi : ∀ s t : ℝ, IntervalIntegrable (fun u => Real.cot (x u / 2)) volume s t) (k w s : ℝ) :
    Continuous (noise k w (startAt s x)) := by
  have hc : Continuous (startAt s x) := h.comp (continuous_const.add NNReal.continuous_coe)
  have h1 : Continuous fun u : ℝ≥0 => cotI (startAt s x) u := by
    simp only [cotI_startAt h]
    exact (intervalIntegral.continuous_primitive hi s).comp (continuous_const.add NNReal.continuous_coe)
  exact ((hc.sub continuous_const).sub (h1.const_mul _)).div_const _

end MoT.S07G
