import IGBlueprint.Lib.MathlibAll

/-!
# Node 1.1, the case `σ = 0`

"For `σ = 0`, `X² = x² + 2bt` by zero occupation" (IG.tex 349). If a nonnegative continuous `X`
satisfies `X_t = x + ∫₀ᵗ b / X` with `b > 0`, a locally integrable reciprocal and a null zero set,
then `X` is nondecreasing, positive after time zero, and `X_t² = x² + 2 b t` (`sq_of_gap`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

theorem sq_of_gap {X : ℝ≥0 → ℝ} {x b : ℝ} (hb : 0 < b) (hc : Continuous X)
    (hnn : ∀ t, 0 ≤ X t)
    (hint : ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => (X s.toNNReal)⁻¹) volume 0 t)
    (heq : ∀ t : ℝ≥0, X t = x + ∫ s in (0 : ℝ)..t, b / X s.toNNReal)
    (hnull : volume {s : ℝ | 0 ≤ s ∧ X s.toNNReal = 0} = 0) :
    ∀ t : ℝ≥0, X t ^ 2 = x ^ 2 + 2 * b * (t : ℝ) := by
  set f : ℝ → ℝ := fun s => X s.toNNReal with hf
  have fc : Continuous f := hc.comp continuous_real_toNNReal
  have fnn : ∀ s, 0 ≤ f s := fun s => hnn _
  have hint' : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s => b / f s) volume 0 t := by
    intro t ht
    have := (hint t.toNNReal).const_mul b
    rw [Real.coe_toNNReal t ht] at this
    simpa [div_eq_mul_inv] using this
  have feq : ∀ s : ℝ, 0 ≤ s → f s = x + ∫ u in (0 : ℝ)..s, b / f u := by
    intro s hs
    have := heq s.toNNReal
    rwa [Real.coe_toNNReal s hs] at this
  have f0 : f 0 = x := by
    rw [feq 0 le_rfl, intervalIntegral.integral_same, add_zero]
  -- `f` is nondecreasing on `[0, ∞)`
  have fmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → f s ≤ f t := by
    intro s t hs hst
    have h := intervalIntegral.integral_interval_sub_left (hint' t (hs.trans hst)) (hint' s hs)
    have hpos : 0 ≤ ∫ u in s..t, b / f u :=
      intervalIntegral.integral_nonneg hst fun u _ => div_nonneg hb.le (fnn u)
    rw [feq t (hs.trans hst), feq s hs]
    linarith
  -- `f` is positive after time zero
  have fpos : ∀ t : ℝ, 0 < t → 0 < f t := by
    intro t ht
    by_contra hcon
    have h0 : f t = 0 := le_antisymm (not_lt.1 hcon) (fnn t)
    have hsub : Icc 0 t ⊆ {s : ℝ | 0 ≤ s ∧ X s.toNNReal = 0} := by
      intro u hu
      exact ⟨hu.1, le_antisymm (h0 ▸ fmono u t hu.1 hu.2) (fnn u)⟩
    have := measure_mono (μ := volume) hsub
    rw [hnull, Real.volume_Icc, sub_zero] at this
    exact absurd (ENNReal.ofReal_pos.2 ht) (not_lt.2 this)
  -- the derivative on `(0, ∞)`
  have hU : IsOpen {u : ℝ | 0 < u ∧ 0 < f u} :=
    isOpen_Ioi.inter (isOpen_lt continuous_const fc)
  have hcont : ContinuousOn (fun u => b / f u) {u : ℝ | 0 < u ∧ 0 < f u} :=
    continuousOn_const.div fc.continuousOn fun u hu => hu.2.ne'
  have fderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (b / f t) t := by
    intro t ht
    have hmem : t ∈ {u : ℝ | 0 < u ∧ 0 < f u} := ⟨ht, fpos t ht⟩
    have hG : HasDerivAt (fun u => x + ∫ s in (0 : ℝ)..u, b / f s) (b / f t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hint' t ht.le)
        (hcont.stronglyMeasurableAtFilter hU t hmem)
        (hcont.continuousAt (hU.mem_nhds hmem))).const_add x
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    exact feq u hu.le
  intro t
  have ht : (0 : ℝ) ≤ t := t.2
  have hsq : ∀ u ∈ Ioo (0 : ℝ) t, HasDerivAt (fun s => f s * f s) (2 * b) u := by
    intro u hu
    have h := (fderiv u hu.1).mul (fderiv u hu.1)
    have hne : f u ≠ 0 := (fpos u hu.1).ne'
    rw [div_mul_cancel₀ b hne, mul_div_assoc', mul_div_cancel_left₀ b hne] at h
    rw [show b + b = 2 * b by ring] at h
    exact h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => f s * f s) ht
    (fc.mul fc).continuousOn hsq intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hftc
  beta_reduce at hftc
  rw [f0] at hftc
  have e : f t = X t := by
    show X (t : ℝ).toNNReal = X t
    rw [Real.toNNReal_coe]
  rw [← e, sq, sq]
  linarith

end IGBlueprint.Lib.N1_1
