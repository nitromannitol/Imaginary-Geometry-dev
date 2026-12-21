import IGBlueprint.Lib.N4_1SlabForce

/-! A deterministic localization bound for the drift after the tilt.
It depends on the collar width, time and the two regular drifts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem variation_bound (q : ℝ) (b : ι → ℝ) {R : ℝ → ℝ} {F L : ℝ}
    (h : ∀ i, p.sided i) (hR : IntervalIntegrable R volume 0 T)
    (hf : ∀ u ∈ Icc 0 (T : ℝ), |R u| ≤ F)
    (he : ContinuousOn (p.correction q b R) (Icc 0 (T : ℝ)))
    (hl : ∀ u ∈ Icc 0 (T : ℝ), |p.correction q b R u| ≤ L) :
    (∫ u in (0 : ℝ)..T, 2 + |p.drift q b R u|) ≤
      (T : ℝ) * (2 + (F / Real.sqrt q + L)) +
      (∑ i, |-b i / 2| * (p.right - p.left)) / Real.sqrt q := by
  have hi := p.original_integrable b hR
  have hd : IntervalIntegrable (p.drift q b R) volume 0 T :=
    (hi.div_const _).sub (he.intervalIntegrable_of_Icc T.coe_nonneg)
  have hj : IntervalIntegrable (fun u => ∑ i, b i / (p.w u - p.v u i)) volume 0 T := by
    have ha : (fun u => (∑ i, b i / (p.w u - p.v u i)) + R u - R u) =
        fun u => ∑ i, b i / (p.w u - p.v u i) := by funext u; ring
    rw [← ha]
    exact hi.sub hR
  have hk : IntervalIntegrable (fun _ => 2 + (F / Real.sqrt q + L)) volume 0 T :=
    intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on T.coe_nonneg (intervalIntegrable_const.add hd.abs)
    (hk.add (hj.abs.div_const (Real.sqrt q))) ?_).trans ?_
  · intro u hu
    let x := ∑ i, b i / (p.w u - p.v u i)
    have h₁ := (abs_add_le x (R u)).trans (add_le_add le_rfl (hf u hu))
    have h₂ := div_le_div_of_nonneg_right h₁ (Real.sqrt_nonneg q)
    rw [add_div] at h₂
    unfold drift
    have h₃ := abs_sub ((x + R u) / Real.sqrt q) (p.correction q b R u)
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg q)] at h₃
    change 2 + |(x + R u) / Real.sqrt q - p.correction q b R u| ≤
      2 + (F / Real.sqrt q + L) + |x| / Real.sqrt q
    linarith [hl u hu]
  rw [intervalIntegral.integral_add hk (hj.abs.div_const _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,intervalIntegral.integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (p.weighted_size b h) (Real.sqrt_nonneg q))

end IGBlueprint.Lib.N4_1.SharedSlab
