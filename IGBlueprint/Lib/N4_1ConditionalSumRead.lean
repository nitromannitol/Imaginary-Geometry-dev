import IGBlueprint.Lib.N4_1ConditionalMeanRead

/-! The exact block-average predictable sums are read from stopped paths.
Only tested coefficients before the stop are needed: every later increment
of the stopped innovation is zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : Nest}

/-- Read one predictable sum from measurable capacity-path coefficients and
stopped innovation values, even if its last grid cell crosses the stop. -/
theorem exists_predictable_sum_reader {B : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}
    {p : Ω → ℝ≥0 → ℂ → ℝ} (φ : HTest) {Z : Ω → Curve}
    {a : Curve → ℝ → ℝ} (ha : Measurable (fun p : Curve × ℝ => a p.1 p.2))
    (haread : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (Ioc 0 (τ ω).toReal)),
      a (Z ω) u = against (p ω u.toNNReal) φ)
    (hτ : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {b : Curve → ℝ≥0 → ℝ} (hb : ∀ t, Measurable (fun c => b c t))
    (hbread : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, b (Z ω) t = B (min (τ ω) (t : ℝ≥0∞)).toNNReal ω)
    (n : ℕ) : ∃ f : Curve → ℝ, Measurable f ∧
      predictableSum (fun ω t => against (p ω t) φ) B τ n =ᵐ[P] f ∘ Z := by
  let δ := ((n:ℝ)+1)⁻¹
  let Δ (i : ℕ) := (i : ℝ)*δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hΔ : Monotone Δ := fun i j hij => mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hδ.le
  have hΔ0 (i : ℕ) : 0 ≤ Δ i := by dsimp [Δ]; positivity
  let f (c : Curve) := ∑ i ∈ Finset.range ((n+1)^2),
    ((∫ u in (Δ (i-1))..(Δ i), a c u) / δ) * (b c (Δ (i+1)).toNNReal-b c (Δ i).toNNReal)
  have hI (i : ℕ) : Measurable fun c => ∫ u in (Δ (i-1))..(Δ i), a c u := by
    simp only [intervalIntegral.integral_of_le (hΔ (Nat.sub_le i 1))]
    exact ha.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (Δ (i-1)) (Δ i))) |>.measurable
  have hf : Measurable f := Finset.measurable_sum _ fun i _ =>
    ((hI i).div_const δ).mul ((hb _).sub (hb _))
  refine ⟨f,hf,?_⟩
  filter_upwards [haread,hτ,ae_all_iff.2 fun i : ℕ => hbread (Δ i).toNNReal] with ω hp hτω hB
  unfold predictableSum
  change ∑ i ∈ Finset.range ((n+1)^2),
    ((∫ t in (Δ (i-1))..(Δ i), against (p ω t.toNNReal) φ) / δ) *
      (B (min (τ ω) (↑(Δ (i+1)).toNNReal : ℝ≥0∞)).toNNReal ω -
       B (min (τ ω) (↑(Δ i).toNNReal : ℝ≥0∞)).toNNReal ω) = f (Z ω)
  unfold f
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB (i+1),hB i]
  by_cases hlate : τ ω ≤ (↑(Δ i).toNNReal : ℝ≥0∞)
  · have hlate' : τ ω ≤ (↑(Δ (i+1)).toNNReal : ℝ≥0∞) :=
      hlate.trans (ENNReal.coe_le_coe.2 (Real.toNNReal_mono (hΔ (Nat.le_succ _))))
    rw [min_eq_left hlate,min_eq_left hlate',sub_self,mul_zero,mul_zero]
  · have hlt : (↑(Δ i).toNNReal : ℝ≥0∞) < τ ω := lt_of_not_ge hlate
    have hupper : Δ i ≤ (τ ω).toReal := by
      have h := ENNReal.toReal_mono hτω hlt.le
      simpa only [ENNReal.coe_toReal,Real.coe_toNNReal _ (hΔ0 i)] using h
    have he : (∫ t in (Δ (i-1))..(Δ i), against (p ω t.toNNReal) φ) =
        ∫ t in (Δ (i-1))..(Δ i), a (Z ω) t := by
      rw [intervalIntegral.integral_of_le (hΔ (Nat.sub_le i 1)),intervalIntegral.integral_of_le (hΔ (Nat.sub_le i 1))]
      apply integral_congr_ae
      exact (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (hΔ0 (i-1)) hupper) hp).mono fun _ h => h.symm
    rw [he]

end IGBlueprint.Lib.N4_1
