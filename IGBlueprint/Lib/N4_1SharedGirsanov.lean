import IGBlueprint.Lib.N4_1ChartDrift
import IGBlueprint.Lib.ChartGirs

/-! The drift on a compact family of reflected charts is admissible
for a change of Brownian motion. The integral in the conclusion uses
the original force fractions, since the collision times are null. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ≥0 → Ω → ℝ}
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : ℝ≥0 → Ω → X}

theorem compact_change (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω))
    (hYm : ∀ t, Measurable[𝓗 t] (Y t)) (hYc : ∀ ω, Continuous (Y · ω))
    {u : X → ℝ} (hu : Continuous u) (cap : ℝ≥0) :
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧ ∃ W : ℝ≥0 → Ω → ℝ,
      IsFilteredBrownianReal 𝓗 W Q ∧ (∀ ω, Continuous (W · ω)) ∧
      ∀ ω (t : ℝ≥0), t ≤ cap →
        W t ω = β t ω + ∫ s in (0 : ℝ)..(t : ℝ), u (Y s.toNNReal ω) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  let c := |M|
  have hc : -c ≤ c := neg_le_self (abs_nonneg _)
  let F := fun r : ℝ => (projIcc (-c) c hc r : ℝ)
  have hb (r) : |F r| ≤ c := abs_le.2 (projIcc (-c) c hc r).property
  have he (x) : F (u x) = u x := by
    have h : u x ∈ Icc (-c) c :=
      abs_le.1 ((show |u x| ≤ M by simpa using hM x (mem_univ _)).trans (le_abs_self M))
    exact congrArg Subtype.val (projIcc_of_mem hc h)
  obtain ⟨Q,hQ,W,hW,hWc,hWβ⟩ := ChartGirs.exists_girsanov hβ hβc
    (Y := fun t ω => u (Y t ω)) (fun t => hu.measurable.comp (hYm t))
    (fun ω => hu.comp (hYc ω)) (F := F) (by unfold F; fun_prop) hb cap
  exact ⟨Q,hQ,W,hW,hWc,fun ω t ht => by simpa only [he] using hWβ ω t ht⟩

variable {ι : Type} [Fintype ι]

theorem shared_change (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω))
    (hYm : ∀ t, Measurable[𝓗 t] (Y t)) (hYc : ∀ ω, Continuous (Y · ω))
    (cap : ℝ≥0) {q : ℝ} (hq : 0 < q) (b : ι → ℝ)
    (f : X → ℂ → ℂ) (w : X → ℂ) (v : X → ι → ℂ) (R a : X → ℝ)
    (ha : ∀ x, deriv (f x) (w x) = a x) (hap : ∀ x, 0 < a x)
    (hinj : ∀ x i, w x ≠ v x i → f x (w x) ≠ f x (v x i))
    (hc : Continuous fun x => chartDrift q b (f x) (w x) (v x) (R x))
    (hcol : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ, s ∈ Ioc 0 (cap : ℝ) →
      ∀ i, w (Y s.toNNReal ω) ≠ v (Y s.toNNReal ω) i) :
    let D := fun x => (((q / 2 - 3 : ℝ) : ℂ) * deriv (deriv (f x)) (w x) +
      ∑ i, (b i : ℂ) * (deriv (f x) (w x) / (w x - v x i) -
        deriv (f x) (w x) ^ 2 / (f x (w x) - f x (v x i))) +
        deriv (f x) (w x) * R x).re / (a x * Real.sqrt q)
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧ ∃ W : ℝ≥0 → Ω → ℝ,
      IsFilteredBrownianReal 𝓗 W Q ∧ (∀ ω, Continuous (W · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ cap →
        W t ω = β t ω + ∫ s in (0 : ℝ)..(t : ℝ), D (Y s.toNNReal ω) := by
  intro D
  obtain ⟨Q,hQ,W,hW,hWc,he⟩ := compact_change hβ hβc hYm hYc hc cap
  refine ⟨Q,hQ,W,hW,hWc,?_⟩
  filter_upwards [hcol] with ω hω t ht
  rw [he ω t ht]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hω] with s hs hst
  rw [uIoc_of_le t.coe_nonneg] at hst
  let x := Y s.toNNReal ω
  have hn : ∀ i, w x ≠ v x i := hs ⟨hst.1,hst.2.trans (by exact_mod_cast ht)⟩
  apply (eq_div_iff (mul_pos (hap x) (Real.sqrt_pos_of_pos hq)).ne').2
  rw [mul_comm]
  exact chartDrift_identity hq b (f x) (w x) (v x) (R x) (a x) (ha x) (hap x).ne'
    hn (fun i => hinj x i (hn i))

end IGBlueprint.Lib.N4_1
