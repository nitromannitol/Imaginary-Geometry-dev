import IGBlueprint.Lib.N14_1Limit

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-- Domination on arbitrarily large truncations passes to the full left paths, with an additive
error given by the mass outside the longer labels. -/
theorem limitBound_of_truncations {μ ν : Measure Curve} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : ℕ → Curve → Curve} (hR : ∀ n, Measurable (R n))
    (hμ : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 x))
    (hν : ∀ᵐ x ∂ν, Tendsto (fun n => R n x) atTop (𝓝 x))
    {E : ℕ → Set Curve} (hE : ∀ n, MeasurableSet (E n))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) {K : ℝ≥0}
    (hcomp : ∃ᶠ n in atTop, μ.real (E n)ᶜ ≤ δ ∧ (μ.restrict (E n)).map (R n) ≤
      (K : ℝ≥0∞) • ν.map (R n)) : LimitBound μ ν := by
  refine ⟨δ, K, hδ0, hδ, ?_⟩
  rintro f ⟨L, hL⟩ hf
  have hfc := hL.continuous
  have hfnm (n : ℕ) : Measurable (fun x => f (R n x)) := hfc.measurable.comp (hR n)
  have hnorm (x : Curve) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
    exact (hf x).2
  have hconv (ρ : Measure Curve) [IsFiniteMeasure ρ]
      (hρ : ∀ᵐ x ∂ρ, Tendsto (fun n => R n x) atTop (𝓝 x)) :
      Tendsto (fun n => ∫ x, f (R n x) ∂ρ) atTop (𝓝 (∫ x, f x ∂ρ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hfnm n).aestronglyMeasurable) (integrable_const 1)
      (fun n => ae_of_all _ fun x => hnorm (R n x))
      (hρ.mono fun x hx => hfc.continuousAt.tendsto.comp hx)
  have hlim := (hconv μ hμ).sub ((hconv ν hν).const_mul (K : ℝ))
  have hb : (∫ x, f x ∂μ) - K * ∫ x, f x ∂ν ≤ δ := by
    apply le_of_tendsto_of_frequently hlim
    refine hcomp.mono ?_
    rintro n ⟨hn, hdom⟩
    let g := fun x => f (R n x)
    have hg : Integrable g μ := (integrable_const (1 : ℝ)).mono (hfnm n).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using hnorm (R n x))
    have hfn : Integrable f (ν.map (R n)) :=
      (integrable_const (1 : ℝ)).mono hfc.aestronglyMeasurable
        (ae_of_all _ fun x => by simpa using hnorm x)
    have hleft : ∫ x in E n, g x ∂μ ≤ (K : ℝ) * ∫ x, g x ∂ν := by
      have h := integral_mono_measure hdom (ae_of_all _ fun x => (hf x).1)
        hfn.smul_measure_nnreal
      rw [integral_smul_measure, integral_map (hR n).aemeasurable hfc.aestronglyMeasurable,
        integral_map (hR n).aemeasurable hfc.aestronglyMeasurable] at h
      simpa [g, smul_eq_mul] using h
    have hright : ∫ x in (E n)ᶜ, g x ∂μ ≤ δ := by
      calc
        ∫ x in (E n)ᶜ, g x ∂μ ≤ ∫ _ : Curve in (E n)ᶜ, (1 : ℝ) ∂μ :=
          integral_mono hg.integrableOn (integrable_const _) fun x => (hf (R n x)).2
        _ = μ.real (E n)ᶜ := by
          rw [integral_const]
          simp [measureReal_def, smul_eq_mul]
        _ ≤ δ := hn
    have hsum := integral_add_compl (hE n) hg
    change (∫ x, g x ∂μ) - K * ∫ x, g x ∂ν ≤ δ
    linarith
  linarith

/-- If the order can vary at each truncation scale, one order still holds arbitrarily far out. -/
theorem limitBound_or_of_truncations {μ ν : Measure Curve} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : ℕ → Curve → Curve} (hR : ∀ n, Measurable (R n))
    (hμ : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 x))
    (hν : ∀ᵐ x ∂ν, Tendsto (fun n => R n x) atTop (𝓝 x))
    {E F : ℕ → Set Curve} (hE : ∀ n, MeasurableSet (E n)) (hF : ∀ n, MeasurableSet (F n))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) {K : ℝ≥0}
    (hcomp : ∀ᶠ n in atTop,
      (μ.real (E n)ᶜ ≤ δ ∧ (μ.restrict (E n)).map (R n) ≤ (K : ℝ≥0∞) • ν.map (R n)) ∨
      (ν.real (F n)ᶜ ≤ δ ∧ (ν.restrict (F n)).map (R n) ≤ (K : ℝ≥0∞) • μ.map (R n))) :
    LimitBound μ ν ∨ LimitBound ν μ := by
  rcases frequently_or_distrib.1 hcomp.frequently with h | h
  · exact Or.inl (limitBound_of_truncations hR hμ hν hE hδ0 hδ h)
  · exact Or.inr (limitBound_of_truncations hR hν hμ hF hδ0 hδ h)

end IGBlueprint.Lib.N14_1
