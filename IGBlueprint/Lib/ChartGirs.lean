import IGBlueprint.Lib.ChartRad
import InteractingSLE.Spec.Sec5.ProbCutDrift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # A bounded continuous drift of a continuous adapted process, removed by Girsanov

For a Brownian motion `β` of `𝓗` under `P`, a continuous adapted process `Y` and a continuous
bounded `F`, there is an equivalent probability `Q` and a Brownian motion `β̃` of `𝓗` under `Q`
with `β̃_t = β_t + ∫₀ᵗ F(Y_s) ds` for every `ω` and every `t` up to a given cap.
Leo's `Sec5.girsanov_cutDriftT` with `τ` the cap and `ζ = ⊤`; the identity is pathwise by
`Sec5.drift_cutDriftT_eq`. -/

namespace IGBlueprint.Lib.ChartGirs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The Girsanov package.** -/
theorem exists_girsanov {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ≥0 → Ω → ℝ} (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω))
    {Y : ℝ≥0 → Ω → ℝ} (hYm : ∀ t, Measurable[𝓗 t] (Y t)) (hYc : ∀ ω, Continuous (Y · ω))
    {F : ℝ → ℝ} (hF : Continuous F) {M : ℝ} (hFb : ∀ y, |F y| ≤ M) (cap : ℝ≥0) :
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧ ∃ βt : ℝ≥0 → Ω → ℝ,
      IsFilteredBrownianReal 𝓗 βt Q ∧ (∀ ω, Continuous (βt · ω)) ∧
      ∀ ω (t : ℝ≥0), t ≤ cap →
        βt t ω = β t ω + ∫ s in (0 : ℝ)..(t : ℝ), F (Y s.toNNReal ω) := by
  set Fu : ℝ≥0 → ℝ → (Fin 0 → ℝ) → ℝ := fun _ y _ => F y with hFu
  set τ : Ω → ℝ≥0∞ := fun _ => (cap : ℝ≥0∞) with hτ
  set ζ : Ω → ℝ≥0∞ := fun _ => ⊤ with hζ
  set U : Fin 0 → ℝ≥0 → Ω → ℝ := fun j => j.elim0 with hU
  have hFm : Measurable (Sec5.uncurry3 Fu) :=
    hF.measurable.comp (measurable_fst.comp measurable_snd)
  have hFb' : ∀ t w u, |Fu t w u| ≤ M := fun _ w _ => hFb w
  have hW : AdaptedBefore 𝓗 ζ Y := fun t A hA => by
    have : {ω | (t : ℝ≥0∞) < ζ ω ∧ Y t ω ∈ A} = Y t ⁻¹' A := by
      ext ω; simp [hζ]
    rw [this]; exact hYm t hA
  have hUa : ∀ j, AdaptedBefore 𝓗 ζ (U j) := fun j => j.elim0
  have hτm : ∀ s : ℝ≥0, MeasurableSet[𝓗 s] {ω | τ ω ≤ s} := fun s => by
    by_cases h : (cap : ℝ≥0∞) ≤ s
    · have : {ω | τ ω ≤ s} = univ := by ext ω; simp [hτ, h]
      rw [this]; exact @MeasurableSet.univ Ω (𝓗 s)
    · have : {ω | τ ω ≤ s} = ∅ := by ext ω; simp [hτ, h]
      rw [this]; exact @MeasurableSet.empty Ω (𝓗 s)
  have hτζ : ∀ ω, τ ω ≤ ζ ω := fun ω => le_top
  have hτT : ∀ ω, τ ω ≤ cap := fun ω => le_rfl
  have hcontω : ∀ ω, ContinuousOn (fun s => Y s ω) {s | (s : ℝ≥0∞) < ζ ω} ∧
      ∀ j, ContinuousOn (fun s => U j s ω) {s | (s : ℝ≥0∞) < ζ ω} :=
    fun ω => ⟨(hYc ω).continuousOn, fun j => j.elim0⟩
  have hFcω : ∀ ω, ∀ᵐ u ∂(volume : Measure ℝ), 0 < u → (u.toNNReal : ℝ≥0∞) < τ ω →
      ContinuousAt (Sec5.uncurry3 Fu) (u.toNNReal, Y u.toNNReal ω, fun j => U j u.toNNReal ω) :=
    fun ω => Eventually.of_forall fun u _ _ =>
      (hF.comp (continuous_fst.comp continuous_snd)).continuousAt
  obtain ⟨hEq, hBQ, -⟩ := Sec5.girsanov_cutDriftT (P := P) (𝓕 := 𝓗) (F := Fu) (W := Y) (U := U)
    (τ := τ) (ζ := ζ) hβ hFm hFb' hW hUa hτm hτζ hτT (Eventually.of_forall hcontω)
    (Eventually.of_forall hFcω)
  refine ⟨_, hEq, _, hBQ, fun ω => ?_, fun ω t ht => ?_⟩
  · have hθ := Sec5.isStronglyProgressive_cutDriftT hFm hW hUa hτm
    exact (hβc ω).add (Girsanov.continuous_drift hθ
      (Sec5.abs_cutDriftT_le (τ := τ) (ζ := ζ) (W := Y) (U := U) hFb') ω)
  · have hd := Sec5.drift_cutDriftT_eq (τ := τ) (ζ := ζ) (F := Fu) (W := Y) (U := U) (ω := ω)
      (hτζ ω) (hcontω ω).1 (hcontω ω).2 (hFcω ω) (t := t) (by simpa [hτ] using ht)
    simp only [Girsanov.girsanovProcess]
    rw [hd]

end IGBlueprint.Lib.ChartGirs
