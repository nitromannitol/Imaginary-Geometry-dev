import InteractingSLE.Spec.Sec4.Aux25Mart

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_4

open InteractingSLE InteractingSLE.Aux25

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {B : ℝ≥0 → Ω → ℝ} {Λ : ℝ≥0 → Ω → E} {Ψ : E × ℝ → E} {Φ : E × ℝ → ℝ}
  {U C K : Set (E × ℝ)} {N : ℝ≥0}

/-- The compact-exit bound for a drift-free observable with a deterministic initial value.
The lower bound is required only on the region visited up to the stopping time. -/
theorem mul_measure_ge_hitStop_le {L A V : ℝ}
    (hB : IsFilteredBrownianReal 𝓖 B Q) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (hΛm : ∀ t, Measurable[𝓖 t] (Λ t)) (hΛc : ∀ ω, Continuous (Λ · ω))
    (hΛeq : ∀ ω (t : ℝ≥0), Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, Ψ (statePath Λ B s.toNNReal ω))
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 3 Φ U) (hΨ : ContinuousOn Ψ K) (hK : IsCompact K)
    (hKU : K ⊆ U) (hC : IsClosed C) (hCK : closure Cᶜ ⊆ K)
    (h0 : ∀ ω, statePath Λ B 0 ω ∉ C) (hgen : ∀ p ∈ K, Ito.itoGen Φ p (Ψ p) = 0)
    (hlow : ∀ p ∈ K, L ≤ Φ p) (hstart : ∀ ω, Φ (Λ 0 ω, 0) = V) :
    (A - L) * Q.real {ω | A ≤ Φ (statePath Λ B (hitStop Λ B C N ω) ω)} ≤ V - L := by
  classical
  haveI := hB.isProbabilityMeasure'
  set σ := hitStop Λ B C N with hσdef
  set f : Ω → ℝ := fun ω => Φ (statePath Λ B (σ ω) ω) with hfdef
  have hmem (ω : Ω) : statePath Λ B (σ ω) ω ∈ K :=
    mem_K_of_le_hitStop hΛc hBc hCK (h0 ω) le_rfl
  have hσ := isStoppingTime_hitStop (N := N) hB hBc hΛm hΛc hC
  have hpm : Measurable fun ω => statePath Λ B (σ ω) ω := by
    have hΛ := Ito.measurable_stopped_of_agree (X := Λ) hσ hΛm (G := univ)
      (@MeasurableSet.univ _ (𝓖 0)) (0 : E) (fun _ _ _ _ => rfl)
      (fun ω _ => (hΛc ω).continuousOn) N
    have hBrownian := Ito.measurable_stopped_of_agree (X := B) hσ hB.2.1 (G := univ)
      (@MeasurableSet.univ _ (𝓖 0)) (0 : ℝ) (fun _ _ _ _ => rfl)
      (fun ω _ => (hBc ω).continuousOn) N
    have hmin (ω : Ω) : min N (σ ω) = σ ω := min_eq_right (hitStop_le ω)
    simp only [mem_univ, ↓reduceIte, ← hσdef, hmin] at hΛ hBrownian
    exact (hΛ.mono (𝓖.le N) le_rfl).prodMk (hBrownian.mono (𝓖.le N) le_rfl)
  have hΦc := hΦ.continuousOn.mono hKU
  have hfm : Measurable f := by
    have hpiece : f = K.piecewise Φ (fun _ => 0) ∘ fun ω => statePath Λ B (σ ω) ω := by
      funext ω
      simp [hfdef, hmem ω]
    rw [hpiece]
    exact (hΦc.measurable_piecewise continuousOn_const hK.isClosed.measurableSet).comp hpm
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hΦc
  have hfi : Integrable f Q :=
    Integrable.of_bound hfm.aestronglyMeasurable R (.of_forall fun ω => hR _ (hmem ω))
  have hmean :
      ∫ ω, f ω ∂Q = V := by
    have hopp := setIntegral_hitStop_eq (Q := Q) (N := N) hB hBc hB0 hΛm hΛc hΛeq
      hU hΦ hΨ hK hKU hC hCK h0 hgen (@MeasurableSet.univ _ (𝓖 0))
    simpa only [Measure.restrict_univ, ← hσdef, ← hfdef, hstart, integral_const, probReal_univ, one_smul]
      using hopp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := Q) (.of_forall fun ω => sub_nonneg.2 (hlow _ (hmem ω))) (hfi.sub (integrable_const L)) (A - L)
  rw [integral_sub hfi (integrable_const L), hmean, integral_const, probReal_univ, one_smul] at hmarkov
  have hset : {ω | A - L ≤ f ω - L} = {ω | A ≤ f ω} := Set.ext fun _ => sub_le_sub_iff_right L
  rw [hset] at hmarkov
  exact hmarkov

end IGBlueprint.Lib.N2_4
