import IGBlueprint.Lib.N1_1Cutoff

/-! Passing stopped gap and square martingales to the limit at zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ}

theorem martingale_of_bounded_limit {M : ℕ → ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hM : ∀ n, Martingale (M n) 𝓕 P)
    (hA : StronglyAdapted 𝓕 Y)
    (hb : ∀ t, ∃ C : ℝ, ∀ n, ∀ᵐ ω ∂P, ‖M n t ω‖ ≤ C)
    (hl : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => M n t ω) atTop (𝓝 (Y t ω))) :
    Martingale Y 𝓕 P := by
  have hi (t) : Integrable (Y t) P := by
    obtain ⟨C,hC⟩ := hb t
    refine Integrable.of_bound ((hA t).mono (𝓕.le t)).aestronglyMeasurable C ?_
    filter_upwards [hl t,ae_all_iff.mpr hC] with ω h he
    exact le_of_tendsto h.norm (Eventually.of_forall he)
  have hlim (t) (A : Set Ω) : Tendsto (fun n => ∫ ω in A, M n t ω ∂P)
      atTop (𝓝 (∫ ω in A, Y t ω ∂P)) := by
    obtain ⟨C,hC⟩ := hb t
    exact tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => ((hM n).integrable t).aestronglyMeasurable.restrict)
      (integrable_const _) (fun n => ae_restrict_of_ae (hC n)) (ae_restrict_of_ae (hl t))
  refine ⟨hA,fun s t hst => EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq
    (𝓕.le s) (hi t) (fun _ _ _ => (hi s).integrableOn) (fun A hA' _ => ?_)
      (hA s).aestronglyMeasurable)⟩
  exact tendsto_nhds_unique ((hlim s A).congr' (Eventually.of_forall fun n =>
    (hM n).setIntegral_eq hst hA')) (hlim t A)

end IGBlueprint.Lib.N1_1.GapCutoff
