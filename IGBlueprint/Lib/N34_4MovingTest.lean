import IGBlueprint.Lib.N34_2_RandomTest

/-!
# An identity of set integrals at a moving test, node 34.4

`setIntegral_moving`: if `∫ f p = ∫ g p` over every event of `F`, for every fixed test
`p`, and `f`, `g` are bounded and continuous in `p`, then the same holds with the test
replaced by a measurable function of `F`. The test is approximated by simple functions
of `F`, and dominated convergence is used.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology TopologicalSpace Set
open scoped Distributions Classical

namespace IGBlueprint.Lib.N34_4

/-- `setIntegral_moving` for a measurable reading and any second countable metrizable
space of parameters. -/
theorem setIntegral_moving_measurable {Ω W P : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [TopologicalSpace P] [MetrizableSpace P] [SecondCountableTopology P] [MeasurableSpace P]
    [BorelSpace P] (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → W) (hF : Measurable F)
    (τ : W → P) (hτ : Measurable τ) (f g : P → Ω → ℂ)
    (hfm : ∀ p, AEStronglyMeasurable (f p) μ) (hgm : ∀ p, AEStronglyMeasurable (g p) μ)
    (C : ℝ) (hfb : ∀ᵐ x ∂μ, ∀ p, ‖f p x‖ ≤ C) (hgb : ∀ᵐ x ∂μ, ∀ p, ‖g p x‖ ≤ C)
    (hfc : ∀ᵐ x ∂μ, Continuous fun p => f p x) (hgc : ∀ᵐ x ∂μ, Continuous fun p => g p x)
    (h : ∀ p, ∀ A : Set W, MeasurableSet A →
      ∫ x in F ⁻¹' A, f p x ∂μ = ∫ x in F ⁻¹' A, g p x ∂μ)
    (A : Set W) (hA : MeasurableSet A) :
    ∫ x in F ⁻¹' A, f (τ (F x)) x ∂μ = ∫ x in F ⁻¹' A, g (τ (F x)) x ∂μ := by
  rcases isEmpty_or_nonempty W with hW | ⟨⟨w0⟩⟩
  · have : IsEmpty Ω := Function.isEmpty F
    rw [integral_of_isEmpty, integral_of_isEmpty]
  obtain ⟨τN, -, hτl⟩ := N34_2.exists_simple_approx τ hτ univ (mem_univ w0)
  have key : ∀ f : P → Ω → ℂ, (∀ p, AEStronglyMeasurable (f p) μ) →
      (∀ᵐ x ∂μ, ∀ p, ‖f p x‖ ≤ C) → (∀ᵐ x ∂μ, Continuous fun p => f p x) →
      (∀ N, ∫ x in F ⁻¹' A, f (τN N (F x)) x ∂μ
          = ∑ v ∈ (τN N).range, ∫ x in F ⁻¹' (A ∩ τN N ⁻¹' {v}), f v x ∂μ) ∧
        Tendsto (fun N => ∫ x in F ⁻¹' A, f (τN N (F x)) x ∂μ) atTop
          (𝓝 (∫ x in F ⁻¹' A, f (τ (F x)) x ∂μ)) := by
    intro f hfm hfb hfc
    have e : ∀ N, (fun x => f (τN N (F x)) x)
        = fun x => ∑ v ∈ (τN N).range, (F ⁻¹' (τN N ⁻¹' {v})).indicator (f v) x := by
      intro N
      funext x
      rw [Finset.sum_eq_single (τN N (F x))]
      · rw [indicator_of_mem]
        exact rfl
      · intro b _ hb
        exact indicator_of_notMem (show x ∉ F ⁻¹' (τN N ⁻¹' {b}) from fun hx => hb (Eq.symm hx)) _
      · intro hn
        exact (hn ((τN N).mem_range_self _)).elim
    have hs : ∀ N v, MeasurableSet (F ⁻¹' (τN N ⁻¹' {v})) :=
      fun N v => hF ((τN N).measurableSet_fiber v)
    have hi : ∀ N v, Integrable ((F ⁻¹' (τN N ⁻¹' {v})).indicator (f v))
        (μ.restrict (F ⁻¹' A)) := fun N v =>
      (Integrable.of_bound (hfm v).restrict C
        (ae_restrict_of_ae (hfb.mono fun x hx => hx v))).indicator (hs N v)
    refine ⟨fun N => ?_, ?_⟩
    · rw [e N, integral_finsetSum _ fun v _ => hi N v]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [integral_indicator (hs N v), Measure.restrict_restrict (hs N v), inter_comm,
        ← preimage_inter]
    · refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun N => ?_)
        (integrable_const C) (fun N => ?_) ?_
      · rw [e N]
        exact (integrable_finsetSum _ fun v _ => hi N v).aestronglyMeasurable
      · exact ae_restrict_of_ae (hfb.mono fun x hx => hx _)
      · filter_upwards [ae_restrict_of_ae hfc] with x hx
        exact (hx.tendsto _).comp (hτl (F x) (mem_univ _))
  obtain ⟨hf1, hf2⟩ := key f hfm hfb hfc
  obtain ⟨hg1, hg2⟩ := key g hgm hgb hgc
  refine tendsto_nhds_unique hf2 (hg2.congr fun N => ?_)
  rw [hf1 N, hg1 N]
  refine Finset.sum_congr rfl fun v _ => (h v _ ?_).symm
  exact hA.inter ((τN N).measurableSet_fiber v)

/-- The identity at a test which depends measurably on the reading `F`. -/
theorem setIntegral_moving {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → W) (hF : AEMeasurable F μ)
    (K : TopologicalSpace.Compacts ℂ)
    [MeasurableSpace (𝓓^{⊤}_{K}(ℂ, ℝ))] [BorelSpace (𝓓^{⊤}_{K}(ℂ, ℝ))]
    (τ : W → 𝓓^{⊤}_{K}(ℂ, ℝ)) (hτ : Measurable τ)
    (f g : 𝓓^{⊤}_{K}(ℂ, ℝ) → Ω → ℂ)
    (hfm : ∀ p, AEStronglyMeasurable (f p) μ) (hgm : ∀ p, AEStronglyMeasurable (g p) μ)
    (C : ℝ) (hfb : ∀ᵐ x ∂μ, ∀ p, ‖f p x‖ ≤ C) (hgb : ∀ᵐ x ∂μ, ∀ p, ‖g p x‖ ≤ C)
    (hfc : ∀ᵐ x ∂μ, Continuous fun p => f p x) (hgc : ∀ᵐ x ∂μ, Continuous fun p => g p x)
    (h : ∀ p, ∀ A : Set W, MeasurableSet A →
      ∫ x in F ⁻¹' A, f p x ∂μ = ∫ x in F ⁻¹' A, g p x ∂μ)
    (A : Set W) (hA : MeasurableSet A) :
    ∫ x in F ⁻¹' A, f (τ (F x)) x ∂μ = ∫ x in F ⁻¹' A, g (τ (F x)) x ∂μ := by
  have e : F =ᵐ[μ] hF.mk F := hF.ae_eq_mk
  have hs : ∀ B : Set W, F ⁻¹' B =ᵐ[μ] (hF.mk F) ⁻¹' B := by
    intro B
    filter_upwards [e] with x hx
    show (F x ∈ B) = (hF.mk F x ∈ B)
    rw [hx]
  have h' : ∀ p, ∀ B : Set W, MeasurableSet B →
      ∫ x in (hF.mk F) ⁻¹' B, f p x ∂μ = ∫ x in (hF.mk F) ⁻¹' B, g p x ∂μ := by
    intro p B hB
    rw [← Measure.restrict_congr_set (hs B)]
    exact h p B hB
  have hm := setIntegral_moving_measurable μ (hF.mk F) hF.measurable_mk τ hτ f g hfm hgm C
    hfb hgb hfc hgc h' A hA
  rw [Measure.restrict_congr_set (hs A)]
  calc ∫ x in (hF.mk F) ⁻¹' A, f (τ (F x)) x ∂μ
      = ∫ x in (hF.mk F) ⁻¹' A, f (τ (hF.mk F x)) x ∂μ :=
        integral_congr_ae (ae_restrict_of_ae (e.mono fun x hx => by simp only [← hx]))
    _ = ∫ x in (hF.mk F) ⁻¹' A, g (τ (hF.mk F x)) x ∂μ := hm
    _ = ∫ x in (hF.mk F) ⁻¹' A, g (τ (F x)) x ∂μ :=
        integral_congr_ae (ae_restrict_of_ae (e.mono fun x hx => by simp only [← hx]))

end IGBlueprint.Lib.N34_4
