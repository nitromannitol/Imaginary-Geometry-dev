import IGBlueprint.Lib.N25_3_SwapEvent

/-! 25.3: the event exchange for nonnegative functions of the field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem SwapIntegral {h : Ω → X} (hh : Measurable h) {L : X → Y} (hl : Measurable L)
    {K : Kernel Y X} [IsMarkovKernel K] (hk : Given P (L ∘ h) h K)
    {E : Set Ω} (he : MeasurableSet E)
    (hc : condExp (readSigma P h) P (E.indicator (1 : Ω → ℝ)) =ᵐ[P]
      condExp (readSigma P (L ∘ h)) P (E.indicator (1 : Ω → ℝ)))
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω in E, g (h ω) ∂P) = ∫⁻ ω in E, ∫⁻ t, g t ∂K (L (h ω)) ∂P := by
  have hm : ∀ f : X → ℝ≥0∞, Measurable f → Measurable fun ω => ∫⁻ t, f t ∂K (L (h ω)) :=
    fun f hf => (hf.lintegral_kernel).comp (hl.comp hh)
  refine Measurable.ennreal_induction (motive := fun g => (∫⁻ ω in E, g (h ω) ∂P) =
    ∫⁻ ω in E, ∫⁻ t, g t ∂K (L (h ω)) ∂P) ?_ ?_ ?_ hg
  · intro c T hT
    have e1 : (fun ω => T.indicator (fun _ => c) (h ω)) = (h ⁻¹' T).indicator fun _ => c := by
      funext ω
      by_cases hω : h ω ∈ T <;> simp [hω]
    rw [e1, lintegral_indicator_const (hh hT), Measure.restrict_apply (hh hT), Set.inter_comm,
      SwapEvent hh hl hk he hc hT]
    simp_rw [lintegral_indicator_const hT]
    rw [lintegral_const_mul]
    exact (K.measurable_coe hT).comp (hl.comp hh)
  · intro f₁ f₂ _ h1 h2 e1 e2
    simp only [Pi.add_apply]
    rw [lintegral_add_left (show Measurable fun ω => f₁ (h ω) from h1.comp hh), e1, e2, ← lintegral_add_left (hm f₁ h1)]
    exact lintegral_congr fun ω => (lintegral_add_left h1 _).symm
  · intro f hf hmono ih
    have hl1 : (∫⁻ ω in E, ⨆ n, f n (h ω) ∂P) = ⨆ n, ∫⁻ ω in E, f n (h ω) ∂P :=
      lintegral_iSup (fun n => (hf n).comp hh) fun a b hab ω => hmono hab (h ω)
    have hl2 : (∫⁻ ω in E, ∫⁻ t, ⨆ n, f n t ∂K (L (h ω)) ∂P) =
        ⨆ n, ∫⁻ ω in E, ∫⁻ t, f n t ∂K (L (h ω)) ∂P := by
      rw [← lintegral_iSup (fun n => hm (f n) (hf n))
        fun a b hab ω => lintegral_mono fun t => hmono hab t]
      exact lintegral_congr fun ω => lintegral_iSup hf hmono
    rw [hl1, hl2]
    exact iSup_congr ih

end IGBlueprint.Lib.N25_3
