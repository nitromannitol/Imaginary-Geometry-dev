import IGBlueprint.Lib.N25_3_SwapIntegral

/-! 25.3: the factorisation needed for locality of a record. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem SwapRecord {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {h : Ω → X} (hh : Measurable h) {L : X → Y} (hl : Measurable L) {K : Kernel Y X}
    [IsMarkovKernel K] (hk : Given P (L ∘ h) h K)
    {Z : Type} [MeasurableSpace Z] {D : Ω → Z} (hd : Measurable D)
    (hc : ∀ S : Set Z, MeasurableSet S →
      condExp (readSigma P h) P ((D ⁻¹' S).indicator (1 : Ω → ℝ)) =ᵐ[P]
      condExp (readSigma P (L ∘ h)) P ((D ⁻¹' S).indicator (1 : Ω → ℝ))) :
    ∀ (f : Z → ℝ≥0∞) (g : X → ℝ≥0∞), Measurable f → Measurable g →
    (∫⁻ x, f (D x) * g (h x) ∂P) = ∫⁻ x, f (D x) * (∫⁻ t, g t ∂K (L (h x))) ∂P := by
  intro f g hf hg
  have hG : Measurable fun x => ∫⁻ t, g t ∂K (L (h x)) := (hg.lintegral_kernel).comp (hl.comp hh)
  have hgh : Measurable fun x => g (h x) := hg.comp hh
  refine Measurable.ennreal_induction (motive := fun f => (∫⁻ x, f (D x) * g (h x) ∂P) =
    ∫⁻ x, f (D x) * (∫⁻ t, g t ∂K (L (h x))) ∂P) ?_ ?_ ?_ hf
  · intro c S hS
    have e : ∀ u : Ω → ℝ≥0∞, (fun x => S.indicator (fun _ => c) (D x) * u x) =
        (D ⁻¹' S).indicator fun x => c * u x := by
      intro u
      funext x
      by_cases hx : D x ∈ S <;> simp [hx]
    rw [e, e, lintegral_indicator (hd hS), lintegral_indicator (hd hS),
      lintegral_const_mul c hgh, lintegral_const_mul c hG,
      SwapIntegral hh hl hk (hd hS) (hc S hS) hg]
  · intro f₁ f₂ _ h1 _ e1 e2
    simp only [Pi.add_apply, add_mul]
    have m1 : Measurable fun x => f₁ (D x) * g (h x) := (h1.comp hd).mul hgh
    have m2 : Measurable fun x => f₁ (D x) * ∫⁻ t, g t ∂K (L (h x)) := (h1.comp hd).mul hG
    rw [lintegral_add_left m1, lintegral_add_left m2, e1, e2]
  · intro u hu hmono ih
    simp only [ENNReal.iSup_mul]
    rw [lintegral_iSup (f := fun n x => u n (D x) * g (h x)) (fun n => ((hu n).comp hd).mul hgh)
        (fun a b hab x => mul_le_mul_left (hmono hab (D x)) _),
      lintegral_iSup (f := fun n x => u n (D x) * ∫⁻ t, g t ∂K (L (h x)))
        (fun n => ((hu n).comp hd).mul hG) (fun a b hab x => mul_le_mul_left (hmono hab (D x)) _)]
    exact iSup_congr ih

end IGBlueprint.Lib.N25_3
