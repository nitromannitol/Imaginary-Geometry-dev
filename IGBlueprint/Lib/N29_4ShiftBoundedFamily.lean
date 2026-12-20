import IGBlueprint.Lib.N29_4ShiftLocalize

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Localize the initially measurable constant shift by conditioning on
its magnitude bound. On each positive-probability such event, the full
stopped bracket family is available under the conditional probability. -/
theorem shifted_bounded_bracket_family {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} {w : Word} (hw : w.legal) (b : ℝ) {M : ChordMeans Ω} (hc : GreenBrackets P F X M)
    {S : Ω → Set ℝ≥0} {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} (he : Measurable[F 0] e)
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ (X x).capContinuous (V x) ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) (e x) (M x t))
    {E : ℝ} (hE : 0 ≤ E) (hprob : P {x | |e x| ≤ E} ≠ 0)
    {R : ℝ} (hR : 0 < R) (T : ℝ≥0) :
    let Q := (P {x | |e x| ≤ E})⁻¹ • P.restrict {x | |e x| ≤ E}
    IsProbabilityMeasure Q ∧
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime (usualAugmentation F Q) τ ∧
      (∀ x, τ x ≤ T) ∧
      (∀ᵐ x ∂Q, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T) ∧
      ∃ U Z : ℝ≥0 → Ω → ℝ, Martingale U (usualAugmentation F Q) Q ∧
        Martingale Z (usualAugmentation F Q) Q ∧
        (∀ᵐ x ∂Q, ∀ t,
          U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (V x (cutAt τ t x)) (e x)) ∧
          Z t x = (U t x)^2-4*((X x).cap (cutAt τ t x) : ℝ)) ∧
        ∀ s : ℝ, 8*(R+1)+4*wordRadius w (R+1)+2 < s →
          ∃ Y D C : ℝ≥0 → Ω → ℝ, Martingale Y (usualAugmentation F Q) Q ∧
            Martingale D (usualAugmentation F Q) Q ∧ Martingale C (usualAugmentation F Q) Q ∧
            (∀ x, Continuous (Y · x)) ∧ ∀ᵐ x ∂Q, ∀ t,
              Y t x = (X x).forceMean q w b (cutAt τ t x) (V x (cutAt τ t x)) (e x) (s*I) ∧
              D t x = (Y t x)^2-actualGreenDiff (X x) (cutAt τ t x) (s*I) (s*I) ∧
              C t x = U t x*Y t x-2*(((s : ℂ)*I).im-((X x).g (cutAt τ t x) (s*I)).im) := by
  let D := {x | |e x| ≤ E}
  have hD : MeasurableSet[F 0] D := by
    letI : MeasurableSpace Ω := F 0
    exact measurableSet_le he.abs measurable_const
  let Q := (P D)⁻¹ • P.restrict D
  have hQ : IsProbabilityMeasure Q := ⟨by
    simp only [Q,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hprob (measure_ne_top P D)⟩
  letI : IsProbabilityMeasure Q := hQ
  have hX' : ∀ᵐ x ∂Q, (X x).valid := Measure.ae_smul_measure (ae_restrict_of_ae hX) _
  have hs' : ∀ᵐ x ∂Q, Dense (S x) ∧ Continuous (V x) ∧ |e x| ≤ E ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) (e x) (M x t) := by
    filter_upwards [hX',Measure.ae_smul_measure (ae_restrict_of_ae hs) ((P D)⁻¹),
      Measure.ae_smul_measure (ae_restrict_mem (F.le 0 D hD)) ((P D)⁻¹)] with x hx hsx hd
    exact ⟨hsx.1,capContinuous_continuous hx hsx.2.1,hd,hsx.2.2⟩
  exact ⟨hQ,green_stopped_bracket_family hX' hA hw b (greenBrackets_initial_cond hc hD hprob) hE hs' hR T⟩

end IGBlueprint.Lib.N29_4
