import IGBlueprint.Lib.N25_5BankComplete
import IGBlueprint.Lib.N21_2Anchor
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The exposed-bank theorem can be used on any positive eligible
event of the original individual record. The conditional Gaussian
laws and the union germ are retained on the very same physical
experiment; normalizing the event does not change those laws. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal N25Bank
open LQGMetric

namespace IGBlueprint.Lib.N27_5EligibleBank

theorem condExp_normalized_restrict {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G≤mΩ)
    {E : Set Ω} (hE : MeasurableSet[G] E) (hpos : P E≠0)
    {f : Ω→ℂ} (hf : Integrable f P) :
    let Q := (P E)⁻¹ • P.restrict E
    condExp G Q f=ᵐ[Q] condExp G P f := by
  intro Q
  have hc0 : (P E)⁻¹≠0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hct : (P E)⁻¹≠⊤ := ENNReal.inv_ne_top.2 hpos
  haveI : IsFiniteMeasure Q := (P.restrict E).smul_finite hct
  have hfQ : Integrable f Q := (integrable_smul_measure hc0 hct).2 hf.restrict
  have hcQ : Integrable (condExp G P f) Q :=
    (integrable_smul_measure hc0 hct).2 integrable_condExp.restrict
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hG hfQ (fun _ _ _=>hcQ.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro S hS _
  change (∫ x in S,condExp G P f x ∂((P E)⁻¹ • P.restrict E))=
    ∫ x in S,f x ∂((P E)⁻¹ • P.restrict E)
  rw [Measure.restrict_smul,integral_smul_measure,integral_smul_measure,
    Measure.restrict_restrict (hG S hS),setIntegral_condExp hG hf (hS.inter hE)]

/-- Recorded variables remain recorded on the dominated eligible
experiment with the original observation algebra. -/
theorem recorded_ac {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P Q : Measure Ω} {G : MeasurableSpace Ω} {F : Ω→X}
    (hAc : Q≪P) (hF : Recorded P G F) : Recorded Q G F := by
  refine ⟨hF.1.mono_ac hAc,?_⟩
  intro B hB
  obtain ⟨C,hC,he⟩ := hF.2 B hB
  exact ⟨C,hC,hAc.ae_le he⟩

/-- The actual two splits remain valid on the normalized positive
event, using the original sigma fields. -/
theorem splitMean_on_eligible {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G≤mΩ)
    {E : Set Ω} (hE : MeasurableSet[G] E) (hpos : P E≠0)
    {b : Background} {h M : Ω→Fld b.U} {A : Ω→Window}
    (hh : AEMeasurable h P) (hS : SplitMean b P G h A M) :
    SplitMean b ((P E)⁻¹ • P.restrict E) G h A M := by
  let Q := (P E)⁻¹ • P.restrict E
  have hAc : Q≪P := Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  obtain ⟨hA,hM,hKnown,hHarm,hNoise⟩ := hS
  obtain ⟨h0,h0K,hChar⟩ := hNoise
  refine ⟨recorded_ac hAc hA,hM.mono_ac hAc,recorded_ac hAc hKnown,hAc.ae_le hHarm,
    h0.mono_ac hAc,?_,?_⟩
  · exact (recorded_ac hAc (show Recorded P G (fun _=>0 : Ω→Fld b.U) from ⟨h0,h0K⟩)).2
  · intro φ
    let f (x : Ω) := cis ((h x-M x) φ)
    have hc : Continuous cis := by unfold cis;fun_prop
    have hf : Integrable f P := Integrable.of_bound
      (hc.measurable.comp_aemeasurable ((measurable_distOn_apply φ).comp_aemeasurable
        (N25_5BankMoments.aemeasurable_sub_field hh hM))).aestronglyMeasurable 1
      (ae_of_all _ fun _=>(IGBlueprint.Lib.norm_cis _).le)
    exact (condExp_normalized_restrict hG hE hpos hf).trans (hAc.ae_le (hChar φ))

/-- The exact 25.5 conclusion applies on eligible samples even when
a chosen chart exists only on that earlier-record event. The later
union avoidance condition is tested after this conditionalization. -/
theorem splitMean_oddAcross_on_eligible {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Background) {G₁ G : MeasurableSpace Ω} (hg : G₁≤G) (ha : G≤mΩ)
    (h M₁ M : Ω→Fld b.U) (A B : Ω→Window) (f : Ω→ℂ→ℂ) (r : ℝ)
    (hh : AEMeasurable h P) (hs : ∀ᵐ x∂P,B x≤A x ∧ A x≤b.U)
    (hm₁ : SplitMean b P G₁ h A M₁) (hm : SplitMean b P G h B M)
    (hc : Recorded P G₁ f) {E : Set Ω} (hE : MeasurableSet[G₁] E)
    (hf : ∀ᵐ x∂P.restrict E,BankChartHyp[points (A x),r,f x]) :
    ∀ᵐ x∂P,x∈E→MapsTo (f x) (halfDisk r) (points (B x))→
      ∀ u∈Ioo 0 r,OddAcrossHyp[u,hvalue (M x-M₁ x)∘f x] := by
  have hEm : MeasurableSet E := ha _ (hg _ hE)
  apply (ae_restrict_iff' hEm).1
  by_cases hpos : P E=0
  · rw [Measure.restrict_eq_zero.2 hpos]
    simp
  let Q := (P E)⁻¹ • P.restrict E
  have hc0 : (P E)⁻¹≠0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hAc : Q≪P := Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have hQ : IsProbabilityMeasure Q := by
    constructor
    simp [Q,Measure.smul_apply,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)]
  have hOdd := N25_5BankComplete.splitMean_oddAcross G₁ G Q b h M₁ M A B f r hQ hg ha
    (hAc.ae_le hs) (splitMean_on_eligible (hg.trans ha) hE hpos hh hm₁)
    (splitMean_on_eligible ha (hg _ hE) hpos hh hm) (recorded_ac hAc hc)
    (Measure.smul_absolutelyContinuous.ae_le hf)
  change ∀ᵐ x∂((P E)⁻¹ • P.restrict E),MapsTo (f x) (halfDisk r) (points (B x))→
    ∀ u∈Ioo 0 r,OddAcrossHyp[u,hvalue (M x-M₁ x)∘f x] at hOdd
  rw [Measure.ae_smul_measure_eq hc0 (P.restrict E)] at hOdd
  exact hOdd

end IGBlueprint.Lib.N27_5EligibleBank

#print axioms IGBlueprint.Lib.N27_5EligibleBank.condExp_normalized_restrict
#print axioms IGBlueprint.Lib.N27_5EligibleBank.splitMean_on_eligible
#print axioms IGBlueprint.Lib.N27_5EligibleBank.splitMean_oddAcross_on_eligible
