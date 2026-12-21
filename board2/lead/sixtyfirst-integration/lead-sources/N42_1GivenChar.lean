import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2CutStoppedField
import IGBlueprint.Lib.N20_0Given
import InteractingSLE.GFF.PushforwardLaw

/-! Scalar conditional characteristic identities for the actual field,
including after restriction to the finite-duration event, identify its
literal conditional probability law. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N42_1GivenChar

/-- Equality of the countable rational test characteristics identifies
the entire conditional field distribution. -/
theorem given_of_chars {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → Z} {F : Ω → HField}
    (hR : Measurable R) (hF : Measurable F)
    {K : Z → Measure HField} (hK : Measurable K)
    (hprob : ∀ᵐ z ∂P.map R, IsProbabilityMeasure (K z))
    (h : ∀ φ : HTest, P[fun ω => Complex.exp (Complex.I*(F ω φ:ℂ))|observed R] =ᵐ[P]
      fun ω => ∫ g,Complex.exp (Complex.I*(g φ:ℂ))∂K (R ω)) : Given P R F K := by
  let κ := condDistrib F R P
  have hχ (φ : HTest) : ∀ᵐ ω ∂P,
      (∫ g,Complex.exp (Complex.I*(g φ:ℂ))∂κ (R ω)) =
      ∫ g,Complex.exp (Complex.I*(g φ:ℂ))∂K (R ω) := by
    let f (g : HField) := Complex.exp (Complex.I*(g φ:ℂ))
    have hf : Measurable f := (Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_distOn_apply φ))))
    have hfi : Integrable (f ∘ F) P :=
      Integrable.of_bound (hf.comp hF).aestronglyMeasurable 1 (ae_of_all _ fun ω=>(Complex.norm_exp_I_mul_ofReal (F ω φ)).le)
    exact (condExp_ae_eq_integral_condDistrib hR hF.aemeasurable hf.stronglyMeasurable hfi).symm.trans (h φ)
  have hall : ∀ᵐ ω ∂P, ∀ p : Σ s : Finset (ℕ × ℕ), s → ℚ,
      (∫ g,Complex.exp (Complex.I*(g (∑ i : p.1,(p.2 i:ℝ) • distGen hWin i):ℂ))∂κ (R ω)) =
      ∫ g,Complex.exp (Complex.I*(g (∑ i : p.1,(p.2 i:ℝ) • distGen hWin i):ℂ))∂K (R ω) :=
    ae_all_iff.2 fun p => hχ _
  have he : ∀ᵐ ω ∂P, κ (R ω)=K (R ω) := by
    filter_upwards [hall,ae_of_ae_map hR.aemeasurable hprob] with ω hω hp
    letI := hp
    exact InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s q => hω ⟨s,q⟩
  have hk : ∀ᵐ z ∂P.map R, κ z=K z :=
    (ae_map_iff hR.aemeasurable (N21_2.measurableSet_prob_eq κ.measurable hK (fun _=>inferInstance))).2 he
  exact N20_0.given_kernel_congr (N21_2.given_condDistrib hR.aemeasurable hF.aemeasurable) hk

/-- The closed finite-duration event is known both in the announced
history and in the retained record. Conditional characters therefore
descend to the record under the restricted measure. -/
theorem given_restrict_of_announced_chars {Ω Z : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → Z} {F : Ω → HField}
    (hF : Measurable F) {G : MeasurableSpace Ω} (hG : G ≤ mΩ) (hR : Measurable[G] R)
    {S : Set Ω} (hS : MeasurableSet[observed R] S)
    (K : Kernel Z HField) [IsMarkovKernel K]
    (h : letI := mΩ; ∀ φ : HTest, ∀ᵐ ω ∂P, ω ∈ S →
      P[fun ω' => Complex.exp (Complex.I*(F ω' φ:ℂ))|G] ω =
        ∫ g,Complex.exp (Complex.I*(g φ:ℂ))∂K (R ω)) :
    letI := mΩ; Given (P.restrict S) R F K := by
  letI := mΩ
  have hRm : Measurable R := hR.mono hG le_rfl
  have hOG : observed R ≤ G := hR.comap_le
  apply given_of_chars hRm hF K.measurable (ae_of_all _ fun _=>inferInstance)
  intro φ
  let f (g : HField) := Complex.exp (Complex.I*(g φ:ℂ))
  let v (ω : Ω) := ∫ g,f g∂K (R ω)
  have hf : Measurable f := Complex.measurable_exp.comp
    (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_distOn_apply φ)))
  have hnorm (g : HField) : ‖f g‖ ≤ 1 := (Complex.norm_exp_I_mul_ofReal _).le
  have hfi : Integrable (f ∘ F) P :=
    Integrable.of_bound (hf.comp hF).aestronglyMeasurable 1 (ae_of_all _ fun ω=>hnorm (F ω))
  have hv : StronglyMeasurable[observed R] v :=
    (hf.stronglyMeasurable.integral_kernel (κ:=K)).comp_measurable (comap_measurable R)
  have hvi : Integrable v (P.restrict S) := Integrable.of_bound
    (hv.mono hRm.comap_le).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by simpa [v] using (norm_integral_le_of_norm_le_const (μ:=K (R ω)) (ae_of_all _ hnorm)))
  have hr : (P.restrict S)[f ∘ F|G] =ᵐ[P.restrict S] v :=
    (condExp_restrict_ae_eq_restrict hG (hOG _ hS) hfi).trans
      ((ae_restrict_iff' (hRm.comap_le _ hS)).2 (h φ))
  exact (condExp_condExp_of_le hOG hG (μ:=P.restrict S) (f:=f ∘ F)).symm.trans
    ((condExp_congr_ae (m:=observed R) hr).trans
      (ae_of_all _ fun ω => congrFun (condExp_of_stronglyMeasurable hRm.comap_le hv hvi) ω))

end IGBlueprint.Lib.N42_1GivenChar

#print axioms IGBlueprint.Lib.N42_1GivenChar.given_of_chars

#print axioms IGBlueprint.Lib.N42_1GivenChar.given_restrict_of_announced_chars
