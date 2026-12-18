import IGBlueprint.Lib.N4_1ShareTests

/-! Compare the conditional field laws on a common unzipped window. The
unchanged sealed noise is allowed to be singular. The active fields are
compared on a smaller buffered observation in the two flat coordinates. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N4_1

open IGBlueprint LQGMetric

theorem prob_unzipped {O Ob : Window} {M : ℂ → ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (σ : ℝ) (hM : Harmonic H M) (hObO : points Ob ⊆ points O)
    (hd : DifferentiableOn ℂ f (points O)) (hi : InjOn f (points O))
    (hf : MapsTo f (points O) H) (hl : Lift (points O) f a) :
    IsProbabilityMeasure ((gffLaw hWin M).map (coordField Ob f a σ)) := by
  have := N25_2.isProbabilityMeasure_gffLaw hWin_adm'
    (hM.continuousOn.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet)
  have hm : Measurable (coordField Ob f a σ : HField → Fld Ob) :=
    measurable_pullAdd (hd.mono hObO) (hi.mono hObO) (fun _ hz => hf (hObO hz))
      (fun z hz => (hl.2 z (hObO hz)).1) (continuousOn_const.mul (hl.1.mono hObO))
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

theorem ac_of_active_charts {U O Ob : Window} {M₁ M₂ : ℂ → ℝ} {f₁ f₂ : ℂ → ℂ} {a₁ a₂ : ℂ → ℝ}
    {σ : ℝ} (hM₁ : Harmonic H M₁) (hM₂ : Harmonic H M₂)
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points Ob).Nonempty)
    (hd₁ : DifferentiableOn ℂ f₁ (points O)) (hi₁ : InjOn f₁ (points O))
    (hf₁ : MapsTo f₁ (points O) H) (hl₁ : Lift (points O) f₁ a₁) (hfl₁ : FlatAt O Ob f₁)
    (hd₂ : DifferentiableOn ℂ f₂ (points O)) (hi₂ : InjOn f₂ (points O))
    (hf₂ : MapsTo f₂ (points O) H) (hl₂ : Lift (points O) f₂ a₂) (hfl₂ : FlatAt O Ob f₂)
    (hlim : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (x - r) (x + r), Tendsto
        (fun z => (M₁ (f₁ z) - σ * a₁ z) - (M₂ (f₂ z) - σ * a₂ z)) (𝓝[H] (t : ℂ)) (𝓝 0))
    {μ ν : Measure (Fld U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : Measure (CoordJ → ℝ)} [IsProbabilityMeasure P] {F : Fld Ob → CoordJ → ℝ}
    (hF : Measurable F)
    (hμ : SplitTests μ ((gffLaw hWin M₁).map (coordField Ob f₁ a₁ σ)) F P)
    (hν : SplitTests ν ((gffLaw hWin M₂).map (coordField Ob f₂ a₂ σ)) F P) :
    μ ≪ ν := by
  have := prob_unzipped σ hM₁ hObO hd₁ hi₁ hf₁ hl₁
  have := prob_unzipped σ hM₂ hObO hd₂ hi₂ hf₂ hl₂
  have he := local_equiv_of_charts hM₁ hM₂ hOH hObO hObc hclO hne hd₁ hi₁ hf₁ hl₁ hfl₁
    hd₂ hi₂ hf₂ hl₂ hfl₂ hlim
  exact ac_of_split_tests he.1 hF hμ hν

end IGBlueprint.Lib.N4_1
