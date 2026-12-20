import IGBlueprint.Lib.N22_1SeamConditional
import IGBlueprint.Lib.N22_1CommonFieldGiven
import IGBlueprint.Lib.N22_1CollarPairGiven

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- The four scalar conditional-Gaussian comparisons on the buffered
collars imply the exact Radon--Nikodym seam identity for their joint
field laws. -/
theorem seam_weight_of_scalar_readers {X Y : Window}
    {μ : Measure (Fld X)} {ν : Measure (Fld Y)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W P WK PK : Measure (Fld X×Fld Y)} [SigmaFinite W]
    (hW : Equivalent W (μ.prod ν)) (hP : Equivalent P (μ.prod ν))
    (hWK : Equivalent WK (μ.prod ν)) (hPK : Equivalent PK (μ.prod ν))
    [SigmaFinite (W.map Prod.fst)] [SigmaFinite (P.map Prod.fst)]
    [SigmaFinite (W.map Prod.snd)] [SigmaFinite (P.map Prod.snd)]
    [SigmaFinite (WK.map Prod.fst)] [SigmaFinite (PK.map Prod.fst)]
    [SigmaFinite (WK.map Prod.snd)] [SigmaFinite (PK.map Prod.snd)]
    (hInside : ∀ c : CoordJ,∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given W Prod.snd (fun z=>z.1 (comb X c)) (fun y=>gaussianReal (r y) v) ∧
      Given P Prod.snd (fun z=>z.1 (comb X c)) (fun y=>gaussianReal (r y) v))
    (hInsideK : ∀ c : CoordJ,∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given WK Prod.snd (fun z=>z.1 (comb X c)) (fun y=>gaussianReal (r y) v) ∧
      Given PK Prod.snd (fun z=>z.1 (comb X c)) (fun y=>gaussianReal (r y) v))
    (hOutside : ∀ c : CoordJ,∃ r : Fld X→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given W Prod.fst (fun z=>z.2 (comb Y c)) (fun y=>gaussianReal (r y) v) ∧
      Given WK Prod.fst (fun z=>z.2 (comb Y c)) (fun y=>gaussianReal (r y) v))
    (hOutsideK : ∀ c : CoordJ,∃ r : Fld X→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P Prod.fst (fun z=>z.2 (comb Y c)) (fun y=>gaussianReal (r y) v) ∧
      Given PK Prod.fst (fun z=>z.2 (comb Y c)) (fun y=>gaussianReal (r y) v)) :
    ∃ c : ℝ,0<c ∧
      WK.withDensity (((P.map Prod.snd).rnDeriv (W.map Prod.snd))∘Prod.snd)=
        ENNReal.ofReal c • PK := by
  have hEquiv {Z : Type} [MeasurableSpace Z] {M N : Measure (Fld X×Fld Y)}
      (hM : Equivalent M (μ.prod ν)) (hN : Equivalent N (μ.prod ν))
      {f : Fld X×Fld Y→Z} (hf : Measurable f) : Equivalent (M.map f) (N.map f) :=
    ⟨(hM.1.trans hN.2).map hf,(hN.1.trans hM.2).map hf⟩
  obtain ⟨K₁,hK₁,hW₁,hP₁⟩ := exists_common_field_given measurable_snd measurable_snd
    (hEquiv hW hP measurable_snd) measurable_fst measurable_fst hInside
  obtain ⟨K₂,hK₂,hWK₂,hPK₂⟩ := exists_common_field_given measurable_snd measurable_snd
    (hEquiv hWK hPK measurable_snd) measurable_fst measurable_fst hInsideK
  obtain ⟨L₁,hL₁,hW₃,hWK₃⟩ := exists_common_field_given measurable_fst measurable_fst
    (hEquiv hW hWK measurable_fst) measurable_snd measurable_snd hOutside
  obtain ⟨L₂,hL₂,hP₄,hPK₄⟩ := exists_common_field_given measurable_fst measurable_fst
    (hEquiv hP hPK measurable_fst) measurable_snd measurable_snd hOutsideK
  letI := hK₁
  letI := hK₂
  letI := hL₁
  letI := hL₂
  exact seam_weight_of_conditionals hW hP hWK hPK
    (K₁ ×ₖ Kernel.id) (K₂ ×ₖ Kernel.id) (Kernel.id ×ₖ L₁) (Kernel.id ×ₖ L₂)
    (given_pair_of_snd K₁ hW₁) (given_pair_of_snd K₁ hP₁)
    (given_pair_of_snd K₂ hWK₂) (given_pair_of_snd K₂ hPK₂)
    (given_pair_of_fst L₁ hW₃) (given_pair_of_fst L₁ hWK₃)
    (given_pair_of_fst L₂ hP₄) (given_pair_of_fst L₂ hPK₄)

end IGBlueprint.Lib.N22_1
