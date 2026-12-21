import IGBlueprint.Lib.N22_1SeamWeight
import IGBlueprint.Lib.N22_1SeamDensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Equivalent sigma-finite observation laws admit a strictly positive
finite real version of their Radon-Nikodym density. -/
theorem rnDeriv_real_version {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] (h : Equivalent μ ν) :
    let d := fun x=>(μ.rnDeriv ν x).toReal
    Measurable d ∧ (∀ᵐ x∂ν,0<d x) ∧ (∀ᵐ x∂ν,ENNReal.ofReal (d x)=μ.rnDeriv ν x) := by
  intro d
  have hpos := h.2.ae_le (Measure.rnDeriv_pos h.1)
  have hfin := Measure.rnDeriv_lt_top μ ν
  refine ⟨(Measure.measurable_rnDeriv μ ν).ennreal_toReal,?_,?_⟩
  · filter_upwards [hpos,hfin] with x hx hy
    exact ENNReal.toReal_pos (ne_of_gt hx) hy.ne
  · filter_upwards [hfin] with x hx
    exact ENNReal.ofReal_toReal hx.ne

/-- Shared conditional kernels over the four collar marginals imply
the scalar seam reweighting identity. The scalar is automatically
strictly positive and finite under the common product equivalences. -/
theorem seam_weight_of_conditionals {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W P WK PK : Measure (X×Y)} [SigmaFinite W]
    (hW : Equivalent W (μ.prod ν)) (hP : Equivalent P (μ.prod ν))
    (hWK : Equivalent WK (μ.prod ν)) (hPK : Equivalent PK (μ.prod ν))
    [SigmaFinite (W.map Prod.fst)] [SigmaFinite (P.map Prod.fst)]
    [SigmaFinite (W.map Prod.snd)] [SigmaFinite (P.map Prod.snd)]
    [SigmaFinite (WK.map Prod.fst)] [SigmaFinite (PK.map Prod.fst)]
    [SigmaFinite (WK.map Prod.snd)] [SigmaFinite (PK.map Prod.snd)]
    (K₁ K₂ : Kernel Y (X×Y)) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    (L₁ L₂ : Kernel X (X×Y)) [IsMarkovKernel L₁] [IsMarkovKernel L₂]
    (hWY : Given W Prod.snd id K₁) (hPY : Given P Prod.snd id K₁)
    (hWKY : Given WK Prod.snd id K₂) (hPKY : Given PK Prod.snd id K₂)
    (hWX : Given W Prod.fst id L₁) (hWKX : Given WK Prod.fst id L₁)
    (hPX : Given P Prod.fst id L₂) (hPKX : Given PK Prod.fst id L₂) :
    let Δ := (P.map Prod.snd).rnDeriv (W.map Prod.snd)
    ∃ c : ℝ,0<c ∧ WK.withDensity (Δ∘Prod.snd)=ENNReal.ofReal c • PK := by
  intro Δ
  have hEqP : Equivalent (P.map Prod.snd) (W.map Prod.snd) :=
    ⟨(hP.1.trans hW.2).map measurable_snd,(hW.1.trans hP.2).map measurable_snd⟩
  have hEqK : Equivalent (PK.map Prod.snd) (WK.map Prod.snd) :=
    ⟨(hPK.1.trans hWK.2).map measurable_snd,(hWK.1.trans hPK.2).map measurable_snd⟩
  have hEqX : Equivalent (WK.map Prod.fst) (W.map Prod.fst) :=
    ⟨(hWK.1.trans hW.2).map measurable_fst,(hW.1.trans hWK.2).map measurable_fst⟩
  have hEqPX : Equivalent (PK.map Prod.fst) (P.map Prod.fst) :=
    ⟨(hPK.1.trans hP.2).map measurable_fst,(hP.1.trans hPK.2).map measurable_fst⟩
  obtain ⟨hd,hdpos,hdEq⟩ := rnDeriv_real_version hEqP
  obtain ⟨hdk,hdkpos,hdkEq⟩ := rnDeriv_real_version hEqK
  obtain ⟨ha,hapos,haEq⟩ := rnDeriv_real_version hEqX
  obtain ⟨hb,hbpos,hbEq⟩ := rnDeriv_real_version hEqPX
  let δ y := (Δ y).toReal
  let δk y := ((PK.map Prod.snd).rnDeriv (WK.map Prod.snd) y).toReal
  let α x := ((WK.map Prod.fst).rnDeriv (W.map Prod.fst) x).toReal
  let β x := ((PK.map Prod.fst).rnDeriv (P.map Prod.fst) x).toReal
  have hPD := density_of_shared_collar measurable_snd K₁ hWY hPY hEqP.1
  have hWKD := density_of_shared_collar measurable_fst L₁ hWX hWKX hEqX.1
  have hPKD := density_of_shared_collar measurable_snd K₂ hWKY hPKY hEqK.1
  have hPKD' := density_of_shared_collar measurable_fst L₂ hPX hPKX hEqPX.1
  have hPD' : P=W.withDensity (fun z=>ENNReal.ofReal (δ z.2)) :=
    hPD.trans (withDensity_congr_ae (EventuallyEq.symm (ae_of_ae_map measurable_snd.aemeasurable hdEq)))
  have hWKD' : WK=W.withDensity (fun z=>ENNReal.ofReal (α z.1)) :=
    hWKD.trans (withDensity_congr_ae (EventuallyEq.symm (ae_of_ae_map measurable_fst.aemeasurable haEq)))
  have hPKD₂ : PK=WK.withDensity (fun z=>ENNReal.ofReal (δk z.2)) :=
    hPKD.trans (withDensity_congr_ae (EventuallyEq.symm (ae_of_ae_map measurable_snd.aemeasurable hdkEq)))
  have hPKD₃ : PK=P.withDensity (fun z=>ENNReal.ofReal (β z.1)) :=
    hPKD'.trans (withDensity_congr_ae (EventuallyEq.symm (ae_of_ae_map measurable_fst.aemeasurable hbEq)))
  have hpos : ∀ᵐ z∂μ.prod ν,0<δ z.2 ∧ 0<δk z.2 ∧ 0<α z.1 ∧ 0<β z.1 := by
    filter_upwards [hW.2.ae_le (ae_of_ae_map measurable_snd.aemeasurable hdpos),
      hWK.2.ae_le (ae_of_ae_map measurable_snd.aemeasurable hdkpos),
      hW.2.ae_le (ae_of_ae_map measurable_fst.aemeasurable hapos),
      hP.2.ae_le (ae_of_ae_map measurable_fst.aemeasurable hbpos)] with z h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨c,hc,hce⟩ := seam_weight_eq hW δ δk α β hd hdk ha hb hpos hPD' hWKD' hPKD₂ hPKD₃
  refine ⟨c,hc,?_⟩
  refine (withDensity_congr_ae (EventuallyEq.symm ((hWK.1.trans hW.2).ae_le (ae_of_ae_map measurable_snd.aemeasurable hdEq)))).trans hce

end IGBlueprint.Lib.N22_1
