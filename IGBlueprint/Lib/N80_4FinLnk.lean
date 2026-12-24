import IGBlueprint.Lib.N80_4FinSel
import IGBlueprint.Lib.N80_4FinTrj
import IGBlueprint.Lib.N80_4FinStp

/-!
# Node 80.4, `FieldExtension`: the link between a cut and its grown cut

`exists_linkKernel`: a Markov kernel which gives, for almost every cut, a code of the field of the cut together with a grown cut, such
that the masked code has the code law of the grown cut.  The law of the pair (field, grown cut) of 79.1 is such a coupling for each
cut.  The text of 79.1 does not say that this law depends measurably on the cut (`GrowthCode`); a measurable choice of the coupling
is enough here.
-/

namespace IGBlueprint.Root80_4

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace Piece

open IGBlueprint.Lib.N79_1Field IGBlueprint.Lib.N79_1Cross

/-- The growth law depends measurably on the cut (`growthMeasurable` of 79.1). -/
theorem aemeasurable_growthLaw (p : PairParameters) (hp : p.good) (hN : N79_1) (ν : Measure AnnularCut) [SigmaFinite ν]
    (s' : ℝ) (hgood : ∀ᵐ J ∂ν, GoodCut p J ∧ s' ∈ Ioo 0 J.modulus) :
    AEMeasurable (fun J : AnnularCut => J.growthLaw p s') ν := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  by_cases h0 : ν = 0
  · rw [h0]; exact aemeasurable_zero_measure
  have : (ae ν).NeBot := ae_neBot.2 h0
  obtain ⟨I, hI, -⟩ := hgood.exists
  have hm : AnnularCut.growthMeasurable p := (hN p I hp hI.1 hI.2.1 hI.2.2).2.2.2.2.2.2.1
  have hg : Measurable fun J : AnnularCut => (J, s') := measurable_id.prodMk measurable_const
  have hae2 : ∀ᵐ z ∂(ν.toFinite.map fun J : AnnularCut => (J, s')),
      z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧ z.2 ∈ Ioo 0 z.1.modulus :=
    ae_map_of_ae (P := fun z : AnnularCut × ℝ => z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧
      z.2 ∈ Ioo 0 z.1.modulus) _ hg (by
        rw [ae_toFinite]; exact hgood.mono fun J h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
  exact ((hm _ inferInstance hae2).1.comp_measurable hg).mono_ac (absolutelyContinuous_toFinite ν)

/-- **The link kernel.** -/
theorem exists_linkKernel (p : PairParameters) (hp : p.good) (hN : N79_1) (M : OuterObservation)
    [Nonempty AnnularCut] (ν : Measure AnnularCut) [SigmaFinite ν] (s' : ℝ) (κ κ' : Kernel AnnularCut Code)
    [IsMarkovKernel κ] [IsMarkovKernel κ']
    (hgood : ∀ᵐ J ∂ν, (GoodCut p J ∧ s' ∈ Ioo 0 J.modulus) ∧ J.outer = M ∧ IsProbabilityMeasure (J.gaussian p))
    (hκ' : ∀ᵐ J ∂ν, κ' J = (J.gaussian p).map (code J.window))
    (hκ : ∀ᵐ J ∂ν, ∀ᵐ x ∂J.growthLaw p s', κ x = (x.gaussian p).map (code x.window)) :
    ∃ Γ : Kernel AnnularCut (Code × AnnularCut), IsMarkovKernel Γ ∧ ∀ᵐ J ∂ν, (Γ J).map Prod.fst = κ' J ∧
      ∀ φ : AnnularCut × Code → ℝ≥0∞, Measurable φ →
        ∫⁻ z, φ (linkMap (fun z : AnnularCut × Code => maskF M z.1 z.2) z).1 ∂Γ J =
          ∫⁻ x, ∫⁻ c, φ (x, c) ∂κ x ∂J.growthLaw p s' := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hlink : Measurable fun z : Code × AnnularCut =>
      (linkMap (fun z : AnnularCut × Code => maskF M z.1 z.2) z).1 :=
    measurable_fst.comp (measurable_linkMap (measurable_maskF M))
  have hpairm : ∀ᵐ J ∂ν, AEMeasurable (fun h => (code J.window h, J.unselectedGrowth p s' h)) (J.gaussian p) :=
    hgood.mono fun J h => aemeasurable_pair p hp hN h.1.1 h.1.2
  have hgrm : ∀ᵐ J ∂ν, AEMeasurable (J.unselectedGrowth p s') (J.gaussian p) := hpairm.mono fun J h => h.snd
  obtain ⟨K, hKM, hK⟩ := exists_version ν (fun J : AnnularCut => J.growthLaw p s')
    (aemeasurable_growthLaw p hp hN ν s' (hgood.mono fun J h => h.1)) (by
      filter_upwards [hgood, hgrm] with J h h1
      have := h.2.2
      exact (Measure.isProbabilityMeasure_map_iff h1).2 inferInstance)
  obtain ⟨Γ, hΓM, hΓ⟩ := N80_4Fin.exists_coupling_kernel ν (measurable_fst (α := Code) (β := AnnularCut)) hlink κ'
    (K ⊗ₖ κ.prodMkLeft AnnularCut) (by
      filter_upwards [hgood, hpairm, hgrm, hK, hκ', hκ] with J h hpm hgm hKJ hκJ hκg
      have hpr := h.2.2
      refine ⟨(J.gaussian p).map (fun h => (code J.window h, J.unselectedGrowth p s' h)),
        (Measure.isProbabilityMeasure_map_iff hpm).2 inferInstance, ?_, ?_⟩
      · rw [hκJ]
        exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpm
      · refine Measure.ext_of_lintegral _ fun φ hφ => ?_
        have hφ1 : Measurable fun x => ∫⁻ c, φ (x, c) ∂κ x := Measurable.lintegral_kernel_prod_right' (κ := κ) hφ
        have h0 := lintegral_map' (f := fun z : Code × AnnularCut =>
          φ (linkMap (fun z : AnnularCut × Code => maskF M z.1 z.2) z).1) (hφ.comp hlink).aemeasurable hpm
        rw [lintegral_map hφ hlink, h0, Kernel.lintegral_compProd _ _ _ hφ, hKJ]
        have h1 := growth_step p hp hN M h.1.1 h.2.1 h.1.2 hpr κ inferInstance
          (N := {x | κ x ≠ (x.gaussian p).map (code x.window)}) (fun x hx => not_not.1 hx)
          ((ae_of_ae_map hgm hκg).mono fun _ h => not_not.2 h) φ hφ
        exact h1.symm.trans (lintegral_map' hφ1.aemeasurable hgm).symm)
  refine ⟨Γ, hΓM, ?_⟩
  filter_upwards [hΓ, hK] with J h hKJ
  refine ⟨h.1, fun φ hφ => ?_⟩
  rw [← lintegral_map hφ hlink, h.2, Kernel.lintegral_compProd _ _ _ hφ, hKJ]
  rfl

end Piece

end IGBlueprint.Root80_4
