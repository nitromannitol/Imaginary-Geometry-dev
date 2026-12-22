import IGBlueprint.Lib.N30_2ReadIndependence
import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N25_2Plane

/-! 25.3: a conditional expectation read through an independent uniform variable. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem ReadProduct {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H J : Type} [MeasurableSpace H] [MeasurableSpace J]
    {F : Ω → H} (hf : Measurable F) {G : Ω × ℝ → J} (hg : Measurable G)
    {k : H × ℝ → J} (hk : Measurable k) (he : ∀ p, G p = k (F p.1, p.2))
    {Y : Ω → ℝ} (hy : Integrable Y P) {q : Ω → ℝ}
    (hq : condExp (readSigma P F) P Y =ᵐ[P] q)
    (hm : Measurable[readSigma (P.prod (volume.restrict (Icc (0 : ℝ) 1))) G] (q ∘ Prod.fst)) :
    condExp (readSigma (P.prod (volume.restrict (Icc (0 : ℝ) 1))) G)
        (P.prod (volume.restrict (Icc (0 : ℝ) 1))) (Y ∘ Prod.fst)
      =ᵐ[(P.prod (volume.restrict (Icc (0 : ℝ) 1)))] q ∘ Prod.fst := by
  haveI : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := N25_2.isProb_unif
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hν
  have hqi : Integrable q P := integrable_condExp.congr hq
  have hYf : Integrable (Y ∘ Prod.fst) (P.prod ν) := hy.comp_fst ν
  have hqf : Integrable (q ∘ Prod.fst) (P.prod ν) := hqi.comp_fst ν
  have hle := N30_2ReadIndependence.readSigma_le_ambient (P := P.prod ν) G
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hYf (fun _ _ _ => hqf.integrableOn)
    (fun s hs _ => ?_) hm.stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨t, ⟨D, hD, rfl⟩, hst⟩ := N30_2ReadIndependence.known_of_readSigma (P := P.prod ν) G hs
  have hst' : (s : Set (Ω × ℝ)) =ᵐ[P.prod ν] (G ⁻¹' D : Set (Ω × ℝ)) :=
    hst.mono fun ω hω => propext hω
  rw [setIntegral_congr_set hst', setIntegral_congr_set hst',
    ← integral_indicator (hg hD), ← integral_indicator (hg hD),
    integral_prod_symm _ (hqf.indicator (hg hD)), integral_prod_symm _ (hYf.indicator (hg hD))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  set E : Set Ω := (fun ω => k (F ω, u)) ⁻¹' D with hE
  have hsec : ∀ v : Ω → ℝ, (fun x => (G ⁻¹' D).indicator (v ∘ Prod.fst) (x, u)) = E.indicator v := by
    intro v
    funext x
    have hiff : (x, u) ∈ G ⁻¹' D ↔ x ∈ E := by
      simp only [hE, mem_preimage, he]
    by_cases hx : x ∈ E
    · rw [indicator_of_mem (hiff.2 hx), indicator_of_mem hx]; rfl
    · rw [indicator_of_notMem (mt hiff.1 hx), indicator_of_notMem hx]
  dsimp only
  rw [hsec q, hsec Y]
  have hEm : MeasurableSet E := (hk.comp (hf.prodMk measurable_const)) hD
  rw [integral_indicator hEm, integral_indicator hEm]
  have hEr : MeasurableSet[readSigma P F] E :=
    N25_1.readSigma_of_known F hEm ⟨_, ⟨(fun y => k (y, u)) ⁻¹' D,
      (hk.comp (measurable_id.prodMk measurable_const)) hD, rfl⟩,
      Eventually.of_forall fun _ => Iff.rfl⟩
  calc (∫ x in E, q x ∂P) = ∫ x in E, condExp (readSigma P F) P Y x ∂P :=
        setIntegral_congr_ae hEm (hq.mono fun x hx _ => hx.symm)
    _ = ∫ x in E, Y x ∂P :=
        setIntegral_condExp (N30_2ReadIndependence.readSigma_le_ambient F) hy hEr

end IGBlueprint.Lib.N25_3
