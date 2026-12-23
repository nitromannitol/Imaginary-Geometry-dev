import IGBlueprint.Lib.N80_5FinGrfTxt
import IGBlueprint.Lib.N80_5FinFasExt

/-!
# Node 80.5: the exterior law of the turned ray and the shifted field, exterior form

`greenGivenOn_shift` and `prescription_shift` of `N80_5FinFasShf`, `N80_5FinFasPre` with `groundedE`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N80_5FinGrf

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
  IGBlueprint.Lib.N80_5FinFas
open scoped NNReal ENNReal Real Classical

/-- The exterior Markov clause moves with a fixed shift of the field. -/
theorem greenGivenE_shift {U : Window} (J : Measure (ExitPair U)) [IsProbabilityMeasure J] (g : Fld U)
    (τ : PlaneRay → ℝ) (N : ExitPair U → Fld U)
    (h : GreenGivenE J (readSigma J (stopRead τ)) Prod.snd N
      (fun y => points U \ y.1.trace (τ y.1)) (fun y => y.1.exterior (τ y.1))) :
    GreenGivenE (J.map (shiftEquiv g)) (readSigma (J.map (shiftEquiv g)) (stopRead τ)) Prod.snd
      (fun y => N (y.1, y.2 - g) + g)
      (fun y => points U \ y.1.trace (τ y.1)) (fun y => y.1.exterior (τ y.1)) := by
  have hS := (shiftEquiv g).measurableEmbedding
  have hSe : ∀ y : ExitPair U, shiftEquiv g y = (y.1, y.2 + g) := fun _ => rfl
  have hNS : ∀ y : ExitPair U, N ((shiftEquiv g y).1, (shiftEquiv g y).2 - g) + g = N y + g := fun y => by
    rw [hSe]; simp only [add_sub_cancel_right]
  intro φ
  refine hS.ae_map_iff.2 ?_
  have hGle : readSigma J (stopRead τ) ≤ Prod.instMeasurableSpace := N42_1Fin.readSigma_le (P := J) (stopRead τ)
  have hGle' : readSigma (J.map (shiftEquiv g)) (stopRead τ) ≤ Prod.instMeasurableSpace := N42_1Fin.readSigma_le (P := J.map (shiftEquiv g)) (stopRead τ)
  have : IsProbabilityMeasure (J.map (shiftEquiv g)) :=
    (Measure.isProbabilityMeasure_map_iff (shiftEquiv g).measurable.aemeasurable).2 inferInstance
  set f : ExitPair U → ℂ := fun y => cis (y.2 φ) with hf
  have hfm : Measurable f := by
    have h5 : Measurable fun y : ExitPair U => y.2 φ := (LQGMetric.measurable_distOn_apply φ).comp measurable_snd
    unfold f cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h5).mul_const _)
  have hfi : ∀ P : Measure (ExitPair U), IsProbabilityMeasure P → Integrable f P := fun P _ =>
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun y => (Complex.norm_exp_ofReal_mul_I (y.2 φ)).le)
  have hfS : ∀ y, f (shiftEquiv g y) = cis (g φ) * f y := fun y => by
    show cis (y.2 φ + g φ) = cis (g φ) * cis (y.2 φ)
    unfold cis
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  set k := (J.map (shiftEquiv g))[f | readSigma (J.map (shiftEquiv g)) (stopRead τ)] with hk
  have hkm : StronglyMeasurable[readSigma (J.map (shiftEquiv g)) (stopRead τ)] k := stronglyMeasurable_condExp
  have hSm : Measurable[readSigma J (stopRead τ), readSigma (J.map (shiftEquiv g)) (stopRead τ)] (shiftEquiv g) := fun A hA => (readSigma_shift J g τ A).1 hA
  have hfSi : Integrable (fun y => cis (g φ) * f y) J := (hfi J inferInstance).const_mul _
  have hback : (fun y => k (shiftEquiv g y)) =ᵐ[J] J[fun y => cis (g φ) * f y | readSigma J (stopRead τ)] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hGle hfSi ?_ ?_
      (hkm.comp_measurable hSm).aestronglyMeasurable
    · intro A _ _
      have h5 : Integrable k (J.map (shiftEquiv g)) := integrable_condExp
      exact (h5.comp_measurable (shiftEquiv g).measurable).integrableOn
    · intro A hA _
      have hA' : MeasurableSet[readSigma (J.map (shiftEquiv g)) (stopRead τ)] ((shiftEquiv g).symm ⁻¹' A) := by
        refine (readSigma_shift J g τ _).2 ?_
        rw [← preimage_comp, MeasurableEquiv.symm_comp_self]; exact hA
      have h5 := setIntegral_condExp hGle' (hfi _ this) hA'
      rw [hS.setIntegral_map, hS.setIntegral_map, ← preimage_comp, MeasurableEquiv.symm_comp_self,
        preimage_id] at h5
      rw [h5]
      exact integral_congr_ae (ae_of_all _ hfS)
  have hmul : J[fun y => cis (g φ) * f y | readSigma J (stopRead τ)] =ᵐ[J] fun y => cis (g φ) * J[f | readSigma J (stopRead τ)] y :=
    condExp_smul (cis (g φ)) f (readSigma J (stopRead τ))
  filter_upwards [hback, hmul, h φ] with y h5 h6 h7 h8
  refine (h5.trans h6).trans ?_
  rw [hNS, h7 h8]
  show _ = charGaussian (N y φ + g φ) _
  rw [N27_3K1.charG_eq (N y φ), N27_3K1.charG_eq (N y φ + g φ)]
  unfold cis
  rw [mul_comm, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem prescription_shiftE {Ω : Type} [MeasurableSpace Ω] {U V : Window} (q : Seed) (P : Measure Ω) [IsProbabilityMeasure P]
    {a : Ω → PlaneRay} {H : Ω → Fld U} {m g : ℂ → ℝ} (ha : AEMeasurable a P) (hH : Measurable H)
    (hU : properData U m) (hg : Harmonic (points U) g) (hG : GFF P H m)
    (hpath : ∀ᵐ r ∂P.map a, r.stoppedAt V ∧ r.admissibleTo (r.exitTime V) ∧ (q.ρ = 0 → r.passiveTo (r.exitTime V)))
    (hmarkov : ∀ τ, exitStop V (P.map fun x => (a x, H x)) τ → ∃ N : ExitPair U → Fld U,
      (∀ᵐ y ∂P.map fun x => (a x, H x), groundedE y.1 q (fun z => m z + g z) (τ y.1) (N y + regular U g)) ∧
      GreenGivenE (P.map fun x => (a x, H x)) (readSigma (P.map fun x => (a x, H x)) (stopRead τ)) Prod.snd N
        (fun y => points U \ y.1.trace (τ y.1)) (fun y => y.1.exterior (τ y.1))) :
    ∃ J : Measure (ExitPair U), properData U (fun z => m z + g z) ∧ ExteriorPrescriptionE q (fun z => m z + g z) V J ∧
      J.map (fun y => rayQ y.1) = P.map (fun x => rayQ (a x)) := by
  have hpair : AEMeasurable (fun x => (a x, H x)) P := ha.prodMk hH.aemeasurable
  have hUg : properData U (fun z => m z + g z) :=
    ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, InnerProductSpace.HarmonicOnNhd.add hU.2.2.2.2 hg⟩
  have hmi : LocallyIntegrableOn m (points U) := N22_1Fin.locallyIntegrableOn_of_proper hU
  have hgi : LocallyIntegrableOn g (points U) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hg z hz).1.continuousAt.continuousWithinAt) U.isOpen.measurableSet
  set J₀ := P.map fun x => (a x, H x) with hJ₀
  have hJ₀p : IsProbabilityMeasure J₀ := (Measure.isProbabilityMeasure_map_iff hpair).2 inferInstance
  set S := shiftEquiv (U := U) (regular U g) with hS
  have hSm := S.measurable
  have hfst₀ : J₀.map Prod.fst = P.map a := by
    rw [hJ₀, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]; rfl
  have hfst : (J₀.map S).map Prod.fst = P.map a := by
    rw [Measure.map_map measurable_fst hSm, ← hfst₀]; rfl
  have hsnd : (J₀.map S).map Prod.snd = P.map (fun x => H x + regular U g) := by
    rw [Measure.map_map measurable_snd hSm, hJ₀,
      AEMeasurable.map_map_of_aemeasurable (measurable_snd.comp hSm).aemeasurable hpair]; rfl
  have hrayQ : Measurable rayQ := Measurable.of_eval fun r => N22_1Fin.measurable_rayη (r : ℝ)
  refine ⟨J₀.map S, hUg, ⟨?_, ?_, fun τ hτ => ?_⟩, ?_⟩
  · exact N22_1Fin.gff_map (hmi.add hgi) (gff_shift hmi hgi hG)
      ((Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).2 hJ₀p) measurable_snd hsnd
  · rw [← hfst] at hpath
    exact ae_of_ae_map measurable_fst.aemeasurable hpath
  · have hτ₀ : exitStop V J₀ τ := by
      refine ⟨?_, S.measurableEmbedding.ae_map_iff.1 hτ.2⟩
      rw [hfst₀, ← hfst]; exact hτ.1
    obtain ⟨N, hN, hgr⟩ := hmarkov τ hτ₀
    refine ⟨fun y => N (y.1, y.2 - regular U g) + regular U g, S.measurableEmbedding.ae_map_iff.2 ?_,
      greenGivenE_shift J₀ (regular U g) τ N hgr⟩
    filter_upwards [hN] with y hy
    show groundedE y.1 q _ (τ y.1) (N (y.1, y.2 + regular U g - regular U g) + regular U g)
    rw [add_sub_cancel_right]
    exact hy
  · show (J₀.map S).map (rayQ ∘ Prod.fst) = _
    rw [← Measure.map_map hrayQ measurable_fst, hfst,
      AEMeasurable.map_map_of_aemeasurable hrayQ.aemeasurable ha]
    rfl

end IGBlueprint.Lib.N80_5FinGrf

end
