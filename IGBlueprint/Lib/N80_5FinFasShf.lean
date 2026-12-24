import IGBlueprint.Lib.N80_5FinFix
import IGBlueprint.Lib.N80_5FinJnExc1
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N42_1FinRead

/-!
# Node 80.5: a fixed shift of the field (for `ExteriorExitFromF`)

* `gff_shift`: a free field plus a fixed regular field is a free field with the shifted mean.
* `greenGivenOn_shift`: the exterior Markov property moves with a fixed shift of the field.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N80_5FinFas

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
open scoped NNReal ENNReal Real Classical

/-- A free field plus a fixed regular field is a free field with the shifted mean. -/
theorem gff_shift {Ω : Type} [MeasurableSpace Ω] {U : Window} {P : Measure Ω} {H : Ω → Fld U} {m g : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) (hg : LocallyIntegrableOn g (points U)) (h : GFF P H m) :
    GFF P (fun x => H x + regular U g) (fun z => m z + g z) := by
  obtain ⟨hP, hH, hZ⟩ := (N25_2.gff_iff hm).1 h
  refine (N25_2.gff_iff (hm.add hg)).2 ⟨hP, (N25_2.measurable_add_fld _).comp hH, ?_⟩
  have e : (fun ω => H ω + regular U g - regular U (fun z => m z + g z)) = fun ω => H ω - regular U m := by
    funext ω
    rw [Fill.regular_add hm hg]
    abel
  exact e ▸ hZ

/-- The shift of the field by `g`, as an equivalence of the exit pairs. -/
def shiftEquiv {U : Window} (g : Fld U) : ExitPair U ≃ᵐ ExitPair U where
  toFun y := (y.1, y.2 + g)
  invFun y := (y.1, y.2 - g)
  left_inv y := Prod.ext rfl (add_sub_cancel_right y.2 g)
  right_inv y := Prod.ext rfl (sub_add_cancel y.2 g)
  measurable_toFun := measurable_fst.prodMk ((N25_2.measurable_add_fld g).comp measurable_snd)
  measurable_invFun := measurable_fst.prodMk ((N25_2.measurable_sub_fld g).comp measurable_snd)

/-- What is read of the ray alone is the same before and after the shift. -/
theorem readSigma_shift {U : Window} (J : Measure (ExitPair U)) (g : Fld U) (τ : PlaneRay → ℝ) (A : Set (ExitPair U)) :
    MeasurableSet[readSigma (J.map (shiftEquiv g)) (stopRead τ)] A ↔
      MeasurableSet[readSigma J (stopRead τ)] (shiftEquiv g ⁻¹' A) := by
  rw [N42_1Fin.mem_readSigma, N42_1Fin.mem_readSigma, (shiftEquiv g).measurableSet_preimage]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨T, hT, rfl⟩, h⟩
    exact ⟨_, ⟨T, hT, rfl⟩, (shiftEquiv g).measurableEmbedding.ae_map_iff.1 h⟩
  · rintro ⟨_, ⟨T, hT, rfl⟩, h⟩
    exact ⟨_, ⟨T, hT, rfl⟩, (shiftEquiv g).measurableEmbedding.ae_map_iff.2 h⟩

/-- The exterior Markov property moves with a fixed shift of the field. -/
theorem greenGivenOn_shift {U : Window} (J : Measure (ExitPair U)) [IsProbabilityMeasure J] (g : Fld U)
    (τ : PlaneRay → ℝ) (N : ExitPair U → Fld U)
    (h : GreenGivenOn J (readSigma J (stopRead τ)) Prod.snd N
      (fun y => points U \ y.1.trace (τ y.1)) (fun y => y.1.exterior (τ y.1))) :
    GreenGivenOn (J.map (shiftEquiv g)) (readSigma (J.map (shiftEquiv g)) (stopRead τ)) Prod.snd
      (fun y => N (y.1, y.2 - g) + g)
      (fun y => points U \ y.1.trace (τ y.1)) (fun y => y.1.exterior (τ y.1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hS := (shiftEquiv g).measurableEmbedding
  have hSe : ∀ y : ExitPair U, shiftEquiv g y = (y.1, y.2 + g) := fun _ => rfl
  have hNS : ∀ y : ExitPair U, N ((shiftEquiv g y).1, (shiftEquiv g y).2 - g) + g = N y + g := fun y => by
    rw [hSe]; simp only [add_sub_cancel_right]
  refine ⟨?_, fun B hB => ?_, fun φ => ?_⟩
  · refine hS.aemeasurable_map_iff.2 (((N25_2.measurable_add_fld g).comp_aemeasurable h1).congr ?_)
    exact ae_of_all _ fun y => (hNS y).symm
  · obtain ⟨B1, hB1, hae⟩ := h2 _ (N25_2.measurable_add_fld g hB)
    refine ⟨(shiftEquiv g).symm ⁻¹' B1, (readSigma_shift J g τ _).2 ?_, hS.ae_map_iff.2 ?_⟩
    · rw [← preimage_comp, MeasurableEquiv.symm_comp_self]; exact hB1
    · filter_upwards [hae] with y hy
      rw [mem_preimage, hNS, mem_preimage, MeasurableEquiv.symm_apply_apply]
      exact hy
  · refine hS.ae_map_iff.2 ?_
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
    filter_upwards [hback, hmul, h3 φ] with y h5 h6 h7 h8
    refine (h5.trans h6).trans ?_
    rw [hNS, h7 h8]
    show _ = charGaussian (N y φ + g φ) _
    rw [N27_3K1.charG_eq (N y φ), N27_3K1.charG_eq (N y φ + g φ)]
    unfold cis
    rw [mul_comm, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

end IGBlueprint.Lib.N80_5FinFas

end
