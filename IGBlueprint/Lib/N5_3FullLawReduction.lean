import IGBlueprint.Lib.N5_3SampledBoth
import IGBlueprint.Lib.N5_3UniformGraph


set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- A conditional law transfers between any two realizations of the same
observation-output law, including almost everywhere measurable realizations. -/
theorem conditional_of_joint_eq {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {A : Ω → X} {B : Ω → Y} {C : Ω' → X} {D : Ω' → Y}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hjoint : P.map (fun z => (A z,B z)) = Q.map (fun z => (C z,D z)))
    {T : X → Measure Y → Prop} (h : Conditional Q C D T) :
    Conditional P A B T := by
  obtain ⟨K,hK,hT⟩ := h
  obtain ⟨κ,hκ,hκK,hκlaw⟩ := N1_1.map_pair_eq_compProd hK
  letI := hκ
  have hm : P.map A = Q.map C := by
    have he := congrArg (fun μ : Measure (X × Y) => μ.map Prod.fst) hjoint
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hA.prodMk hB),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hK.1.prodMk hK.2.1)] at he
  let A' := hA.mk A
  let B' := hB.mk B
  have hA' := hA.measurable_mk
  have hB' := hB.measurable_mk
  have heA : P.map A' = P.map A := Measure.map_congr hA.ae_eq_mk.symm
  have heAB : P.map (fun z => (A' z,B' z)) = P.map (fun z => (A z,B z)) := by
    apply Measure.map_congr
    filter_upwards [hA.ae_eq_mk,hB.ae_eq_mk] with z ha hb
    exact Prod.ext ha.symm hb.symm
  have hcomp : P.map (fun z => (A' z,B' z)) = (P.map A') ⊗ₘ κ := by
    rw [heAB,hjoint,hκlaw,heA,hm]
  have hgiven : Given P A' B' κ := by
    refine ⟨hA'.aemeasurable,hB'.aemeasurable,κ.measurable.aemeasurable,
      ae_of_all _ fun _ => inferInstance,?_⟩
    intro S T hS hT
    have he := congrArg (fun μ : Measure (X × Y) => μ (S ×ˢ T)) hcomp
    rw [Measure.map_apply (hA'.prodMk hB') (hS.prod hT),Measure.compProd_apply_prod hS hT,
      setLIntegral_map hS (κ.measurable_coe hT) hA'] at he
    exact he
  have hgiven' := RMk.given_congr hgiven hA.ae_eq_mk.symm hB.ae_eq_mk.symm
  rw [←hm] at hκK hT
  exact ⟨K,N20_0.given_kernel_congr hgiven' hκK,hT⟩

private theorem graph_of_path {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) {H : Ω → HField} {X : Ω → Curve}
    (h : PathOf k w P H X) : ∀ᵐ z ∂P, uniformGraph ((k,w),H z) = X z := by
  have hg := uniformGraph_spec hk hw
  exact ae_of_ae_map h.1 (h.2.symm ▸ hg.2)

/-- Equality of the two full sampled joint laws suffices for the frozen
two-angle statement on every actual realization. -/
theorem actual_reads_of_full_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k d : ℝ} (hk : ordinary k) {w v : Word}
    (hw : w.legal) (hv : v.legal) {H : Ω → HField} {L R : Ω → Curve}
    (hL : PathOf k w P H L) (hR : PathOf k v P (fun z => shift (H z) (-d)) R)
    {F G : Curve × HField → Curve} (hF : Measurable F) (hG : Measurable G)
    (hFc : Conditional (paired k w) Prod.fst (fun z => (F z,shift z.2 (-d)))
      (ReadsSecond k .right v (d/lam k-2)))
    (hGc : Conditional (paired k v) Prod.fst (fun z => (G z,shift z.2 d))
      (ReadsSecond k .left w (d/lam k-2)))
    (hfull : (paired k w).map (fun z => (z.1,F z,z.2)) =
      (paired k v).map (fun z => (G z,z.1,shift z.2 d))) :
    Conditional P L (fun z => (R z,shift (H z) (-d))) (ReadsSecond k .right v (d/lam k-2)) ∧
    Conditional P R (fun z => (L z,H z)) (ReadsSecond k .left w (d/lam k-2)) := by
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hv.1
  have hs (a : ℝ) : Measurable (fun H : HField => shift H a) := N25_2.measurable_add_fld _
  have hcancel (H : HField) : shift (shift H d) (-d) = H := by
    rw [N25_2Pin.shift_shift,add_neg_cancel,N25_2Pin.shift_zero]
  have hcancel' (H : HField) : shift (shift H (-d)) d = H := by
    rw [N25_2Pin.shift_shift,neg_add_cancel,N25_2Pin.shift_zero]
  let f := fun z : Curve × HField => (z.1,F z,z.2)
  let g := fun z : Curve × HField => (G z,z.1,shift z.2 d)
  have hfm : Measurable f := measurable_fst.prodMk (hF.prodMk measurable_snd)
  have hgm : Measurable g := hG.prodMk (measurable_fst.prodMk ((hs d).comp measurable_snd))
  let pr := fun z : Curve × Curve × HField => (z.2.1,shift z.2.2 (-d))
  let pl := fun z : Curve × Curve × HField => (z.1,z.2.2)
  have hpr : Measurable pr := measurable_snd.fst.prodMk ((hs (-d)).comp measurable_snd.snd)
  have hpl : Measurable pl := measurable_fst.prodMk measurable_snd.snd
  have hFR : PathOf k v (paired k w) (fun z => shift z.2 (-d)) F := by
    refine ⟨hF.aemeasurable.prodMk ((hs (-d)).comp measurable_snd).aemeasurable,?_⟩
    have he := congrArg (fun μ : Measure (Curve × Curve × HField) => μ.map pr) hfull
    rw [Measure.map_map hpr hfm,Measure.map_map hpr hgm] at he
    have hg : pr ∘ g = id := by funext z; exact Prod.ext rfl (hcancel z.2)
    rwa [hg,Measure.map_id] at he
  have hGL : PathOf k w (paired k v) (fun z => shift z.2 d) G := by
    refine ⟨hG.aemeasurable.prodMk ((hs d).comp measurable_snd).aemeasurable,?_⟩
    have he := congrArg (fun μ : Measure (Curve × Curve × HField) => μ.map pl) hfull
    rw [Measure.map_map hpl hfm,Measure.map_map hpl hgm] at he
    exact he.symm.trans Measure.map_id
  have hFRae := ae_of_ae_map hL.1 (hL.2.symm ▸ graph_of_path hk.1 hv.1 hFR)
  have hGLae := ae_of_ae_map hR.1 (hR.2.symm ▸ graph_of_path hk.1 hw.1 hGL)
  have hFactual : ∀ᵐ z ∂P, F (L z,H z) = R z := by
    filter_upwards [hFRae,graph_of_path hk.1 hv.1 hR] with z h1 h2
    exact h1.symm.trans h2
  have hGactual : ∀ᵐ z ∂P, G (R z,shift (H z) (-d)) = L z := by
    filter_upwards [hGLae,graph_of_path hk.1 hw.1 hL] with z h1 h2
    rw [hcancel'] at h1
    exact h1.symm.trans h2
  have hleft : P.map (fun z => (L z,R z,shift (H z) (-d))) =
      (paired k w).map (fun z => (z.1,F z,shift z.2 (-d))) := by
    let E := fun z : Curve × HField => (z.1,F z,shift z.2 (-d))
    have hE : Measurable E := measurable_fst.prodMk (hF.prodMk ((hs (-d)).comp measurable_snd))
    rw [←hL.2,AEMeasurable.map_map_of_aemeasurable hE.aemeasurable hL.1]
    apply Measure.map_congr
    filter_upwards [hFactual] with z hz
    exact Prod.ext rfl (Prod.ext hz.symm rfl)
  have hright : P.map (fun z => (R z,L z,H z)) =
      (paired k v).map (fun z => (z.1,G z,shift z.2 d)) := by
    let E := fun z : Curve × HField => (z.1,G z,shift z.2 d)
    have hE : Measurable E := measurable_fst.prodMk (hG.prodMk ((hs d).comp measurable_snd))
    rw [←hR.2,AEMeasurable.map_map_of_aemeasurable hE.aemeasurable hR.1]
    apply Measure.map_congr
    filter_upwards [hGactual] with z hz
    exact Prod.ext rfl (Prod.ext hz.symm (hcancel' (H z)).symm)
  exact ⟨conditional_of_joint_eq (measurable_fst.comp_aemeasurable hL.1) hR.1 hleft hFc,
    conditional_of_joint_eq (measurable_fst.comp_aemeasurable hR.1) hL.1 hright hGc⟩

end IGBlueprint.Lib.N5_3
