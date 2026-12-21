import IGBlueprint.Lib.N5_3PairSlit
import IGBlueprint.Lib.N5_3FullLawReduction
import IGBlueprint.Lib.N5_3FieldShift

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- The joint law of both curves and the observed slit patch determines the
joint law of the curves and the original field on the Sobolev full event. -/
theorem full_law_of_pairPatch {μ ν : Measure (Curve × Curve × HField)} {s : ℝ}
    (hs : 0 < s) (hs' : s < 1)
    (hμ : ∀ᵐ z ∂μ, dimH (pairSlit z.1 z.2.1) < ENNReal.ofReal (2-2*s) ∧ NegSobolev s z.2.2)
    (hν : ∀ᵐ z ∂ν, dimH (pairSlit z.1 z.2.1) < ENNReal.ofReal (2-2*s) ∧ NegSobolev s z.2.2)
    (hLaw : μ.map (fun z => (z.1,z.2.1,pairPatch z)) =
      ν.map (fun z => (z.1,z.2.1,pairPatch z))) : μ = ν := by
  obtain ⟨R,hR,hRec⟩ := n4_7.2 s hWin hs hs'
  let F := fun z : Curve × Curve × HField => (z.1,z.2.1,pairPatch z)
  let G := fun z : Curve × Curve × Patch => (z.1,z.2.1,R z.2.2)
  have hF : Measurable F := measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_pairPatch)
  have hG : Measurable G := measurable_fst.prodMk (measurable_snd.fst.prodMk (hR.comp measurable_snd.snd))
  have hGid (z : Curve × Curve × HField) (hz : dimH (pairSlit z.1 z.2.1) < ENNReal.ofReal (2-2*s) ∧
      NegSobolev s z.2.2) : G (F z) = z := by
    exact Prod.ext rfl (Prod.ext rfl (hRec _ inter_subset_left (pairSlit_closed _ _) hz.1 _ hz.2))
  have hEq := congrArg (fun m : Measure (Curve × Curve × Patch) => m.map G) hLaw
  rw [Measure.map_map hG hF,Measure.map_map hG hF] at hEq
  have heμ : G ∘ F =ᵐ[μ] id := hμ.mono hGid
  have heν : G ∘ F =ᵐ[ν] id := hν.mono hGid
  rw [Measure.map_congr heμ,Measure.map_congr heν,Measure.map_id,Measure.map_id] at hEq
  exact hEq

theorem pairSlit_dimension {k : ℝ} (hk : ordinary k) {L R : Curve}
    (hL : dimH (H ∩ L.finiteTrace) ≤ ENNReal.ofReal (1+k/8))
    (hR : dimH (H ∩ R.finiteTrace) ≤ ENNReal.ofReal (1+k/8)) :
    dimH (pairSlit L R) < ENNReal.ofReal (2-2*(1/8 : ℝ)) := by
  rw [pairSlit,inter_union_distrib_left,dimH_union]
  refine (max_le hL hR).trans_lt (ENNReal.ofReal_lt_ofReal_iff ?_ |>.2 ?_)
  · norm_num
  · linarith [hk.2]

/-- The actual field marginal is locally Sobolev-regular for every positive
exponent, with no additional external assumption. -/
theorem field_ae_negSob {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ H ∂w.field k, ∀ s : ℝ, 0 < s → NegSobolev s H := by
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  have h := (n4_7.1 k hk w (N5_2.ready_of_legal hw)).2
  rw [←N4_1.paired_snd' hk.1 hw.1]
  exact AeFactor.ae_map_of_ae measurable_snd h

/-- Both sampled full laws meet the Sobolev inverse's hypotheses whenever
their two path marginals agree. -/
theorem sampled_slit_support {k d : ℝ} (hk : ordinary k) {w v : Word}
    (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v)
    {F G : Curve × HField → Curve} (hF : Measurable F) (hG : Measurable G)
    (hpair : (paired k w).map (fun z => (z.1,F z)) = (paired k v).map (fun z => (G z,z.1))) :
    (∀ᵐ z ∂(paired k w).map (fun z => (z.1,F z,z.2)),
      dimH (pairSlit z.1 z.2.1) < ENNReal.ofReal (2-2*(1/8 : ℝ)) ∧ NegSobolev (1/8) z.2.2) ∧
    (∀ᵐ z ∂(paired k v).map (fun z => (G z,z.1,shift z.2 d)),
      dimH (pairSlit z.1 z.2.1) < ENNReal.ofReal (2-2*(1/8 : ℝ)) ∧ NegSobolev (1/8) z.2.2) := by
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hv.1
  have hL := (n4_7.1 k hk w (N5_2.ready_of_legal hw)).1
  have hR := (n4_7.1 k hk v (N5_2.ready_of_legal hv)).1
  have hFmap : (paired k w).map F = chordal k v := by
    have he := congrArg (fun m : Measure (Curve × Curve) => m.map Prod.snd) hpair
    rw [Measure.map_map measurable_snd (measurable_fst.prodMk hF),
      Measure.map_map measurable_snd (hG.prodMk measurable_fst)] at he
    change (paired k w).map F = (paired k v).map Prod.fst at he
    rwa [N4_5ZT.paired_fst hk.1 hv.1] at he
  have hGmap : (paired k v).map G = chordal k w := by
    have he := congrArg (fun m : Measure (Curve × Curve) => m.map Prod.fst) hpair
    rw [Measure.map_map measurable_fst (measurable_fst.prodMk hF),
      Measure.map_map measurable_fst (hG.prodMk measurable_fst)] at he
    change (paired k w).map Prod.fst = (paired k v).map G at he
    rw [N4_5ZT.paired_fst hk.1 hw.1] at he
    exact he.symm
  have hL' := ae_of_ae_map (measurable_fst : Measurable (Prod.fst : Curve × HField → Curve)).aemeasurable
    ((N4_5ZT.paired_fst hk.1 hw.1).symm ▸ hL)
  have hR' := ae_of_ae_map (measurable_fst : Measurable (Prod.fst : Curve × HField → Curve)).aemeasurable
    ((N4_5ZT.paired_fst hk.1 hv.1).symm ▸ hR)
  have hFL := ae_of_ae_map hF.aemeasurable (hFmap.symm ▸ hR)
  have hGR := ae_of_ae_map hG.aemeasurable (hGmap.symm ▸ hL)
  have hN := (n4_7.1 k hk w (N5_2.ready_of_legal hw)).2
  have hshift : Measurable (fun H : HField => shift H d) := N25_2.measurable_add_fld _
  have hd' : DiffBy k (-d) v w := by
    intro x hx
    have he := hd x (by rwa [union_comm])
    linarith
  have hm : (paired k v).map (fun z => shift z.2 d) = w.field k := by
    change (paired k v).map ((fun H : HField => shift H d) ∘ Prod.snd) = _
    rw [←Measure.map_map hshift measurable_snd,N4_1.paired_snd' hk.1 hv.1]
    simpa only [neg_neg] using (field_shift_of_diffBy hd').symm
  have hNv := ae_of_ae_map (hshift.comp measurable_snd).aemeasurable (hm.symm ▸ field_ae_negSob hk hw)
  constructor
  · apply AeFactor.ae_map_of_ae (measurable_fst.prodMk (hF.prodMk measurable_snd))
    filter_upwards [hL',hFL,hN] with z h1 h2 h3
    exact ⟨pairSlit_dimension hk h1 h2,h3 _ (by norm_num)⟩
  · apply AeFactor.ae_map_of_ae (hG.prodMk (measurable_fst.prodMk (hshift.comp measurable_snd)))
    filter_upwards [hGR,hR',hNv] with z h1 h2 h3
    exact ⟨pairSlit_dimension hk h1 h2,h3 _ (by norm_num)⟩

end IGBlueprint.Lib.N5_3
