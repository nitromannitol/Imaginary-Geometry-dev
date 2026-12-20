import IGBlueprint.Lib.N5_3MarkedCondition
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N5_3SampledFieldKernel

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- For one actual sampled order, the joint measurable pair conditional
kernel satisfies the countable normalized cell law tests almost surely. -/
theorem sampled_marked_condition {k d b : ℝ} (hk : ordinary k) {w v : Word}
    (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v) {side : Side}
    (hb : -2 < b) (hsep : side.sign*lam k-d = -side.sign*lam k*(1+b))
    {F : Curve × HField → Curve} (hF : Measurable F)
    (hFg : Given (paired k w) Prod.fst F (holderDraw k v side b))
    (hFb : ReadsBranches k d b w side F) :
    ∃ η : Kernel (Curve × Curve) HField, IsMarkovKernel η ∧
      (paired k w).map (fun z => ((z.1,F z),z.2)) =
        ((paired k w).map (fun z => (z.1,F z))) ⊗ₘ η ∧
      ∀ᵐ z ∂(paired k w).map (fun z => (z.1,F z)),
        (z.1.Simple ∧ halfChord z.1) ∧ SideThin side z.1 ∧
        Pasted z.1 z.2 side ∧ MarkedCondition k d b hk.1 w side η z := by
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  obtain ⟨κ,η,hκ,hη,hpair,hηlaw,hηGiven,hκGood⟩ := sampled_field_kernel hk hw hv hb hF hFg
  letI := hκ
  letI := hη
  let K := (dependentReadKernel κ F).fst
  letI : IsMarkovKernel (dependentReadKernel κ F) := dependentReadKernel_markov κ hF
  have hK (c : Curve) : K c = (κ c).map (fun H => F (c,H)) := by
    have hm : Measurable (fun H => (F (c,H),H)) := (hF.comp measurable_prodMk_left).prodMk measurable_id
    change (dependentReadKernel κ F).fst c = _
    rw [Kernel.fst_apply,dependentReadKernel_apply κ hF,Measure.map_map measurable_fst hm]
    rfl
  have hPair : (paired k w).map (fun z => (z.1,F z)) = chordal k w ⊗ₘ K := by
    rw [hpair]
    ext A hA
    have hT : Measurable (fun z : Curve × HField => (z.1,F z)) := measurable_fst.prodMk hF
    rw [Measure.map_apply hT hA,Measure.compProd_apply (hT hA),Measure.compProd_apply hA]
    refine lintegral_congr fun c => ?_
    have hFm : Measurable (fun H => F (c,H)) := hF.comp measurable_prodMk_left
    rw [hK,Measure.map_apply hFm (measurable_prodMk_left hA)]
    rfl
  refine ⟨η,hη,hηlaw,?_⟩
  rw [hPair]
  have hGeom := measurable_ordinary_pasted side
  have hCond := measurableSet_markedCondition k d b hk.1 w side η
  have hGood : MeasurableSet {z : Curve × Curve | (z.1.Simple ∧ halfChord z.1) ∧ SideThin side z.1 ∧
      Pasted z.1 z.2 side ∧ MarkedCondition k d b hk.1 w side η z} := by
    exact (hGeom.inter hCond).congr (by ext z; simp [and_assoc])
  apply Measure.ae_compProd_of_ae_ae hGood
  filter_upwards [hκGood] with c hc
  obtain ⟨hc,hm,hP,hFmap⟩ := hc
  have hFm : Measurable (fun H => F (c,H)) := hF.comp measurable_prodMk_left
  have hHolder := holderDraw_spec hk hv hb hc hm
  have hPaste' : ∀ᵐ y ∂(κ c).map (fun H => F (c,H)), Pasted c y side := hFmap.symm ▸ hHolder.2.1
  have hPaste : ∀ᵐ H ∂κ c, Pasted c (F (c,H)) side := ae_of_ae_map hFm.aemeasurable hPaste'
  obtain ⟨J,hJ,hJlaw⟩ := fixed_pair_conditioning hk hw hv hd hc hb hsep hP hFm hPaste
    (hFb hc hm hP) (hηGiven c)
  letI := hJ
  rw [hK]
  filter_upwards [hPaste',hJlaw] with y hy hJ'
  obtain ⟨hprod,hactive,hpassive⟩ := hJ'
  let Q (i : AllDisks c) := J i (allBranchRead side y i)
  letI (i : AllDisks c) : IsProbabilityMeasure (Q i) := inferInstance
  have hCell := cell_read_law hk.1 hw hv hd hc hy hb hsep hP (K := Q)
    (Q := η (c,y)) hprod hactive hpassive
  exact ⟨hc,hm,hy,markedCondition_of_cell_law hk.1 hw hv hd hb hc hy hCell.1 hCell.2⟩

end IGBlueprint.Lib.N5_3
