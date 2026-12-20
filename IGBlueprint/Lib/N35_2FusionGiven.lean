import IGBlueprint.Lib.N35_2ExpandedJoint
import IGBlueprint.Lib.N35_2CutShape
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_2

theorem fusionConstant_cut (a : CircleWord) (r : Radial) (t : ℝ≥0) (q C : ℝ) :
    shiftedFusionConstant (r.atCut a t) q C = shiftedFusionConstant a q C := by
  unfold shiftedFusionConstant
  rw [←Equiv.sum_comp (cutLabel r a t)]
  simp

theorem initial_angle_ae {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal) :
    ∀ᵐ r ∂radial q μ a, r.W 0 = a.w := by
  obtain ⟨P,hP,F,X,hX,hXc,hLaw⟩ := exists_radialCode_experiment (μ := μ) hq ha.1 (legal_not_killed ha)
  letI := hP
  rw [←hLaw]
  apply ae_radial_of_experiment hX.2.1 hXc
  filter_upwards [hX.2.2.2.2] with x hx
  exact (radial_initial_state hx (codeNoise_zero x)).1

theorem empty_fusionStop (a : CircleWord) (h : a.data.length=0) (r : Radial) :
    fusionStop a r = 0 := by
  haveI : IsEmpty a.Idx := ⟨fun i => by have hh := i.isLt; omega⟩
  have he : {t : ℝ≥0 | ∀ i : a.Idx, r.gap a i t=0} = univ := by ext t; simp
  rw [fusionStop,he]
  exact le_antisymm (csInf_le (OrderBot.bddBelow _) (mem_univ 0)) zero_le

/-- The chosen disk kernel has the stipulated conditional remaining field
at the first full-fusion stop, before normalization of coincident labels. -/
theorem diskK_fusion_given {q b C : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) (hc : -2 < a.total) (hsub : a.total < q/2-2) :
    let P := diskK q b C a
    let τ := fusionStop a
    RecordStop (P.map Prod.fst) Radial.past τ ∧
      Given P (fun x => x.1.record a (τ x.1))
        (fun x => (x.1.rest (τ x.1),x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2))
        (fun z => diskK q b C z.2.2) := by
  intro P τ
  have hK : DiskKernels q b C (diskK q b C) := Classical.epsilon_spec (n21_1 q b C hq).2
  have hP : P.map Prod.fst = radial q (b/Real.sqrt q) a := (hK.2 a ha.1).1.1
  have hstop := (ae_fusion_stop_first (μ := b/Real.sqrt q) hq ha hc hsub).1
  refine ⟨hP.symm ▸ hstop,?_⟩
  obtain ⟨M,_,hM⟩ := (hK.2 a ha.1).2.2
  have hG := (hM τ hstop).2.2
  have htop : ∀ᵐ r ∂P.map Prod.fst, r.life=⊤ := hP.symm ▸ (legal_radial_global (μ := b/Real.sqrt q) hq ha).mono fun _ hr => hr.1
  have htop' := ae_of_ae_map measurable_fst.aemeasurable htop
  have he : P.restrict {x : DiskPair | (τ x.1:ℝ≥0∞)<x.1.life} = P :=
    Measure.restrict_eq_self_of_ae_mem (htop'.mono fun x hx => by simp [hx])
  change Given (P.restrict {x : DiskPair | (τ x.1:ℝ≥0∞)<x.1.life}) _ _ _ at hG
  rwa [he] at hG

/-- The full-fusion field kernel is the exact single-mark conditional
kernel with the prescribed height shift, and the path projection
satisfies all labelled equalities. -/
theorem diskK_normalized_fusion_given {q b C : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) (hc : -2 < a.total) (hsub : a.total < q/2-2) :
    let τ := fusionStop a
    let P := diskK q b C a
    ∃ F : Radial → Radial, AEMeasurable F (P.map Prod.fst) ∧
      (∀ᵐ x ∂P, IsLeast {t | ∀ i : a.Idx, x.1.gap a i t=0} (τ x.1) ∧
        (x.1.rest (τ x.1)).W=(F x.1).W ∧ (x.1.rest (τ x.1)).life=(F x.1).life ∧
        ∀ i : a.Idx, ∀ t, (x.1.rest (τ x.1)).V i.val t+a.offset i=(F x.1).V 0 t) ∧
      Given P (fun x => x.1.record a (τ x.1))
        (fun x => (F x.1,x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2))
        (fun z => diskK q b (shiftedFusionConstant a q C) (.one z.2.2.w z.2.2.w a.total)) := by
  intro τ P
  let μ := b/Real.sqrt q
  let H := fun x : DiskPair => x.1.record a (τ x.1)
  let Y := fun x : DiskPair => (x.1.rest (τ x.1),x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2)
  have hP : P.map Prod.fst=radial q μ a := (diskK_live_stops (b := b) (C := C) hq ha).2.1
  obtain ⟨hstop,hG⟩ := diskK_fusion_given (b := b) (C := C) hq ha hc hsub
  obtain ⟨G,hGm,hGc,hGinv⟩ := exists_fusion_projection (μ := μ) hq hc
  let G' (y : DiskPair) := (G y.1,y.2)
  have hG'm : Measurable G' := (hGm.comp measurable_fst).prodMk measurable_snd
  let F (r : Radial) := G (r.rest (τ r))
  have hcont : ∀ᵐ r ∂P.map Prod.fst, r∈IGBlueprint.Lib.RadTransfer.Cont := by
    rw [hP]
    exact (ae_radial_live_cuts (μ := μ) hq ha.1 (legal_not_killed ha)).mono fun _ hr => hr.1
  have hτ : AEMeasurable τ (P.map Prod.fst) := hstop.1
  have hrestm : AEMeasurable (fun r : Radial => r.rest (τ r)) (P.map Prod.fst) := by
    have h := (aemeasurable_radial_record_rest hcont a hτ.measurable_mk).2
    exact h.congr (hτ.ae_eq_mk.mono fun r hr => by change r.rest (hτ.mk τ r) = r.rest (τ r); rw [hr])
  have hFm : AEMeasurable F (P.map Prod.fst) := hGm.comp_aemeasurable hrestm
  have hf : ∀ᵐ r ∂P.map Prod.fst, IsLeast {t | ∀ i : a.Idx, r.gap a i t=0} (τ r) := by
    rw [hP]
    exact (ae_fusion_stop_first (μ := μ) hq ha hc hsub).2
  have hinit : ∀ᵐ r ∂P.map Prod.fst, a.data.length=0 → r.W (τ r)=a.w := by
    rw [hP]
    filter_upwards [initial_angle_ae (μ := μ) hq ha] with r hr hempty
    rw [show τ r=0 from empty_fusionStop a hempty r]
    exact hr
  have hsample : ∀ᵐ x ∂P, IsLeast {t | ∀ i : a.Idx, x.1.gap a i t=0} (τ x.1) ∧
      (a.data.length=0 → x.1.W (τ x.1)=a.w) :=
    ae_of_ae_map measurable_fst.aemeasurable (hf.and hinit)
  haveI : IsProbabilityMeasure P := (diskK_live_stops (b := b) (C := C) hq ha).1
  have hshape : ∀ᵐ z ∂P.map H, z.2.2=fusedCutWord a z.2.2.w ∧
      (a.data.length=0 → z.2.2.w=a.w) := by
    apply (ae_map_iff hG.1 ?_).2
    · filter_upwards [hsample] with x hx
      exact ⟨fused_cut_word_eq hx.1.1,hx.2⟩
    · have hw : Measurable (fun z : IGBlueprint.Lib.RMk.Rec => z.2.2.w) :=
        IGBlueprint.Lib.RMk.measurable_cw.comp measurable_snd.snd
      have he : MeasurableSet {z : IGBlueprint.Lib.RMk.Rec | a.data.length=0 → z.2.2.w=a.w} := by
        by_cases hn : a.data.length=0
        · simp only [hn,true_implies]
          exact measurableSet_eq_fun hw (measurable_const (a := a.w))
        · have he : {z : IGBlueprint.Lib.RMk.Rec | a.data.length=0 → z.2.2.w=a.w}=univ := by ext z; simp [hn]
          rw [he]; exact MeasurableSet.univ
      exact (IGBlueprint.Lib.N21_1Pair.measurableSet_word_eq measurable_snd.snd ((measurable_fusedCutWord a).comp hw)).inter he
  have hfiber (z : IGBlueprint.Lib.RMk.Rec) (hz : z.2.2=fusedCutWord a z.2.2.w)
      (hz' : a.data.length=0 → z.2.2.w=a.w) :
      let c := z.2.2
      c.legal ∧ (∀ i : c.Idx, c.gap i=0) ∧ -2 < c.total ∧ c.total=a.total ∧
      shiftedFusionConstant c q C=shiftedFusionConstant a q C ∧
      (∀ᵐ y ∂diskK q b (shiftedFusionConstant c q C) (fusedWord c),G (expandFusion c y.1)=y.1) ∧
      (∀ s : Radial, expandFusion c s=expandFusion a s) := by
    intro c
    let r := fusedCutPath a c.w
    have he : r.atCut a 0=c := (fusedCutPath_word a c.w).trans hz.symm
    have h0 : ∀ i : c.Idx, c.gap i=0 := he ▸ cut_full_fusion (fusedCutPath_gap a c.w)
    have hct : c.total=a.total := he ▸ cut_total r a 0
    have hc' : -2 < c.total := hct.symm ▸ hc
    have hpath : ∀ᵐ y ∂diskK q b (shiftedFusionConstant c q C) (fusedWord c), G (expandFusion c y.1)=y.1 := by
      have hp := (diskK_live_stops (b := b) (C := shiftedFusionConstant c q C) hq (fusedWord_legal hc')).2.1
      have hi : ∀ᵐ s ∂radial q μ (fusedWord c), G (expandFusion c s)=s := he ▸ hGinv r 0 hz'
      have hh : ∀ᵐ s ∂(diskK q b (shiftedFusionConstant c q C) (fusedWord c)).map Prod.fst, G (expandFusion c s)=s := by rw [hp]; exact hi
      exact ae_of_ae_map measurable_fst.aemeasurable hh
    exact ⟨zero_gap_legal h0 hc',h0,hc',hct,he ▸ fusionConstant_cut a r 0 q C,hpath,fun s => he ▸ expandFusion_cut_eq a r s 0⟩
  have hnew := IGBlueprint.Lib.N29_2.given_comp_output hG hG'm
  have hkernel' : (fun z => (diskK q b C z.2.2).map G') =ᵐ[P.map H]
      (fun z => diskK q b (shiftedFusionConstant a q C) (.one z.2.2.w z.2.2.w a.total)) := by
    filter_upwards [hshape] with z hz
    obtain ⟨hlegal,h0,hc',hct,hshift,hpath,hexpand⟩ := hfiber z hz.1 hz.2
    rw [diskK_expanded_fusion (b := b) (C := C) hq hlegal hc' h0,Measure.map_map hG'm (measurable_expandJoint z.2.2)]
    have hid : G' ∘ expandJoint z.2.2 =ᵐ[diskK q b (shiftedFusionConstant z.2.2 q C) (fusedWord z.2.2)] id :=
      hpath.mono fun y hy => Prod.ext hy rfl
    rw [Measure.map_congr hid,Measure.map_id,hshift]
    unfold fusedWord
    rw [hct]
  have hgiven := IGBlueprint.Lib.N20_0.given_kernel_congr hnew hkernel'
  let E : Set DiskPair := {y | encodeRadial (expandFusion a (G y.1))=encodeRadial y.1}
  have hE : MeasurableSet E := measurableSet_eq_fun
    (measurable_encodeRadial.comp ((measurable_expandFusion a).comp (hGm.comp measurable_fst)))
    (measurable_encodeRadial.comp measurable_fst)
  have hEgood : ∀ᵐ z ∂P.map H, ∀ᵐ y ∂diskK q b C z.2.2, y∈E := by
    filter_upwards [hshape] with z hz
    obtain ⟨hlegal,h0,hc',hct,hshift,hpath,hexpand⟩ := hfiber z hz.1 hz.2
    rw [diskK_expanded_fusion (b := b) (C := C) hq hlegal hc' h0]
    apply (ae_map_iff (measurable_expandJoint z.2.2).aemeasurable hE).2
    filter_upwards [hpath] with y hy
    change encodeRadial (expandFusion a (G (expandFusion z.2.2 y.1)))=encodeRadial (expandFusion z.2.2 y.1)
    rw [hy,hexpand]
  have hEobs : ∀ᵐ x ∂P, Y x∈E := by
    exact IGBlueprint.Lib.N1_1.ae_of_given hG (hE.preimage measurable_snd) hEgood
  have hcont' := ae_of_ae_map measurable_fst.aemeasurable hcont
  refine ⟨F,hFm,?_,hgiven⟩
  filter_upwards [hsample,hEobs,hcont'] with x hx hy hcon
  let r := x.1.rest (τ x.1)
  have hrc : r∈IGBlueprint.Lib.RadTransfer.Cont := ⟨hcon.1.comp (continuous_const.add continuous_id),
    fun i => (hcon.2 i).comp (continuous_const.add continuous_id)⟩
  have hEq : expandCoincident a (G r)=r := by
    have hh := congrArg decodeRadial (show encodeRadial (expandFusion a (G r))=encodeRadial r from hy)
    rw [expandFusion_eq a (hGc r)] at hh
    simpa only [decodeRadial_encode (expandCoincident_continuous (hGc r)),decodeRadial_encode hrc] using hh
  refine ⟨hx.1,?_,?_,?_⟩
  · exact (congrArg Radial.W hEq).symm
  · exact (congrArg Radial.life hEq).symm
  · intro i t
    have hh := congrArg (fun s : Radial => s.V i.val t) hEq
    simp only [expandCoincident,dif_pos i.isLt] at hh
    change r.V i.val t+a.offset i=(G r).V 0 t
    linarith

end IGBlueprint.Lib.N35_2
