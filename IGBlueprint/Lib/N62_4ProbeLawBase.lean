import IGBlueprint.Lib.N62_4ProbeGraph
import IGBlueprint.Lib.N62_4NormJoint
import IGBlueprint.Lib.N62_4StageGraph
import IGBlueprint.Lib.N6_3Line
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N42_1RecordOperations
import InteractingSLE.Spec.Sec5.CfRegQ

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N5_2 N7_1N

/-- The physical probe obtained from the same field via the joint Borel
centered graph and the actual translation by its root. -/
def physicalProbe (k : ℝ) (w : Word) (x : ℝ) (h : HField) : Curve :=
  N42_1RecordOperations.mapCurve (N42_1RecordOperations.translateCode x) (probeGraph k w x h)

theorem measurable_physicalProbe (k : ℝ) : Measurable fun p : (Word × ℝ) × HField=>physicalProbe k p.1.1 p.1.2 p.2 :=
  N42_1RecordOperations.measurable_mapCurve.comp
    ((N42_1RecordOperations.measurable_translateCode.comp measurable_fst.snd).prodMk (measurable_probeGraph k))

/-- A probe's full capacity stage is read Borelly from the actual shifted
field, with a word determined by the original finite boundary data. -/
def probeStage (k : ℝ) (w : Word) (x : ℝ) (h : HField) :=
  uniformStageGraph ((k,N42_1RootCode.root k w x),probeField x h)

theorem measurable_probeStage (k : ℝ) : Measurable fun p : (Word × ℝ) × HField=>probeStage k p.1.1 p.1.2 p.2 :=
  measurable_uniformStageGraph.comp
    ((measurable_const.prodMk ((N42_1RootCode.measurable_root k).comp measurable_fst)).prodMk
      (measurable_probeField.comp (measurable_fst.snd.prodMk measurable_snd)))

/-- The original field marginal, realized on the joint holder space, is
the actual GFF with the original finite Steps data. -/
theorem gff_paired_steps {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered) :
    IsGFFWithBoundaryData (paired k w) Prod.snd (N7_1H.stepsOf k w).value
      ((N7_1H.stepsOf k w).changes : Set ℝ) := by
  have hh := N7_1F.gff_word k w
  have hEq : (w.field k).map id=(paired k w).map Prod.snd := by rw [Measure.map_id,N4_1.paired_snd' hk hw]
  have h := Sec5.CfRegQ.isGFFWithBoundaryData_of_map_eq hh measurable_snd hEq
  change IsGFFWithBoundaryData (paired k w) Prod.snd (w.heights k) (N7_1H.marksF w : Set ℝ)
  rw [N7_1H.coe_marksF]
  exact h

/-- Uniqueness of the joint Borel curve on the normalized holder law. -/
theorem holder_graph_eq {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ordered)
    {A : Curve × HField → Curve}
    (ha : PathOf k (fw k w) (paired k w) Prod.snd A) :
    ∀ᵐ p ∂paired k w, A p=p.1 := by
  have hgA := N5_3.uniformGraph_spec hk.1 (norm_word hk.1 hw).1
  have h1 := hgA.2
  have h2 := hgA.2
  rw [←ha.2] at h1
  have h1' := ae_of_ae_map ha.1 h1
  rw [paired_normalized hk.1 hw] at h2
  filter_upwards [h1',h2] with p h₁ h₂
  exact h₁.symm.trans h₂

/-- The same joint Borel curve identifies the translated probe. -/
theorem physical_graph_eq {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ordered) (x : ℝ)
    {B : Curve × HField → Curve}
    (hb' : PathOf k (N42_1RootCode.root k w x) (paired k w)
      (fun p=>probeField x p.2) (fun p=>(B p).map (translate (-x)))) :
    ∀ᵐ p ∂paired k w, B p=physicalProbe k w x p.2 := by
  let b := N7_1H.stepsOf k w
  have hgB := N5_3.uniformGraph_spec hk.1 (word_ordered b k x 0)
  have h1 : ∀ᵐ p ∂paired k (N42_1RootCode.root k w x),
      N5_3.uniformGraph ((k,N42_1RootCode.root k w x),p.2)=p.1 := by
    rw [N42_1RootCode.root_eq_steps hw]
    exact hgB.2
  rw [←hb'.2] at h1
  have h1' := ae_of_ae_map hb'.1 h1
  have h2 := N4_1.ae_paired_geom hk.1 (word_ordered b k x 0)
  rw [←N42_1RootCode.root_eq_steps hw,←hb'.2] at h2
  have h2' := ae_of_ae_map hb'.1 h2
  filter_upwards [h1',h2'] with p h₁ h₂
  change probeGraph k w x p.2=(B p).map (translate (-x)) at h₁
  have htrace : (probeGraph k w x p.2).trace⊆closure half := h₁.symm ▸ h₂.2
  unfold physicalProbe
  rw [N42_1RecordOperations.mapCurve_eq (N5_2.continuous_translate _).continuousOn
    (fun _=>rfl) htrace,h₁]
  rw [N17_2Chart.map_map (K:=univ) (L:=univ) isCompact_univ isCompact_univ (subset_univ _)
    (N5_2.continuous_translate _).continuousOn (mapsTo_univ _ _) (N5_2.continuous_translate _).continuousOn]
  have he : translate (x:ℂ) ∘ translate (-x)=id := by
    funext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => change pt (z+-(x:ℂ)+(x:ℂ))=pt z; simp
  rw [he,N1_1.map_id]

/-- The actual moved field of a fixed boundary line is the centered
common-field observation. -/
theorem paired_centered_pathOf {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ordered)
    (x : ℝ) {B : Curve × HField → Curve}
    (hB : BoundaryLine k (N7_1H.stepsOf k w) x 0 (paired k w) Prod.snd B) :
    PathOf k (N42_1RootCode.root k w x) (paired k w)
      (fun p=>probeField x p.2) (fun p=>(B p).map (translate (-x))) := by
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw
  obtain ⟨hB',hTB,hPB⟩ := pathOf_boundary_all hk.1 hB
  have heB : hB'=fun p=>probeField x p.2 := by
    funext p
    rw [translate_eq_pullAdd (hTB p),zero_mul]
    rfl
  rw [heB] at hPB
  rw [N42_1RootCode.root_eq_steps hw]
  exact hPB

/-- A boundary line can be replaced by an almost everywhere equal
measurable curve observation on the same field space. -/
theorem boundaryLine_ae_replace {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {k x θ : ℝ} {b : Steps} {h : Ω → HField} {A C : Ω → Curve}
    (hA : BoundaryLine k b x θ P h A) (hm : AEMeasurable C P)
    (he : A=ᵐ[P] C) : BoundaryLine k b x θ P h C := by
  obtain ⟨-,η,ζ,hF,hAc⟩ := hA
  exact ⟨hm,η,ζ,hF,he.symm.trans hAc⟩

/-- The normalized opening boundary line is the actual holder. -/
theorem paired_holderLine {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ordered) :
    BoundaryLine k (N7_1H.stepsOf k w) 0 0 (paired k w) Prod.snd Prod.fst := by
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw
  have hb := N7_1H.stepsOf_valid k w
  have hh := gff_paired_steps hk.1 hw
  obtain ⟨A,hA⟩ := N6_3Line.exists_boundaryLine hk.1 hb 0 0 hh
  obtain ⟨hA',hTA,hPA⟩ := pathOf_boundary_all hk.1 hA
  have heA : hA'=Prod.snd := by
    funext p
    rw [translate_eq_pullAdd (hTA p),zero_mul]
    simp only [Complex.ofReal_zero,add_zero]
    rw [N4_6.pullAdd_id le_rfl (fun _=>0) (fun _=>rfl),N21_2.restrictField_self]
  rw [heA] at hPA
  have ha : PathOf k (fw k w) (paired k w) Prod.snd A := by
    simpa only [N7_1L.map_translate_zero] using hPA
  have hAe := holder_graph_eq hk hw ha
  exact boundaryLine_ae_replace hA measurable_fst.aemeasurable hAe

/-- The probe evaluated on the actual holder field has the full restarted
word's coupled law and hence its own Borel landing carrier. -/
theorem probeStage_law {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ordered) (x : ℝ) :
    HasLawOn (paired k w) (fun p=>(probeStage k w x p.2,probeField x p.2))
      (coupled k (N42_1RootCode.root k w x)) := by
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw
  have hH := gff_paired_steps hk.1 hw
  let v := N42_1RootCode.root k w x
  have hv : v.ordered := by
    change (N42_1RootCode.root k w x).ordered
    rw [N42_1RootCode.root_eq_steps hw]
    exact word_ordered _ _ _ _
  have hL := law_recentered_field hk (N7_1H.stepsOf_valid k w) hH x 0
  have hL' : HasLawOn (paired k w) (fun p=>probeField x p.2) (v.field k) := by
    unfold v
    rw [N42_1RootCode.root_eq_steps hw]
    simpa only [probeField,zero_mul] using hL
  have hG := uniformStageGraph_law hk.1 hv
  have hGm : Measurable (fun h : HField=>(uniformStageGraph ((k,v),h),h)) :=
    (measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)).prodMk measurable_id
  refine ⟨hGm.comp_aemeasurable hL'.1,?_⟩
  change (paired k w).map ((fun h=>(uniformStageGraph ((k,v),h),h)) ∘ fun p=>probeField x p.2)=_
  rw [←AEMeasurable.map_map_of_aemeasurable hGm.aemeasurable hL'.1,hL'.2,hG.2]

end IGBlueprint.Lib.N62_4
