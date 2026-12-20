import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N15_4ActualLines
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N5_2PhysicalCapFamily
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N21_2FieldSequence

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 N4_1 N5_2L

/-- The actual original boundary line has all the fixed physical launch
records on a single conull event, ready to disintegrate at the test stop. -/
theorem ambient_records {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k) {D : Steps} (hw : (D.word k 0 0).ready)
    {H : Ω→HField} {C : Ω→Curve} (hC : BoundaryLine k D 0 0 P H C) :
    ∃ Fset : Set {N : Nest // N.valid},Fset.Countable ∧
      (∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
        K⊆innerRelative N.val → outerRelative N.val⊆V →
        ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V) ∧
      ∃ G : (N : Fset)→Fld N.val.val.middle.inside→Curve,
        (∀ N : Fset,∀ A : Launch,A.valid N.val.val → (⟨D.word k 0 0,id,fun _=>0⟩ : Launch).matchesOn N.val.val k A →
          ∀ᵐ H ∂A.word.field k,G N (A.localField N.val.val k H)=A.segment N.val.val (graphPath k A.word H)) ∧
        ∀ᵐ ω ∂P,(C ω).Simple ∧ (C ω).start=pt 0 ∧ (C ω).trace⊆closure half ∧
          ∀ N : Fset,G N ((⟨D.word k 0 0,id,fun _=>0⟩ : Launch).localField N.val.val k (H ω))=
            (⟨D.word k 0 0,id,fun _=>0⟩ : Launch).segment N.val.val (C ω) := by
  let w := D.word k 0 0
  obtain ⟨H',hT,hP⟩ := pathOf_boundary_all hk.1 hC
  have he : H'=H := by
    funext ω
    rw [translate_eq_pullAdd (hT ω)]
    simp only [Complex.ofReal_zero,add_zero,zero_mul]
    rw [N4_6.pullAdd_id le_rfl _ (fun _=>rfl)]
    exact N21_2.restrictField_self _
  have hpair : PathOf k w P H C := by
    unfold PathOf at hP ⊢
    rw [he] at hP
    simpa only [N7_1L.map_translate_zero] using hP
  have hHlaw : P.map H=w.field k := by
    rw [←paired_snd' hk.1 hw.1,←hpair.2,AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair.1]
    rfl
  have hClaw : P.map C=chordal k w := by
    rw [←N4_5ZT.paired_fst hk.1 hw.1,←hpair.2,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair.1]
    rfl
  have hgraph := (N5_4.fieldGraph_graphPath hk.1 hw.1).2
  rw [←hpair.2] at hgraph
  have hgraph' : ∀ᵐ ω ∂P,graphPath k w (H ω)=C ω := ae_of_ae_map hpair.1 hgraph
  obtain ⟨Fset,hFc,hF⟩ := countable_physical_nests
  letI : Countable Fset := hFc.to_subtype
  let A : Launch := ⟨w,id,fun _=>0⟩
  have hG (N : Fset) := fixed_ambient_graph hk.1 h41 N.val.property hw
  choose G hGm hGA hGB using hG
  have hR : ∀ᵐ H ∂w.field k,∀ N : Fset,G N (A.localField N.val.val k H)=A.segment N.val.val (graphPath k w H) := by
    rw [ae_all_iff]
    intro N
    exact hGB N A (launch_valid_id N.val.property hw) (fun t ht=>⟨Iff.rfl,⟨0,tendsto_const_nhds,tendsto_const_nhds⟩,fun _=>rfl⟩)
  rw [←hHlaw] at hR
  have hR' := ae_of_ae_map hpair.1.snd hR
  have hgeom : ∀ᵐ c ∂chordal k w,c.Simple ∧ c.start=pt 0 ∧ c.trace⊆closure half := by
    filter_upwards [ae_chordal_simple_ready hk hw,N4_3Start.ae_start hk.1 hw.1 (PathMeasurable.aemeasurable_path hk.1 hw.1),N3_2.ae_trace hk.1 hw.1] with c hs h0 hH
    exact ⟨hs,by simpa [realPt] using h0,hH⟩
  rw [←hClaw] at hgeom
  refine ⟨Fset,hFc,hF,G,hGB,?_⟩
  filter_upwards [ae_of_ae_map hpair.1.fst hgeom,hgraph',hR'] with ω hω hgraph hR
  exact ⟨hω.1,hω.2.1,hω.2.2,fun N=>hgraph ▸ hR N⟩

end IGBlueprint.Lib.N15_4
