import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N4_1Seg

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L

/-- The graph for the fixed physical cap may be chosen before the
holder is observed. Every valid matched launch uses this same graph,
including its avoided perturbations. -/
theorem fixed_launch_graph {q : ℝ} (hq : 0<q) (h41 : ∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G)
    {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N)
    (hself : A.matchesOn N q A) :
    ∃ G : Fld N.middle.inside → Curve,Measurable G ∧ A.agreement N q G ∧
      ∀ B : Launch,B.valid N → A.matchesOn N q B → B.agreement N q G := by
  obtain ⟨_,G,hG,hAG,-⟩ := h41 N A A hN hA hA hself
  refine ⟨G,hG,hAG,fun B hB hmatch=>?_⟩
  exact agreement_transfer hG (h41 N A B hN hA hB hmatch).1
    (experiment_aemeasurable hN hA hq) (experiment_aemeasurable hN hB hq) hAG

/-- For an ambient word and a fixed valid physical nest, the
unperturbed graph may be applied directly to the field of any
deterministic matched coordinate. -/
theorem fixed_ambient_graph {q : ℝ} (hq : 0<q) (h41 : ∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G)
    {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready) :
    let A : Launch := ⟨w,id,fun _=>0⟩
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧ A.agreement N q G ∧
      ∀ B : Launch,B.valid N → A.matchesOn N q B →
        ∀ᵐ H ∂B.word.field q,G (B.localField N q H)=B.segment N (graphPath q B.word H) := by
  intro A
  have hA : A.valid N := launch_valid_id hN hw
  have hmatch : A.matchesOn N q A := fun _ _=>⟨Iff.rfl,⟨0,tendsto_const_nhds,tendsto_const_nhds⟩,fun _=>rfl⟩
  obtain ⟨G,hG,hAG,hBG⟩ := fixed_launch_graph hq h41 hN hA hmatch
  refine ⟨G,hG,hAG,fun B hb hm=>?_⟩
  have hw' := hb.1.1
  have hg : FieldGraph q B.word (graphPath q B.word) := Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hq hw')
  let Φ := fun g : HField=>(graphPath q B.word g,g)
  have hΦm : Measurable Φ := hg.1.prodMk measurable_id
  have he : (B.word.field q).map Φ=paired q B.word := by
    rw [←paired_snd' hq hw',Measure.map_map hΦm measurable_snd]
    conv_rhs => rw [←Measure.map_id (μ := paired q B.word)]
    apply Measure.map_congr
    filter_upwards [hg.2] with p hp
    show (graphPath q B.word p.2,p.2)=p
    rw [hp]
  have hae := (hBG B hb hm).1
  rw [←he] at hae
  exact ae_of_ae_map hΦm.aemeasurable hae

end IGBlueprint.Lib.N5_2
