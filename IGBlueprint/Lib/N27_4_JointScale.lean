import IGBlueprint.Lib.N27_4_JointSep
import IGBlueprint.Lib.N27_4_JointEval
import IGBlueprint.Lib.N27_4_JointData

/-! The affine scale of the joint chart is observable (Node 27.4, card 149). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem measurable_joint_event {a b : HField → Stage} (ha : Measurable a) (hb : Measurable b)
    {G : Set HField} (hg : MeasurableSet G)
    (hA : ∀ x ∈ G, InnerStage (a x)) (hB : ∀ x ∈ G, InnerStage (b x)) (u v : ℚ) :
    let s := (u : ℝ).toNNReal
    let t := (v : ℝ).toNNReal
    MeasurableSet {h | h ∈ G ∧ ActiveCapSep (a h) (b h) u v ∧
      jointLo (a h) (b h) s t < jointHi (a h) (b h) s t} := by
  intro s t
  have ha' : Measurable fun h : G => a h.val := ha.comp measurable_subtype_coe
  have hb' : Measurable fun h : G => b h.val := hb.comp measurable_subtype_coe
  obtain ⟨d1, d2, d3, -⟩ := jointSet_data ha' hb' (fun x => hA x.1 x.2) (fun x => hB x.1 x.2) s t
  have hlo : Measurable fun x : G => jointLo (a x.val) (b x.val) s t :=
    measurable_hullTip d1 d2 d3 ((PathMeasurable.measurable_eta_at s).comp ha')
  have hhi : Measurable fun x : G => jointHi (a x.val) (b x.val) s t :=
    measurable_hullTip d1 d2 d3 ((PathMeasurable.measurable_eta_at t).comp hb')
  have h1 : MeasurableSet {x : G | jointLo (a x.val) (b x.val) s t < jointHi (a x.val) (b x.val) s t} :=
    measurableSet_lt hlo hhi
  have h2 : MeasurableSet {x : G | ActiveCapSep (a x.val) (b x.val) u v} :=
    measurableSet_activePair ha' hb' (fun x => hA x.1 x.2) (fun x => hB x.1 x.2) u v
  have h3 := (MeasurableEmbedding.subtype_coe hg).measurableSet_image.2 (h2.inter h1)
  have e : {h | h ∈ G ∧ ActiveCapSep (a h) (b h) u v ∧
      jointLo (a h) (b h) s t < jointHi (a h) (b h) s t} =
      Subtype.val '' ({x : G | ActiveCapSep (a x.val) (b x.val) u v} ∩
        {x : G | jointLo (a x.val) (b x.val) s t < jointHi (a x.val) (b x.val) s t}) := by
    ext h
    constructor
    · rintro ⟨hG, h5, h6⟩
      exact ⟨⟨h, hG⟩, ⟨h5, h6⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, ⟨h5, h6⟩, rfl⟩
      exact ⟨hx, h5, h6⟩
  rw [e]
  exact h3

end IGBlueprint.Lib.N27_4
