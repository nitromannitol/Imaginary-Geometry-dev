import IGBlueprint.Lib.N27_4_JointScale
import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N27_4_LinkFacts

/-! The visible field of the joint chart is a coordinate field (Node 27.4, card 150). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem joint_visible {k δ : ℝ} {g : GatePair} {e : Side} (p : CorridorNestSpec g δ)
    {a b : HField → Stage} (ha : Measurable a) (hb : Measurable b)
    {G : Set HField} (hg : MeasurableSet G)
    (hA : ∀ x ∈ G, InnerStage (a x)) (hB : ∀ x ∈ G, InnerStage (b x)) {x y : ℝ} (hxy : x < y) (s t : ℝ≥0)
    (hord : ∀ h ∈ G, jointLo (a h) (b h) s t < jointHi (a h) (b h) s t) :
    let f := fun h => jointF x y (a h) (b h) s t
    let α := fun h => jointAngle x y (a h) (b h) s t
    (∀ z ∈ H, Measurable (G.indicator fun h => f h z)) ∧
    (∀ z ∈ H, Measurable (G.indicator fun h => α h z)) ∧
    Measurable (fun h : G => refVisible k e g p f α h.val) ∧
    AEMeasurable (refVisible k e g p f α) (refLaw k e g G) := by
  intro f α
  have ha' : Measurable fun w : G => a w.val := ha.comp measurable_subtype_coe
  have hb' : Measurable fun w : G => b w.val := hb.comp measurable_subtype_coe
  obtain ⟨d1, d2, d3, d4⟩ := jointSet_data ha' hb' (fun w => hA w.1 w.2) (fun w => hB w.1 w.2) s t
  have hlo : Measurable fun w : G => jointLo (a w.val) (b w.val) s t :=
    measurable_hullTip d1 d2 d3 ((PathMeasurable.measurable_eta_at s).comp ha')
  have hhi : Measurable fun w : G => jointHi (a w.val) (b w.val) s t :=
    measurable_hullTip d1 d2 d3 ((PathMeasurable.measurable_eta_at t).comp hb')
  have hc : ∀ w : G, 0 < jointScale x y (a w.val) (b w.val) s t := fun w =>
    div_pos (sub_pos.2 (hord w.1 w.2)) (sub_pos.2 hxy)
  have mc : Measurable fun w : G => jointScale x y (a w.val) (b w.val) s t :=
    (hhi.sub hlo).div_const _
  have md : Measurable fun w : G => jointLo (a w.val) (b w.val) s t -
      jointScale x y (a w.val) (b w.val) s t * x := hlo.sub (mc.mul_const x)
  obtain ⟨q1, q2⟩ := measurable_joint_chart d1 d2 d3 mc md hc
  have r1 : ∀ z ∈ H, Measurable fun w : G => f w.val z := q1
  have r2 : ∀ z ∈ H, Measurable fun w : G => α w.val z := q2
  have hs := fun w : G => joint_map_spec (d4 w) (hc w)
    (jointLo (a w.val) (b w.val) s t - jointScale x y (a w.val) (b w.val) s t * x)
  have s1 : ∀ w : G, DifferentiableOn ℂ (f w.val) H := fun w => (hs w).2.1
  have s2 : ∀ w : G, InjOn (f w.val) H := fun w => (hs w).2.2.1.injOn
  have s3 : ∀ w : G, MapsTo (f w.val) H H := fun w z hz => ((hs w).2.2.1.mapsTo hz).1
  have s4 : ∀ w : G, ContinuousOn (α w.val) H := fun w => (hs w).2.2.2.1
  clear_value f α
  clear hs q1 q2 mc md hc hlo hhi d1 d2 d3 d4
  have h2 : Measurable fun w : G => refVisible k e g p f α w.val :=
    link_visible p.obsWin_sub_H s1 s2 s3 s4 r1 r2 (chi k) _
  refine ⟨fun z hz => link_indicator hg (fun h => f h z) (r1 z hz),
    fun z hz => link_indicator hg (fun h => α h z) (r2 z hz), h2, ?_⟩
  unfold refLaw
  exact aemeasurable_restrict_of_measurable_subtype hg h2

end IGBlueprint.Lib.N27_4
