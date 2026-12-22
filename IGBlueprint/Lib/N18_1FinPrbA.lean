import IGBlueprint.Lib.N18_1FinStb
import IGBlueprint.Lib.N10_3FinC2
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 18.1: the winding side as a function of the chord and the point

* `side_const`: the winding side is constant on connected sets of the strip off the chord.
* `side_near`: it is constant near a pair (chord, point off the chord).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open InteractingSLE.Orientation (windNum_eq_of_isPreconnected)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem cont_toH : Continuous stripToH := by unfold stripToH; fun_prop

theorem cont_ptH : Continuous fun z : ℂ => pt (stripToH z) := OnePoint.continuous_coe.comp cont_toH

/-- The winding side is constant on connected sets of the strip off the chord. -/
theorem side_const {c : Curve} (hc : halfChord c) {S : Set ℂ} (hS : IsPreconnected S)
    (hV : S ⊆ points Vstrip) (hn : ∀ z ∈ S, pt (stripToH z) ∉ c.trace) {z w : ℂ} (hz : z ∈ S)
    (hw : w ∈ S) : onLeft c z ↔ onLeft c w := by
  rw [onLeft_iff hc (hV hz) (hn z hz), onLeft_iff hc (hV hw) (hn w hw)]
  have h1 : ContinuousOn (fun z : ℂ => IGBlueprint.cayley (pt (stripToH z))) S :=
    N5_3Fin.continuousOn_toRound.comp cont_ptH.continuousOn fun x hx =>
      subset_closure (N4_5.pt_mem_half (N9_5Fin.toH_mem (hV hx)))
  have h := windNum_eq_of_isPreconnected (continuous_rnd (shut_half hc)).continuousOn
    (rnd_loop (shut_loop hc)) (hS.image _ h1) (Set.disjoint_left.2 ?_)
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)
  · rw [h]
  · rintro _ ⟨x, hx, rfl⟩ ⟨t, -, ht⟩
    exact shut_miss hc (N9_5Fin.toH_mem (hV hx)) (hn x hx) _ ht

/-- The winding side is constant near a pair of a chord and a point off it. -/
theorem side_near {c : Curve} (hc : halfChord c) {z : ℂ} (hz : z ∈ points Vstrip)
    (hn : pt (stripToH z) ∉ c.trace) : ∃ r > 0, ∀ y : Curve, halfChord y → y ∈ ball c r →
      ∀ w ∈ ball z r, w ∈ points Vstrip ∧ pt (stripToH w) ∉ y.trace ∧ (onLeft c z ↔ onLeft y w) := by
  obtain ⟨δ, hδ, h1⟩ := indexStable c hc z hz hn
  have hO : IsOpen (points Vstrip ∩ (fun z : ℂ => pt (stripToH z)) ⁻¹' c.traceᶜ) :=
    Vstrip.isOpen.inter ((N9_8.isClosed_trace c).isOpen_compl.preimage cont_ptH)
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds ⟨hz, hn⟩)
  have hK : IsClosed ((fun z : ℂ => pt (stripToH z)) '' closedBall z r) :=
    ((isCompact_closedBall z r).image cont_ptH).isClosed
  have hd : Disjoint c.trace ((fun z : ℂ => pt (stripToH z)) '' closedBall z r) :=
    Set.disjoint_right.2 fun p ⟨x, hx, he⟩ => he ▸ (hrO hx).2
  obtain ⟨η, hη, h2⟩ := Metric.isOpen_iff.1 (N10_3Fin.isOpen_miss hK) c hd
  refine ⟨min r (min δ η), lt_min hr (lt_min hδ hη), fun y hy hcy w hw => ?_⟩
  have hyc : dist y c < min r (min δ η) := hcy
  have h3 := h2 (show y ∈ ball c η from hyc.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have h4 : ∀ x ∈ ball z r, pt (stripToH x) ∉ y.trace := fun x hx =>
    Set.disjoint_right.1 h3 ⟨x, ball_subset_closedBall hx, rfl⟩
  have h5 : ball z r ⊆ points Vstrip := fun x hx => (hrO (ball_subset_closedBall hx)).1
  have hw' : w ∈ ball z r := ball_subset_ball (min_le_left _ _) hw
  refine ⟨h5 hw', h4 w hw', (h1 y hy ?_).trans
    (side_const hy (convex_ball z r).isPreconnected h5 h4 (mem_ball_self hr) hw')⟩
  show dist c y < δ
  rw [dist_comm]
  exact hyc.trans_le ((min_le_right _ _).trans (min_le_left _ _))

end IGBlueprint.Lib.N18_1Fin
