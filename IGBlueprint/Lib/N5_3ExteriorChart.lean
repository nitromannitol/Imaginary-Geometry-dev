import IGBlueprint.Lib.N5_3GapLiftMatch
import IGBlueprint.Lib.PocketExist

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region

/-- An untouched pocket and its genuine subdivision in the reversed order
have the same physical chart up to a positive source dilation. -/
theorem exterior_chart {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p q r : Pocket} (hp : p.ofChord c) (hs : p.side ≠ side)
    (hq : q.ofChord y) (hqs : q.side = side.opp)
    (hr : r.ofChord (q.branch c)) (hrs : r.side = q.side)
    (he : onSphere p.dom = q.chart '' onSphere r.dom) :
    ∃ a : ℝ, 0 < a ∧ EqOn p.chart ((q.chart ∘ r.chart) ∘ dilation a) (closure half) := by
  have hps : p.side = q.side := by cases side <;> cases hp' : p.side <;> cases hq' : q.side <;> simp_all [Side.opp]
  let σ := p.side.sign
  have hσ : σ*σ = 1 := N6_6.sign_mul_self _
  have hx : realPt σ ∈ p.side.physicalRay := N9_8.mem_physicalRay.2 (by change 0 < σ*σ; rw [hσ]; norm_num)
  have hbase : p.chart (realPt σ) ∈ p.base := mem_image_of_mem _ hx
  obtain ⟨x,hxr,hx'⟩ := hp.2.2.2.2.2.1 hbase
  have hxcl : realPt x ∈ closure (q.chart '' onSphere r.dom) := by rw [←he,hx']; exact base_closure hp hbase
  have hxoff : realPt x ∉ y.trace ∪ c.trace := by
    rw [hx']
    exact fun h => h.elim (disjoint_left.1 (pasted_avoids_opposite_base hcy hp hs) · hbase)
      (disjoint_left.1 hp.2.2.2.2.2.2.1 hbase)
  obtain ⟨_,u,hu,hue⟩ := subdivided_real_classification hyc hq hqs hr hxcl hxoff
  obtain ⟨z,hz,ht'⟩ := hu
  obtain ⟨t,ht,rfl⟩ := hz
  have ht'': t ∈ p.side.ray := by rw [hps,←hrs]; exact ht
  let a := σ*t
  have ha : 0 < a := ht''
  have hscale : a*σ = t := by dsimp [a]; rw [mul_comm σ t, mul_assoc,hσ,mul_one]
  have hR := N17_2Comp.stripChart_comp
    (fun h => N17_2Comp.pole_not_mem_half ((dom_in hq).trans sdiff_subset h))
    hq.2.2.2.2.1 hr.2.2.2.2.1 ((dom_in hr).trans sdiff_subset)
  rw [←he] at hR
  have hD := PocketExist.stripChart_dil hR ha
  let f := PocketExist.dilChart (q.chart ∘ r.chart) a
  have hf (z : ℝ) : f (realPt z) = q.chart (r.chart (realPt (a*z))) := by
    rw [show f = PocketExist.dilChart (q.chart ∘ r.chart) a from rfl, PocketExist.dilChart_of (N9_8.realPt_mem_closure_half z)]
    change q.chart (r.chart (dilation a (pt (z : ℂ)))) = _
    rw [PocketExist.dilation_pt,←Complex.ofReal_mul]
    rfl
  have hmatch : f (realPt σ) = p.chart (realPt σ) := by
    rw [hf,hscale,ht',hue,hx']
  have hF := N6_6.eqOn_of_signs (σ := σ) hσ hD.1.1 hp.2.2.2.2.1.1.1 hp.2.2.2.2.1.2
    (fun z hz h => N17_2Comp.pole_not_mem_half (h ▸ (dom_in hp).trans sdiff_subset hz))
    (T := c.trace) ?_ ?_ ?_ ?_ ?_ hmatch
  · exact ⟨a,ha,fun z hz => (hF hz).symm.trans (PocketExist.dilChart_of hz)⟩
  · intro z hz
    change f (realPt z) ∉ c.trace
    rw [hf]
    have hb : r.chart (realPt (a*z)) ∈ r.base := mem_image_of_mem _
      (N9_8.mem_physicalRay.2 (by rw [hrs,←hps]; change 0 < σ*(a*z); rw [mul_left_comm]; exact mul_pos ha hz))
    exact N6_6Compose.base_avoids hq hc.1 (hyc.2.2.2.1 q hq hqs)
      (pasted_local hq hy.1 hyc) hr hrs hb
  · intro z hz
    change f (realPt z) ∈ c.trace
    rw [hf]
    apply N6_6Compose.map_branch hq hc.1 (hyc.2.2.2.1 q hq hqs)
    apply N6_6Compose.opp_mem hr
    rw [hrs,←hps]
    change σ*(a*z) < 0
    rw [mul_left_comm]
    exact mul_neg_of_pos_of_neg ha hz
  · intro z hz
    exact disjoint_left.1 hp.2.2.2.2.2.2.1 (mem_image_of_mem _ (N9_8.mem_physicalRay.2 hz))
  · exact fun z hz => N6_6Compose.opp_mem hp hz
  · rw [hp.2.2.2.2.1.1.2.1]
    exact N9_8.run_mem_trace c _

end IGBlueprint.Lib.N5_3
