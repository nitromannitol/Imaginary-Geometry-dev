import IGBlueprint.Lib.N5_3ExteriorChart
import IGBlueprint.Lib.N5_3GapLawMatch

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N4_2 N5_3LiftDivide

/-- The genuine base calibration fixes the composite exterior lift, with
no additional winding. -/
theorem exterior_lift {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p q r : Pocket} (hp : p.ofChord c) (hs : p.side ≠ side)
    (hq : q.ofChord y) (hqs : q.side = side.opp)
    (hr : r.ofChord (q.branch c)) (hrs : r.side = q.side)
    (he : onSphere p.dom = q.chart '' onSphere r.dom) :
    ∃ a : ℝ, 0 < a ∧ EqOn p.chart ((q.chart ∘ r.chart) ∘ dilation a) (closure half) ∧
      EqOn (localCoord p.chart) (fun z => nestedCoord q r ((a : ℂ)*z)) H ∧
      EqOn p.arg (fun z => nestedArg q r ((a : ℂ)*z)) H := by
  obtain ⟨a,ha,hchart⟩ := exterior_chart hc hy hcy hyc hp hs hq hqs hr hrs he
  have hps : p.side = q.side := by cases side <;> cases hp' : p.side <;> cases hq' : q.side <;> simp_all [Side.opp]
  have hm : MapsTo (fun z : ℂ => (a : ℂ)*z) H H := by
    intro z hz
    change 0 < ((a : ℂ)*z).im
    simpa [Complex.mul_im] using mul_pos ha hz
  have hCoord : EqOn (localCoord p.chart) (fun z => nestedCoord q r ((a : ℂ)*z)) H := by
    intro z hz
    have h := hchart (N1_1.pt_mem_cl hz.le)
    change p.chart (pt z) = q.chart (r.chart (pt ((a : ℂ)*z))) at h
    rw [←pocket_coord_pt hp hz,←pocket_coord_pt hr (hm hz),
      ←pocket_coord_pt hq ((N4_5J.pocket_facts hr).2.1 (hm hz))] at h
    exact OnePoint.coe_injective h
  refine ⟨a,ha,hchart,hCoord,?_⟩
  obtain ⟨hqd,hqm,hqi,_,hqa⟩ := N4_5J.pocket_facts hq
  obtain ⟨hrd,hrm,hri,_,hra⟩ := N4_5J.pocket_facts hr
  have hsc : Continuous (fun z : ℂ => (a : ℂ)*z) := continuous_const.mul continuous_id
  let j := fun z : ℂ => nestedArg q r ((a : ℂ)*z)
  have hjc : ContinuousOn j H := ((hqa.comp hrd.continuousOn hrm).add hra).comp hsc.continuousOn hm
  have hja : ∀ z ∈ H, ArgOf (j z) (deriv (localCoord p.chart) z) := by
    intro z hz
    have hda : HasDerivAt (fun z : ℂ => (a : ℂ)*z) (a : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (a : ℂ)
    have hdr := (hrd.differentiableAt (N1_1.isOpen_H.mem_nhds (hm hz))).hasDerivAt
    have hdq := (hqd.differentiableAt (N1_1.isOpen_H.mem_nhds (hrm (hm hz)))).hasDerivAt
    have he' := hCoord.deriv N1_1.isOpen_H hz
    rw [he']
    change ArgOf (j z) (deriv (localCoord q.chart ∘ (localCoord r.chart ∘ fun z => (a : ℂ)*z)) z)
    rw [(hdq.comp z (hdr.comp z hda)).deriv]
    have hA : ArgOf 0 (a : ℂ) := ⟨by exact_mod_cast ha.ne',by simp [abs_of_pos ha,cis]⟩
    have hR := hr.2.2.2.2.2.2.2.2.2.1.2 _ (hm hz)
    have hQ := hq.2.2.2.2.2.2.2.2.2.1.2 _ (hrm (hm hz))
    simpa [j,nestedArg] using N4_5X.argOf_mul hQ (N4_5X.argOf_mul hR hA)
  let x := p.side.sign
  have hx : x ∈ p.side.ray := by change 0 < p.side.sign*p.side.sign; rw [N6_6.sign_mul_self]; norm_num
  have hax : a*x ∈ r.side.ray := by
    rw [hrs,←hps]
    change 0 < p.side.sign*(a*x)
    rw [mul_left_comm,N6_6.sign_mul_self,mul_one]
    exact ha
  have ht : Tendsto (fun z : ℂ => (a : ℂ)*z) (𝓝[H] (x : ℂ)) (𝓝[H] ((a*x : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_mul] using (hsc.continuousAt : ContinuousAt _ (x : ℂ)).continuousWithinAt.tendsto_nhdsWithin hm
  have hRlim := (hr.2.2.2.2.2.2.2.2.2.2 _ hax).comp ht
  obtain ⟨hB,hB₀,hB₁,hBt,_⟩ := N6_6Branch.branch_geometry hq hyc.2.1 (hyc.2.2.2.1 q hq hqs)
  have hrcl := (pocket_coord_closed ⟨hB,hB₀,hB₁,hBt⟩ hr).1
  have haxcl : ((a*x : ℝ) : ℂ) ∈ closure H := by change _ ∈ closure {z : ℂ | 0 < z.im}; rw [Complex.closure_setOfPred_lt_im]; simp
  have hreal : localCoord r.chart ((a*x : ℝ) : ℂ) = (r.atReal (a*x) : ℂ) := by
    change value (r.chart (realPt (a*x))) = _
    rw [(N4_5ZE.base_pt hr hax).1]
    rfl
  have hrt : Tendsto (localCoord r.chart) (𝓝[H] ((a*x : ℝ) : ℂ)) (𝓝[H] (r.atReal (a*x) : ℂ)) := by
    rw [←hreal]
    exact ((hrcl _ haxcl).mono subset_closure).tendsto_nhdsWithin hrm
  have hqbase : r.atReal (a*x) ∈ q.side.ray := by rw [←hrs]; exact (N4_5ZE.base_pt hr hax).2
  have hQlim := (hq.2.2.2.2.2.2.2.2.2.2 _ hqbase).comp (hrt.comp ht)
  have hjlim : Tendsto j (𝓝[H] (x : ℂ)) (𝓝 0) := by simpa [j,nestedArg] using hQlim.add hRlim
  have hxcl : (x : ℂ) ∈ closure H := by change _ ∈ closure {z : ℂ | 0 < z.im}; rw [Complex.closure_setOfPred_lt_im]; simp
  exact arg_lifts_eq_of_boundary_limit InteractingSLE.convex_H.isPreconnected hp.2.2.2.2.2.2.2.2.2.1.1 hjc
    hp.2.2.2.2.2.2.2.2.2.1.2 hja hxcl (hp.2.2.2.2.2.2.2.2.2.2 _ hx) hjlim

end IGBlueprint.Lib.N5_3
