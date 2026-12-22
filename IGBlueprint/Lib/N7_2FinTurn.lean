import IGBlueprint.Lib.N7_2FinNrm
import IGBlueprint.Lib.N6_6Exchange
import IGBlueprint.Lib.DefectA03Arc

/-!
# Node 7.2: an avoided shore under the end exchange

If the shore pocket of `c` covers the shore `s`, the shore pocket of `changeEnds c` covers the shore
`s.opp`; its chart is `exchange ∘ f ∘ exchange`, with `f` the chart for `c`. So the side
derivatives at `x` and `-1/x` agree and the ratio of two marks is unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_6Pocket IGBlueprint.Lib.N6_6Exchange
open IGBlueprint.Lib.DefectA03 (stripChart_exchange bijOn_exchange exchange_realPt)

local notation "QH" => QuantumZipper.H

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem neg_inv_ray {s : Side} {x : ℝ} (hx : x ∈ s.ray) : -x⁻¹ ∈ s.opp.ray := by
  have h : 0 < s.sign * x := hx
  have hi := inv_pos.2 h
  show 0 < s.opp.sign * -x⁻¹
  cases s <;> simp only [Side.sign, Side.opp, mul_inv] at hi ⊢ <;> norm_num at hi ⊢ <;> exact hi

theorem neg_inv_inv (x : ℝ) : -(-x⁻¹)⁻¹ = x := by rw [inv_neg, inv_inv, neg_neg]

/-- **A chart into the half-plane, exchanged on both sides.** -/
theorem extended_exchange {f : SphereMap} {U : Region} (hU : U ⊆ half)
    (hV : IsRegion (exchange '' U)) (hf : Extended f half U) :
    Extended (exchange ∘ f) half (exchange '' U) := by
  obtain ⟨⟨hH, hUr, hbij, hcont, hdiff⟩, hc⟩ := hf
  have hc' : ContinuousOn (exchange ∘ f) (closure half) :=
    N17_2Rev.continuous_exchange.comp_continuousOn hc
  have hne0 : ∀ w ∈ QH, w ≠ 0 := by
    rintro w hw rfl
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw)
  have hval : ∀ w ∈ QH, f (pt w) = pt (localCoord f w) ∧ localCoord f w ∈ QH := by
    intro w hw
    have h1 := hU (hbij.mapsTo (N4_5.pt_mem_half hw))
    have h2 : f (pt w) ≠ pole := by
      obtain ⟨z, -, hz⟩ := h1
      rw [← hz]; exact OnePoint.coe_ne_infty z
    have h3 : f (pt w) = pt (localCoord f w) := (N4_5.pt_value' h2).symm
    exact ⟨h3, N4_5.mem_H_of_pt (h3 ▸ h1)⟩
  refine ⟨⟨hH, hV, ⟨fun z hz => mem_image_of_mem _ (hbij.mapsTo hz),
    N7_1C.exchange_injective.injOn.comp hbij.injOn hbij.mapsTo, ?_⟩, hc'.mono subset_closure,
    fun z hz _ => ?_⟩, hc'⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hu
    exact ⟨z, hz, rfl⟩
  · have hzH : z ∈ QH := N4_5.mem_H_of_pt hz
    have hnear : ∀ᶠ w in 𝓝 z, localCoord (exchange ∘ f) w = -(localCoord f w)⁻¹ := by
      filter_upwards [N4_5.isOpen_QH.mem_nhds hzH] with w hw
      show value (exchange (f (pt w))) = _
      rw [(hval w hw).1, N6_3.exchange_pt (hne0 _ (hval w hw).2)]
      rfl
    have hd := hdiff z hz (by rw [(hval z hzH).1]; exact OnePoint.coe_ne_infty _)
    exact (hd.inv (hne0 _ (hval z hzH).2)).neg.congr_of_eventuallyEq hnear

variable {c : Curve} {s : Side}

theorem neg_inv_sign (s : Side) : -(s.opp.sign)⁻¹ = s.sign := by
  cases s <;> norm_num [Side.sign, Side.opp]

theorem neg_inv_sign' (s : Side) : -(s.sign)⁻¹ = s.opp.sign := by
  cases s <;> norm_num [Side.sign, Side.opp]

/-- **The chart of the exchanged shore.** -/
theorem Nrm.turn_chart (h : Nrm c s) (hs : c.Simple) (hc : halfChord c) :
    N9_8.ispec (changeEnds c) s.opp.sign (pk (changeEnds c) s.opp) ∧
    EqOn (pk (changeEnds c) s.opp).chart (fun z => exchange ((pk c s).chart (exchange z)))
      (closure half) := by
  have hex : ∃ q, N9_8.ispec (changeEnds c) s.opp.sign q := by
    refine exists_ispec_changeEnds hs hc (sign_ne_zero _) ?_
    rw [neg_inv_sign]
    exact N6_6.not_mem_trace h.spec
  have hq : N9_8.ispec (changeEnds c) s.opp.sign (pk (changeEnds c) s.opp) :=
    N9_8.incident_spec hex
  refine ⟨hq, ?_⟩
  set q := pk (changeEnds c) s.opp
  set p := pk c s
  have hp : N9_8.ispec c s.sign p := h.spec
  have hps : p.side = s := h.side
  have hqs : q.side = s.opp :=
    N6_6.side_eq_of_sign (y := s.opp.sign) (N6_6.ispec_sign hq) (Shore.sign_mem s.opp)
  have hex' : exchange (realPt s.sign) = realPt s.opp.sign := by
    rw [exchange_realPt (sign_ne_zero _), neg_inv_sign']
  have hdom := flip_dom hp hq hex'
  have hpc := hp.1.2.2.2.2.1
  have hqc := hq.1.2.2.2.2.1
  have hU : onSphere p.dom ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩
    exact N4_5.pt_mem_half (N9_8.dom_subset hp.1 hz).1
  have hUq : ∀ u ∈ onSphere q.dom, u ≠ pole := fun u hu => by
    obtain ⟨z, -, rfl⟩ := hu; exact OnePoint.coe_ne_infty z
  have hpx := stripChart_exchange hpc
  have hg := extended_exchange hU (by rw [hdom]; exact N6_6Region.dom_region hq.1) hpx.1.1
  rw [hdom] at hg
  have hσ : s.opp.sign * s.opp.sign = 1 := sign_mul_self _
  have htr : ∀ z, exchange z ∈ (changeEnds c).trace ↔ z ∈ c.trace := fun z => by
    rw [trace_changeEnds]; exact flip_mem
  refine N6_6.eqOn_of_signs (σ := s.opp.sign) (T := (changeEnds c).trace) hσ hqc.1.1 hg
    (N7_1C.exchange_injective.injOn.comp hpx.2 (mapsTo_univ _ _)) hUq ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht hm
    rw [← hqs] at ht
    exact Set.disjoint_left.1 hq.1.2.2.2.2.2.2.1 ⟨realPt t, N9_8.mem_physicalRay.2 ht, rfl⟩ hm
  · intro t ht
    have hm : realPt t ∈ q.side.opp.physicalRay :=
      N9_8.mem_physicalRay.2 (by rw [N6_6.opp_sign, hqs]; linarith)
    have : q.chart (realPt t) ∈ bank q.chart q.side.opp := ⟨_, hm, rfl⟩
    rw [hq.1.2.2.2.2.2.2.2.1] at this
    exact N9_8.openTrace_part_subset _ _ _ this
  · intro t ht hm
    have ht' : t ∈ s.opp.ray := ht
    have h1 := neg_inv_ray ht'
    rw [opp_opp] at h1
    have h2 := (htr _).1 hm
    rw [exchange_realPt (ray_ne ht')] at h2
    exact Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1
      ⟨realPt (-t⁻¹), N9_8.mem_physicalRay.2 (by rw [hps]; exact h1), rfl⟩ h2
  · intro t ht
    have ht' : t ∈ s.ray := by
      show 0 < s.sign * t
      rw [N6_6.opp_sign] at ht; linarith
    have h1 := neg_inv_ray ht'
    refine (htr _).2 ?_
    rw [exchange_realPt (ray_ne ht')]
    have hm : realPt (-t⁻¹) ∈ p.side.opp.physicalRay :=
      N9_8.mem_physicalRay.2 (by rw [hps]; exact h1)
    have : p.chart (realPt (-t⁻¹)) ∈ bank p.chart p.side.opp := ⟨_, hm, rfl⟩
    rw [hp.1.2.2.2.2.2.2.2.1] at this
    exact N9_8.openTrace_part_subset _ _ _ this
  · refine (htr _).2 ?_
    rw [N7_1C.exchange_zero, hpc.1.2.2]
    exact N9_8.run_mem_trace c _
  · have h1 := hq.2.2.1
    rw [hqs] at h1
    rw [h1]
    show _ = exchange (p.chart (exchange (realPt s.opp.sign)))
    rw [exchange_realPt (sign_ne_zero _), neg_inv_sign]
    have h2 := hp.2.2.1
    rw [hps] at h2
    rw [h2, hex']

/-- **The exchanged shore.** -/
theorem Nrm.turn (h : Nrm c s) (hs : c.Simple) (hc : halfChord c) :
    Nrm (changeEnds c) s.opp ∧
      ∀ x ∈ s.ray, gS (changeEnds c) s.opp (-x⁻¹) = -(gS c s x)⁻¹ := by
  obtain ⟨hq, hE⟩ := h.turn_chart hs hc
  have key : ∀ x ∈ s.ray, (pk (changeEnds c) s.opp).chart (realPt (-(gS c s x)⁻¹)) =
      realPt (-x⁻¹) := by
    intro x hx
    obtain ⟨h1, h2⟩ := h.inv x hx
    rw [hE (N9_8.realPt_mem_closure_half _)]
    show exchange ((pk c s).chart (exchange (realPt (-(gS c s x)⁻¹)))) = _
    rw [exchange_realPt (neg_ne_zero.2 (inv_ne_zero (ray_ne h1))), neg_inv_inv, h2, exchange_realPt (ray_ne hx)]
  have key2 : ∀ x ∈ s.ray, gS (changeEnds c) s.opp (-x⁻¹) = -(gS c s x)⁻¹ := fun x hx =>
    N6_6.realInv_of_chart hq.1 (key x hx)
  have hback : ∀ x ∈ s.opp.ray, ∃ y ∈ s.ray, x = -y⁻¹ := fun x hx =>
    ⟨-x⁻¹, by have := neg_inv_ray hx; rwa [opp_opp] at this, (neg_inv_inv x).symm⟩
  have h0 : exchange (realPt 0) = pole := N7_1C.exchange_zero
  have h0' : exchange pole = realPt 0 := N7_1C.exchange_pole
  refine ⟨⟨hq, ?_, ?_, ?_, ?_⟩, key2⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hback x hx
    rw [key2 y hy]
    exact ⟨neg_inv_ray (h.inv y hy).1, key y hy⟩
  · intro x hx x' hx' hlt
    obtain ⟨y, hy, rfl⟩ := hback x hx
    obtain ⟨y', hy', rfl⟩ := hback x' hx'
    rw [key2 y hy, key2 y' hy']
    simp only [abs_neg, abs_inv] at hlt ⊢
    have p1 := abs_pos.2 (ray_ne hy)
    have p2 := abs_pos.2 (ray_ne hy')
    have p3 := abs_pos.2 (ray_ne (h.inv y hy).1)
    have p4 := abs_pos.2 (ray_ne (h.inv y' hy').1)
    rw [inv_lt_inv₀ p1 p2] at hlt
    rw [inv_lt_inv₀ p3 p4]
    exact h.mono y' hy' y hy hlt
  · rw [hE (N9_8.realPt_mem_closure_half _)]
    show exchange ((pk c s).chart (exchange (realPt 0))) = _
    rw [h0, h.exit, h0']
  · rw [hE (hmaps_pole)]
    show exchange ((pk c s).chart (exchange pole)) = _
    rw [h0', h.chart0, h0]
where
  hmaps_pole : pole ∈ closure half := by
    have := N17_2Raw.mapsTo_exchange (N9_8.realPt_mem_closure_half 0)
    rwa [show exchange (realPt 0) = pole from N7_1C.exchange_zero] at this

/-- **The ratio of two marks after the exchange.** -/
theorem Nrm.turn_ratio (h : Nrm c s) (hs : c.Simple) (hc : halfChord c) {x y : ℝ}
    (hx : x ∈ s.ray) (hy : y ∈ s.ray) :
    sideRatio (changeEnds c) (-y⁻¹) (-x⁻¹) = sideRatio c x y := by
  obtain ⟨h1, h2⟩ := h.turn hs hc
  have p3 := abs_pos.2 (ray_ne (h.inv x hx).1)
  have p4 := abs_pos.2 (ray_ne (h.inv y hy).1)
  rw [h1.rEq (neg_inv_ray hy) (neg_inv_ray hx), h.rEq hx hy, h2 x hx, h2 y hy]
  simp only [abs_neg, abs_inv]
  field_simp

/-- **The side derivative after the exchange.** -/
theorem Nrm.turn_d (h : Nrm c s) (hs : c.Simple) (hc : halfChord c) {x : ℝ} (hx : x ∈ s.ray) :
    sideD (changeEnds c) (-x⁻¹) = sideD c x := by
  obtain ⟨h1, h2⟩ := h.turn hs hc
  have hx0 := ray_ne hx
  have hy0 := ray_ne (h.inv x hx).1
  obtain ⟨d, hd, hD⟩ := h.hasDeriv hx
  have hE : gS (changeEnds c) s.opp =ᶠ[𝓝 (-x⁻¹)] fun u => -(gS c s (-u⁻¹))⁻¹ := by
    refine Filter.eventuallyEq_of_mem ((ray_open s.opp).mem_nhds (neg_inv_ray hx)) fun u hu => ?_
    have := neg_inv_ray hu
    rw [opp_opp] at this
    have := h2 _ this
    rwa [neg_inv_inv] at this
  have hD1 : HasDerivAt (fun u : ℝ => -u⁻¹) (x ^ 2) (-x⁻¹) := by
    have := (hasDerivAt_inv (neg_ne_zero.2 (inv_ne_zero hx0))).neg
    refine this.congr_deriv ?_
    field_simp
  have hD2 : HasDerivAt (fun u : ℝ => gS c s (-u⁻¹)) (d * x ^ 2) (-x⁻¹) := by
    have h3 : HasDerivAt (gS c s) d (-(-x⁻¹)⁻¹) := by rw [neg_inv_inv]; exact hD
    exact h3.comp (-x⁻¹) hD1
  have hD3 : HasDerivAt (fun u : ℝ => -(gS c s (-u⁻¹))⁻¹) (d * x ^ 2 / gS c s x ^ 2) (-x⁻¹) := by
    have := (hD2.inv (by rw [neg_inv_inv]; exact hy0)).neg
    refine this.congr_deriv ?_
    rw [neg_inv_inv]; ring
  rw [h1.dEq (neg_inv_ray hx), h.dEq hx, hE.deriv_eq, hD3.deriv, hD.deriv, h2 x hx]
  simp only [abs_neg, abs_inv]
  have p1 := abs_pos.2 hx0
  have p3 := abs_pos.2 hy0
  rw [← sq_abs x, ← sq_abs (gS c s x)]
  field_simp

end IGBlueprint.Lib.N7_2Fin
