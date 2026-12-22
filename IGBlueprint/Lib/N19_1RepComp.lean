import IGBlueprint.Lib.N19_1RepDefs
import IGBlueprint.Lib.N17_1FinDom
import IGBlueprint.Lib.N17_3FinPath
import IGBlueprint.Lib.HydroTrack

/-!
# Node 19.1, repaired: the components cut out by the arc

In the coordinate `z ↦ -1/z - 1` the arc is a landed path `A`. The components of its complement are the domain `dom A`
over `-1` and the gaps between the escaping path of `A` and the positive ray (`comp_cases`). `At A z q`: the component
of `z` reaches the real point `q`; this is seen on a vertical segment (`at_iff`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N17_1Fin (land_of esc_good ray_finite gap_common frontier_unique gap_half)
open IGBlueprint.Lib.N17_3Fin (gap_ends front_order ray_order pos)

/-- The arc and the walls of the past. -/
structure Geo (A p : Curve) : Prop where
  land : landed A
  order : frontierOrder (escaping A) (alongRay .right) p

/-- The gaps of the past. -/
def gaps (A : Curve) : Set Chamber := {C | C.gap (escaping A) (alongRay .right)}

/-- The domain of the future. -/
def dom (A : Curve) : Region := onSphere (incident A (-1)).dom

variable {A p : Curve} {C : Chamber} {U : Region}

theorem trace_closed (A : Curve) : IsClosed A.trace := N9_8.isClosed_trace A

theorem half_diff (A : Curve) : half \ A.trace = pt '' (H \ A.finiteTrace) := by
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hn⟩; exact ⟨w, ⟨hw, hn⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hn⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, hn⟩

theorem open_off (A : Curve) : IsOpen (half \ A.trace) := hopen.sdiff (trace_closed A)

theorem comp_region (hU : IsComp (half \ A.trace) U) : IsRegion U := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨(open_off A).connectedComponentIn, isConnected_connectedComponentIn_iff.2 hz⟩

theorem comp_eq {U V : Region} (hU : IsComp (half \ A.trace) U) (hV : IsComp (half \ A.trace) V)
    (h : (U ∩ V).Nonempty) : U = V := by
  obtain ⟨z, hz, rfl⟩ := hU
  obtain ⟨y, hy, rfl⟩ := hV
  obtain ⟨x, hx, hx'⟩ := h
  exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm

/-- The finite points of the escaping path in the open half-plane are on the arc. -/
theorem esc_half (h : landed A) : H \ ((alongRay .right).finiteTrace ∪ (escaping A).finiteTrace) = H \ A.finiteTrace := by
  obtain ⟨y, hy, hf, hL⟩ := land_of h
  ext z
  refine ⟨fun hz => ⟨hz.1, fun hm => hz.2 (Or.inr ?_)⟩, fun hz => ⟨hz.1, ?_⟩⟩
  · show pt z ∈ (escaping A).trace
    rw [esc_trace hL]; exact Or.inl hm
  · have hi : (0 : ℝ) < z.im := hz.1
    rintro (h1 | h1)
    · rw [ray_finite] at h1
      obtain ⟨x, -, rfl⟩ := h1
      simp at hi
    · have h1 : pt z ∈ (escaping A).trace := h1
      rw [esc_trace hL] at h1
      rcases h1 with h1 | h1 | ⟨x, -, h1⟩
      · exact hz.2 h1
      · exact OnePoint.coe_ne_infty _ h1
      · rw [← OnePoint.coe_injective h1] at hi
        simp at hi

theorem gap_comp (h : landed A) (hC : C ∈ gaps A) : IsComp (half \ A.trace) C.U := by
  obtain ⟨V, ⟨z, hz, -, -, hV⟩, hU⟩ := hC.2.1
  have e := esc_half h
  refine ⟨pt z, ?_, ?_⟩
  · rw [half_diff, ← e]; exact mem_image_of_mem _ hz
  · rw [hU, hV, HydroTrack.pt_image_connectedComponentIn, half_diff, ← e]; rfl

theorem dom_comp (h : landed A) : IsComp (half \ A.trace) (dom A) := by
  obtain ⟨z, hz, he⟩ := (exists_inc h).spec.1.2.2.2.1
  refine ⟨pt z, by rw [half_diff]; exact mem_image_of_mem _ hz, ?_⟩
  rw [half_diff, ← HydroTrack.pt_image_connectedComponentIn, ← he]; rfl

theorem dom_mark (h : landed A) : realPt (-1) ∈ closure (dom A) :=
  N6_6Region.base_closure (exists_inc h).spec.1 (exists_inc h).spec.2.1

/-- A component reaches a neighbourhood of a free real point which it reaches. -/
theorem near_real (hU : IsComp (half \ A.trace) U) {x : ℝ} (hx : realPt x ∉ A.trace) (h : realPt x ∈ closure U) :
    ∃ N : Set Sph, IsOpen N ∧ realPt x ∈ N ∧ N ∩ half ⊆ U := by
  have hc := comp_closed hU
  exact N6_6Region.half_near (comp_region hU).1 hc.2 hx h (hc.1.trans sdiff_subset)

theorem near_real' (hU : IsComp (half \ A.trace) U) {x : ℝ} (hx : realPt x ∉ A.trace) (h : realPt x ∈ closure U) :
    x ∈ interior (realPt ⁻¹' closure U) := by
  obtain ⟨N, hN, hm, hs⟩ := near_real hU hx h
  refine mem_interior.2 ⟨realPt ⁻¹' N, fun u hu => ?_, hN.preimage N8_1Fin.continuous_realPt, hm⟩
  exact closure_mono hs (hN.inter_closure ⟨hu, N9_8.realPt_mem_closure_half u⟩)

/-- The domain of the future reaches all points between the end of the arc and its root. -/
theorem dom_real (h : landed A) {y : ℝ} (hy : A.finish = realPt y) {x : ℝ} (h1 : y < x) (h2 : x < 0) :
    realPt x ∈ closure (dom A) := by
  obtain ⟨y', hy', hf, hL⟩ := land_of h
  obtain rfl := N9_8.realPt_injective (hy.symm.trans hf)
  have hoff : ∀ u ∈ Ioo y 0, realPt u ∉ A.trace := fun u hu => hL.not_mem_trace hu.2 hu.1.ne'
  have hcl : IsClosed (realPt ⁻¹' closure (dom A)) := isClosed_closure.preimage N8_1Fin.continuous_realPt
  have hsub : Ioo y 0 ⊆ interior (realPt ⁻¹' closure (dom A)) := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_interior
      ⟨-1, ⟨hy', by norm_num⟩, near_real' (dom_comp h) (hoff (-1) ⟨hy', by norm_num⟩) (dom_mark h)⟩ ?_
    rintro u ⟨hu, hu'⟩
    exact near_real' (dom_comp h) (hoff u hu') (closure_minimal interior_subset hcl hu)
  exact (interior_subset (hsub ⟨h1, h2⟩) : x ∈ realPt ⁻¹' closure (dom A))

/-- **The components of the complement of the arc.** -/
theorem comp_cases (g : Geo A p) (hU : IsComp (half \ A.trace) U) : U = dom A ∨ ∃ C ∈ gaps A, C.U = U := by
  obtain ⟨y, hy, hf, hL⟩ := land_of g.land
  have e := esc_half g.land
  have e' : H \ (escaping A).finiteTrace = H \ A.finiteTrace := by
    ext z
    refine ⟨fun hz => ⟨hz.1, fun hm => hz.2 ?_⟩, fun hz => ⟨hz.1, fun hm => (e.symm.subset hz).2 (Or.inr hm)⟩⟩
    show pt z ∈ (escaping A).trace
    rw [esc_trace hL]; exact Or.inl hm
  obtain ⟨z, hz, hUz⟩ := id hU
  rw [half_diff] at hz
  obtain ⟨ζ, hζ, rfl⟩ := hz
  by_cases h1 : ζ ∈ InteractingSLE.leftSideOf (escaping A).finiteTrace
  · left
    obtain ⟨-, x, hx, hxL, hxc⟩ := h1
    have hyx : y < x := by
      by_contra hn
      exact hxL (show realPt x ∈ (escaping A).trace by
        rw [esc_trace hL]; exact Or.inr (Or.inr ⟨x, not_lt.1 hn, rfl⟩))
    have hxA : realPt x ∉ A.trace := hL.not_mem_trace hx hyx.ne'
    have hxU : realPt x ∈ closure U := by
      change (x : ℂ) ∈ closure (connectedComponentIn (H \ (escaping A).finiteTrace) ζ) at hxc
      rw [e'] at hxc
      rw [hUz, half_diff, ← HydroTrack.pt_image_connectedComponentIn]
      exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hxc)
    obtain ⟨N, hN, hm, hs⟩ := near_real (dom_comp g.land) hxA (dom_real g.land hf hyx hx)
    obtain ⟨w, hw, hwU⟩ := mem_closure_iff.1 hxU N hN hm
    exact comp_eq hU (dom_comp g.land) ⟨w, hwU, hs ⟨hw, ((comp_closed hU).1 hwU).1⟩⟩
  · right
    have h2 : connectedComponentIn (H \ ((alongRay .right).finiteTrace ∪ (escaping A).finiteTrace)) ζ ∈
        InteractingSLE.betweenComponents (alongRay .right).finiteTrace (escaping A).finiteTrace := by
      refine ⟨ζ, e.symm.subset hζ, ?_, h1, rfl⟩
      rintro ⟨-, x, hx, hxR, -⟩
      exact hxR (by rw [ray_finite]; exact ⟨x, hx.le, rfl⟩)
    obtain ⟨C, ⟨hC, hCU⟩, -⟩ := g.order.2.2.2.2.2.2.1 _ h2
    refine ⟨C, hC, ?_⟩
    rw [hCU, hUz, half_diff, ← HydroTrack.pt_image_connectedComponentIn, e]

/-- The points of a gap on its floor. -/
theorem ray_between (hC : C ∈ gaps A) {z : Sph} (hz : z ∈ (alongRay .right).trace) :
    z ∈ ((alongRay .right).between C.leave C.enter).trace ↔ pos C.leave ≤ pos z ∧ pos z ≤ pos C.enter := by
  obtain ⟨h1, h2, h3⟩ := gap_ends hC
  have hs := N7_3Fin.alongRay_simple .right
  have hf := N17_2Step.firstTime_spec hz
  rw [N15_1.trace_between_iff hC.2.2.2.1, ← ray_order h2 hz, ← ray_order hz h1]
  constructor
  · rintro ⟨s, ⟨h4, h5⟩, he⟩
    have hsI : s ∈ unitInterval := ⟨(N17_2Step.firstTime_spec h2).1.1.trans h4, h5.trans (N17_2Step.firstTime_spec h1).1.2⟩
    have : s = (alongRay .right).firstTime {z} := hs hsI hf.1 (he.trans hf.2.symm)
    exact ⟨⟨h2, hz, this ▸ h4⟩, hz, h1, this ▸ h5⟩
  · rintro ⟨h4, h5⟩
    exact ⟨_, ⟨h4.2.2, h5.2.2⟩, hf.2⟩

/-- **The free real points reached by a gap.** -/
theorem gap_reach (g : Geo A p) (hC : C ∈ gaps A) {q : ℝ} (hq : 0 < q) :
    (realPt q ∉ A.trace ∧ realPt q ∈ closure C.U) ↔ pos C.leave < pos (realPt q) ∧ pos (realPt q) < pos C.enter := by
  obtain ⟨y, hy, hf, hL⟩ := land_of g.land
  obtain ⟨h1, h2, h3⟩ := gap_ends hC
  have hqr : realPt q ∈ (alongRay .right).trace := ray_mem.2 hq.le
  have hqL : realPt q ∈ (escaping A).trace → realPt q ∈ A.trace := by
    rw [esc_trace hL]
    rintro (h | h | ⟨x, hx, h⟩)
    · exact h
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have := N9_8.realPt_injective h
      have hx : x ≤ y := hx
      linarith
  have hAL : A.trace ⊆ (escaping A).trace := by rw [esc_trace hL]; exact subset_union_left
  have hpos : ∀ z ∈ (alongRay .right).trace, pos z = pos (realPt q) → z = realPt q := fun z hz he => by
    have a1 := ((ray_order hz hqr).2 he.le).2.2
    have a2 := ((ray_order hqr hz).2 he.ge).2.2
    rw [← (N17_2Step.firstTime_spec hz).2, le_antisymm a1 a2, (N17_2Step.firstTime_spec hqr).2]
  have hfr : frontier C.U = _ ∪ _ := hC.2.2.2.2.1
  constructor
  · rintro ⟨hn, hcl⟩
    have h4 : realPt q ∈ frontier C.U := by
      rw [(comp_region (gap_comp g.land hC)).1.frontier_eq]
      exact ⟨hcl, fun h => (N4_5B.realPt_mem_frontier q).2 (gap_half hC h)⟩
    rw [hfr] at h4
    rcases h4 with h4 | h4
    · obtain ⟨s, -, hs⟩ := (N15_1.trace_between_iff hC.2.2.1 _).1 h4
      exact absurd (hqL (hs ▸ N9_8.run_mem_trace _ s)) hn
    · obtain ⟨h5, h6⟩ := (ray_between hC hqr).1 h4
      refine ⟨lt_of_le_of_ne h5 fun he => hn (hqL ?_), lt_of_le_of_ne h6 fun he => hn (hqL ?_)⟩
      · rw [← hpos _ h2 he]; exact hC.2.2.1.1
      · rw [← hpos _ h1 he.symm]; exact hC.2.2.1.2.1
  · rintro ⟨h5, h6⟩
    have h4 : realPt q ∈ frontier C.U := by
      rw [hfr]; exact Or.inr ((ray_between hC hqr).2 ⟨h5.le, h6.le⟩)
    refine ⟨fun hm => ?_, frontier_subset_closure h4⟩
    rcases gap_common hC g.order.1 g.order.2.1 g.order.2.2.2.2.1 hqr (hAL hm) h4 with h | h
    · rw [h] at h5; exact lt_irrefl _ h5
    · rw [h] at h6; exact lt_irrefl _ h6

/-- A gap does not reach the points between the end of the arc and its root. -/
theorem gap_far (g : Geo A p) (hC : C ∈ gaps A) {y : ℝ} (hy : A.finish = realPt y) {x : ℝ} (h1 : y < x) (h2 : x < 0) :
    realPt x ∉ closure C.U := by
  intro hcl
  obtain ⟨y', hy', hf, hL⟩ := land_of g.land
  obtain rfl := N9_8.realPt_injective (hy.symm.trans hf)
  have h4 : realPt x ∈ frontier C.U := by
    rw [(comp_region (gap_comp g.land hC)).1.frontier_eq]
    exact ⟨hcl, fun h => (N4_5B.realPt_mem_frontier x).2 (gap_half hC h)⟩
  rw [hC.2.2.2.2.1] at h4
  rcases h4 with h4 | h4
  · obtain ⟨s, -, hs⟩ := (N15_1.trace_between_iff hC.2.2.1 _).1 h4
    have h5 : realPt x ∈ (escaping A).trace := hs ▸ N9_8.run_mem_trace _ s
    rw [esc_trace hL] at h5
    rcases h5 with h | h | ⟨u, hu, h⟩
    · exact hL.not_mem_trace h2 h1.ne' h
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have := N9_8.realPt_injective h
      have hu : u ≤ y := hu
      linarith
  · obtain ⟨s, -, hs⟩ := (N15_1.trace_between_iff hC.2.2.2.1 _).1 h4
    have h5 : realPt x ∈ (alongRay .right).trace := hs ▸ N9_8.run_mem_trace _ s
    linarith [ray_mem.1 h5]

theorem gap_ne_dom (g : Geo A p) (hC : C ∈ gaps A) : C.U ≠ dom A := by
  obtain ⟨y, hy, hf, hL⟩ := land_of g.land
  intro h
  exact gap_far g hC hf hy (by norm_num) (h ▸ dom_mark g.land)

/-! ### Reaching a real point along a segment -/

/-- The point above `q` at height `t`. -/
def above (q t : ℝ) : Sph := pt ((q : ℂ) + t * Complex.I)

theorem above_zero (q : ℝ) : above q 0 = realPt q := by simp [above, realPt]

theorem cont_above (q : ℝ) : Continuous (above q) := OnePoint.continuous_coe.comp (by fun_prop)

theorem above_half {q t : ℝ} (ht : 0 < t) : above q t ∈ half := by
  refine ⟨_, ?_, rfl⟩
  show 0 < ((q : ℂ) + t * Complex.I).im
  simpa using ht

/-- The component of `z` reaches the real point `q`. -/
def At (A : Curve) (z : Sph) (q : ℝ) : Prop :=
  ∃ n : ℕ, (∀ t ∈ Icc (0 : ℝ) (1 / ((n : ℝ) + 1)), above q t ∉ A.trace) ∧
    above q (1 / ((n : ℝ) + 1)) ∈ connectedComponentIn (half \ A.trace) z

theorem at_iff {z : Sph} (hz : z ∈ half \ A.trace) (q : ℝ) :
    At A z q ↔ realPt q ∉ A.trace ∧ realPt q ∈ closure (connectedComponentIn (half \ A.trace) z) := by
  constructor
  · rintro ⟨n, h1, h2⟩
    set b : ℝ := 1 / ((n : ℝ) + 1) with hb
    have hb0 : 0 < b := by positivity
    refine ⟨by rw [← above_zero]; exact h1 0 ⟨le_rfl, hb0.le⟩, ?_⟩
    have h3 : above q '' Ioc 0 b ⊆ connectedComponentIn (half \ A.trace) z := by
      rw [connectedComponentIn_eq h2]
      refine (isPreconnected_Ioc.image _ (cont_above q).continuousOn).subset_connectedComponentIn
        ⟨b, ⟨hb0, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨above_half ht.1, h1 t ⟨ht.1.le, ht.2⟩⟩
    refine closure_mono h3 ?_
    have h4 := image_closure_subset_closure_image (s := Ioc 0 b) (cont_above q)
    rw [closure_Ioc hb0.ne] at h4
    exact above_zero q ▸ h4 ⟨0, ⟨le_rfl, hb0.le⟩, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨N, hN, hm, hs⟩ := near_real ⟨z, hz, rfl⟩ h1 h2
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), above q t ∈ N \ A.trace :=
      (cont_above q).continuousAt.eventually_mem ((hN.sdiff (trace_closed A)).mem_nhds (by
        rw [above_zero]; exact ⟨hm, h1⟩))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h3
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h4 : ∀ t ∈ Icc (0 : ℝ) (1 / ((n : ℝ) + 1)), above q t ∈ N \ A.trace := fun t ht => hb t (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hn)
    have h5 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨n, fun t ht => (h4 t ht).2, hs ⟨(h4 _ ⟨h5.le, le_rfl⟩).1, above_half h5⟩⟩

end IGBlueprint.Lib.N19_1Rep
