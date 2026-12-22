import IGBlueprint.Lib.N7_4TwoSideUp
import IGBlueprint.Lib.N7_4ZipConj

/-!
# Node 7.4: the backward pass for a profile with two walls

* `subset_dom_of_adjacent`: a connected set in the half-plane which misses a free chord and reaches
  its free ray lies in the free pocket.
* `opposite_pockets_separated`: chords drawn in opposite pockets of a middle curve are ordered.
* `stripChart_inverse_comp`, `composite_dom_subset`: the comparison chart between the pocket of
  `U_R` and the composed pocket of `U_L` and `U_R'`.
* `two_down_fiber`: both downward walks, read in the composed pocket, are upward walks around the
  reversed middle curve.
* `twoWall_orderB_of_up_exchange`: the two-wall backward pass of the exchange interface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### 1. The pocket of a free chord as a component -/

theorem realPt_not_mem_half (t : ℝ) : realPt t ∉ half := fun h => by
  have h1 : 0 < ((t : ℝ) : ℂ).im := N17_2Chart.mem_half.1 h
  simp at h1

theorem ray_not_opp {s : Side} {p : Sph} (h : p ∈ s.physicalRay) (h' : p ∈ s.opp.physicalRay) :
    False := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, e⟩ := h'
  have hxy := N4_5D.realPt_inj e
  subst hxy
  have hx' : 0 < s.sign * y := hx
  have hy' : 0 < s.opp.sign * y := hy
  cases s <;> simp [Side.sign, Side.opp] at hx' hy' <;> linarith

theorem ray_ne_ends {s : Side} {p : Sph} (h : p ∈ s.physicalRay) : p ≠ pt 0 ∧ p ≠ pole := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨fun e => ?_, fun e => OnePoint.coe_ne_infty _ e⟩
  have h0 : ((x : ℝ) : ℂ) = 0 := OnePoint.coe_injective e
  have hx0 : x = 0 := Complex.ofReal_eq_zero.1 h0
  have hx' : 0 < s.sign * x := hx
  rw [hx0, mul_zero] at hx'
  exact lt_irrefl _ hx'

theorem mem_closure_half_cases (s : Side) {p : Sph} (hp : p ∈ closure half) :
    p ∈ half ∨ p = pt 0 ∨ p = pole ∨ p ∈ s.physicalRay ∨ p ∈ s.opp.physicalRay := by
  by_cases hph : p ∈ half
  · exact Or.inl hph
  · rcases N17_2Far.frontier_half_cases (by rw [frontier_half_eq]; exact ⟨hp, hph⟩) with
      rfl | ⟨t, rfl⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · by_cases ht0 : t = 0
      · subst ht0
        exact Or.inr (Or.inl (show pt ((0 : ℝ) : ℂ) = pt 0 by simp))
      · rcases N4_5H.ray_cases s ht0 with ht | ht
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))

theorem mem_openTrace_of_ray {s d : Side} {c : Curve} (hc : FreeChord s c) {p : Sph}
    (hp : p ∈ c.trace) (hr : p ∈ d.physicalRay) : p ∈ c.openTrace := by
  rw [ZipConj.openTrace_of_simple hc.1]
  refine ⟨hp, ?_⟩
  rintro (h | h)
  · exact (ray_ne_ends hr).1 (h.trans hc.2.1.1)
  · exact (ray_ne_ends hr).2 (h.trans hc.2.1.2.1)

section Pocket
variable {s : Side} {C : Curve}

theorem isOpen_dom (hC : FreeChord s C) : IsOpen (onSphere (incident C s.sign).dom) :=
  (incident_stripChart_free hC.1 hC.2.1 hC.2.2).1.1.1.2.1.1

theorem isPreconnected_dom (hC : FreeChord s C) :
    IsPreconnected (onSphere (incident C s.sign).dom) :=
  (incident_stripChart_free hC.1 hC.2.1 hC.2.2).1.1.1.2.1.2.isPreconnected

theorem dom_disjoint_trace (hC : FreeChord s C) :
    Disjoint (onSphere (incident C s.sign).dom) C.trace := by
  obtain ⟨-, hq, -⟩ := incident_side_of_free hC.1 hC.2.1 hC.2.2
  refine disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩ h
  exact (N9_8.dom_subset hq hw).2 h

theorem base_mem_closure (hC : FreeChord s C) {p : Sph} (hp : p ∈ s.physicalRay) :
    p ∈ closure (onSphere (incident C s.sign).dom) := by
  rw [← incident_image_base hC.1 hC.2.1 hC.2.2] at hp
  obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hp
  exact ChartChoice.chart_mem_closure (incident_stripChart_free hC.1 hC.2.1 hC.2.2)
    (N9_8.realPt_mem_closure_half t)

theorem closure_dom_cases (hC : FreeChord s C) {p : Sph}
    (hp : p ∈ closure (onSphere (incident C s.sign).dom)) :
    p ∈ onSphere (incident C s.sign).dom ∨ p ∈ s.physicalRay ∨ p ∈ C.trace := by
  obtain ⟨-, hq, -, -, -, -, -, -, hbank⟩ := incident_side_of_free hC.1 hC.2.1 hC.2.2
  have hsc := incident_stripChart_free hC.1 hC.2.1 hC.2.2
  rw [← N6_6Branch.closed_image hq] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  rcases mem_closure_half_cases s hz with h | rfl | rfl | h | h
  · exact Or.inl (hsc.1.1.1.2.2.1.mapsTo h)
  · refine Or.inr (Or.inr ?_)
    rw [incident_chart_zero hC.1 hC.2.1 hC.2.2, ← hC.2.1.1]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · refine Or.inr (Or.inr ?_)
    rw [incident_chart_pole hC.1 hC.2.1 hC.2.2, ← hC.2.1.2.1]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · refine Or.inr (Or.inl ?_)
    rw [← incident_image_base hC.1 hC.2.1 hC.2.2]
    exact mem_image_of_mem _ h
  · exact Or.inr (Or.inr (N14_1.openTrace_subset_trace C (hbank ▸ mem_image_of_mem _ h)))

theorem pocket_absorbs (hC : FreeChord s C) {W : Set Sph} (hWc : IsPreconnected W)
    (hWh : W ⊆ half) (hWd : Disjoint W C.trace)
    (hm : (W ∩ onSphere (incident C s.sign).dom).Nonempty) :
    W ⊆ onSphere (incident C s.sign).dom := by
  have ho := isOpen_dom hC
  refine N14_1.subset_of_frontier hWc ho (fun x hx hfr => ?_) hm
  rcases closure_dom_cases hC hfr.1 with h | h | h
  · exact hfr.2 (ho.interior_eq.symm ▸ h)
  · obtain ⟨t, -, rfl⟩ := h
    exact realPt_not_mem_half t (hWh hx)
  · exact disjoint_left.1 hWd hx h

theorem near_ray (hC : FreeChord s C) {p : Sph} (hp : p ∈ s.physicalRay) :
    ∀ᶠ y in 𝓝 p, y ∈ half → y ∈ onSphere (incident C s.sign).dom := by
  have hpc := base_mem_closure hC hp
  obtain ⟨x, hx, rfl⟩ := hp
  have hnt : pt ((x : ℝ) : ℂ) ∉ C.trace := fun h => disjoint_left.1 hC.2.2 h hx
  have hcl : IsClosed C.trace := (N4_1.isCompact_trace C).isClosed
  have h1 : ∀ᶠ z in 𝓝 ((x : ℝ) : ℂ), pt z ∉ C.trace :=
    OnePoint.continuous_coe.continuousAt.eventually (hcl.isOpen_compl.mem_nhds hnt)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hnb : pt '' Metric.ball ((x : ℝ) : ℂ) ε ∈ 𝓝 (realPt x) :=
    (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds
      ⟨_, Metric.mem_ball_self hε, rfl⟩
  have hsub : pt '' (Metric.ball ((x : ℝ) : ℂ) ε ∩ QuantumZipper.H) ⊆
      onSphere (incident C s.sign).dom := by
    refine pocket_absorbs hC
      (((convex_ball _ _).inter InteractingSLE.convex_H).isPreconnected.image pt
        OnePoint.continuous_coe.continuousOn) ?_ (disjoint_left.2 ?_) ?_
    · rintro _ ⟨w, hw, rfl⟩; exact N17_2Chart.mem_half.2 hw.2
    · rintro _ ⟨w, hw, rfl⟩ h; exact hb w hw.1 h
    · obtain ⟨_, ⟨w, hw, rfl⟩, hd⟩ := mem_closure_iff_nhds.1 hpc _ hnb
      exact ⟨pt w, ⟨w, ⟨hw, N17_2Chart.mem_half.1 (incident_dom_subset hC hd)⟩, rfl⟩, hd⟩
  filter_upwards [hnb] with y hy hyh
  obtain ⟨w, hw, rfl⟩ := hy
  exact hsub ⟨w, ⟨hw, N17_2Chart.mem_half.1 hyh⟩, rfl⟩

/-- A connected set in the half-plane which misses `C` and reaches the free ray of `C` lies in the
free pocket. -/
theorem subset_dom_of_adjacent (hC : FreeChord s C) {W : Set Sph} (hWc : IsPreconnected W)
    (hWh : W ⊆ half) (hWd : Disjoint W C.trace) {p : Sph} (hp : p ∈ s.physicalRay)
    (hpc : p ∈ closure W) : W ⊆ onSphere (incident C s.sign).dom := by
  obtain ⟨y, hy, hyW⟩ :=
    ((mem_closure_iff_frequently.1 hpc).and_eventually (near_ray hC hp)).exists
  exact pocket_absorbs hC hWc hWh hWd ⟨y, hy, hyW (hWh hy)⟩

/-- A chord which avoids the bank ray stays free of it when it is drawn in the pocket. -/
theorem freeChord_pocket_opp (hC : FreeChord s C) {c : Curve} (hc : FreeChord s.opp c) :
    FreeChord s.opp (c.map (incident C s.sign).chart) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hsc := incident_stripChart_free hC.1 hC.2.1 hC.2.2
  have hqc := continuousOn_incident_free hC.1 hC.2.1 hC.2.2
  have h0 := incident_chart_zero hC.1 hC.2.1 hC.2.2
  have h1 := incident_chart_pole hC.1 hC.2.1 hC.2.2
  obtain ⟨hs, hst, hfn, -⟩ := map_ends_and_openTrace hK hc.2.1.2.2 hqc hsc.2 hc.1
  refine ⟨hs, ⟨hst.trans ((congrArg _ hc.2.1.1).trans h0),
    hfn.trans ((congrArg _ hc.2.1.2.1).trans h1),
    trace_map_subset hqc (mapsTo_incident_free hC) hc.2.1.2.2⟩, disjoint_left.2 fun x hx hxr => ?_⟩
  have hx' : realPt x ∈ (c.map (incident C s.sign).chart).trace := hx
  have hxo : realPt x ∈ s.opp.physicalRay := ⟨x, hxr, rfl⟩
  rw [N4_1.trace_map_compact hK hc.2.1.2.2 hqc] at hx'
  obtain ⟨z, hz, hze⟩ := hx'
  rcases mem_closure_half_cases s (hc.2.1.2.2 hz) with h | rfl | rfl | h | h
  · exact realPt_not_mem_half x (hze ▸ incident_dom_subset hC (hsc.1.1.1.2.2.1.mapsTo h))
  · exact (ray_ne_ends hxo).1 (hze.symm.trans h0)
  · exact (ray_ne_ends hxo).2 (hze.symm.trans h1)
  · refine ray_not_opp (p := realPt x) ?_ hxo
    rw [← hze, ← incident_image_base hC.1 hC.2.1 hC.2.2]
    exact mem_image_of_mem _ h
  · obtain ⟨t, ht, rfl⟩ := h
    exact disjoint_left.1 hc.2.2 hz ht

theorem freeChord_pocket_any (hC : FreeChord s C) {d : Side} {c : Curve} (hc : FreeChord d c) :
    FreeChord d (c.map (incident C s.sign).chart) := by
  cases s <;> cases d <;>
    first
      | exact freeChord_pocket hC hc
      | exact freeChord_pocket_opp hC hc

theorem trace_pocket_subset (hC : FreeChord s C) {c : Curve} (hc : c.trace ⊆ closure half) :
    (c.map (incident C s.sign).chart).trace ⊆ closure (onSphere (incident C s.sign).dom) := by
  rw [N4_1.trace_map_compact isClosed_closure.isCompact hc
    (continuousOn_incident_free hC.1 hC.2.1 hC.2.2)]
  rintro _ ⟨z, hz, rfl⟩
  exact ChartChoice.chart_mem_closure (incident_stripChart_free hC.1 hC.2.1 hC.2.2) (hc hz)

theorem pocket_openTrace_disjoint (hC : FreeChord s C) {c : Curve} (hc : FreeChord s.opp c) :
    Disjoint (c.map (incident C s.sign).chart).openTrace C.trace := by
  have hsc := incident_stripChart_free hC.1 hC.2.1 hC.2.2
  rw [(map_ends_and_openTrace isClosed_closure.isCompact hc.2.1.2.2
    (continuousOn_incident_free hC.1 hC.2.1 hC.2.2) hsc.2 hc.1).2.2.2, ZipConj.openTrace_of_simple hc.1]
  refine disjoint_left.2 ?_
  rintro _ ⟨z, ⟨hz, hne⟩, rfl⟩ hC'
  rcases mem_closure_half_cases s (hc.2.1.2.2 hz) with h | rfl | rfl | h | h
  · exact disjoint_left.1 (dom_disjoint_trace hC) (hsc.1.1.1.2.2.1.mapsTo h) hC'
  · exact hne (Or.inl hc.2.1.1.symm)
  · exact hne (Or.inr hc.2.1.2.1.symm)
  · have h1 : (incident C s.sign).chart z ∈ s.physicalRay := by
      rw [← incident_image_base hC.1 hC.2.1 hC.2.2]; exact mem_image_of_mem _ h
    obtain ⟨t, ht, hte⟩ := h1
    exact disjoint_left.1 hC.2.2 (show realPt t ∈ C.trace from hte ▸ hC') ht
  · obtain ⟨t, ht, rfl⟩ := h
    exact disjoint_left.1 hc.2.2 hz ht

/-- A simple chord inside the closed pocket which misses the open trace of `C` is drawn in the
pocket. -/
theorem exists_pocket_curve (hC : FreeChord s C) {R : Curve} (hRs : R.Simple) (hRh : halfChord R)
    (hsub : R.trace ⊆ closure (onSphere (incident C s.sign).dom))
    (hd : Disjoint R.trace C.openTrace) :
    ∃ c : Curve, FreeChord s.opp c ∧ c.map (incident C s.sign).chart = R := by
  obtain ⟨-, hq, -, -, -, -, -, -, hbank⟩ := incident_side_of_free hC.1 hC.2.1 hC.2.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqc := continuousOn_incident_free hC.1 hC.2.1 hC.2.2
  have hqi := (incident_stripChart_free hC.1 hC.2.1 hC.2.2).2
  have hK' := hK.image_of_continuousOn hqc
  have hc' := N14_1.continuousOn_inverseOn hK hqc hqi
  have hinv : ∀ z ∈ closure half,
      InverseOn (incident C s.sign).chart (closure half) ((incident C s.sign).chart z) = z :=
    fun z hz => N6_6Branch.inverse_at hq hz
  have hi' : InjOn (InverseOn (incident C s.sign).chart (closure half))
      ((incident C s.sign).chart '' closure half) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hinv a ha, hinv b hb] at h; rw [h]
  have hR' : R.trace ⊆ (incident C s.sign).chart '' closure half := by
    rw [N6_6Branch.closed_image hq]; exact hsub
  obtain ⟨hs, hst, hfn, -⟩ := map_ends_and_openTrace hK' hR' hc' hi' hRs
  have htr : (R.map (InverseOn (incident C s.sign).chart (closure half))).trace =
      InverseOn (incident C s.sign).chart (closure half) '' R.trace :=
    N4_1.trace_map_compact hK' hR' hc'
  have hmaps : MapsTo (InverseOn (incident C s.sign).chart (closure half))
      ((incident C s.sign).chart '' closure half) (closure half) := by
    rintro _ ⟨a, ha, rfl⟩; rw [hinv a ha]; exact ha
  have h0 : InverseOn (incident C s.sign).chart (closure half) (pt 0) = pt 0 := by
    have h := hinv (pt 0) N6_6.pt_zero_mem_closure_half
    rwa [incident_chart_zero hC.1 hC.2.1 hC.2.2] at h
  have h1 : InverseOn (incident C s.sign).chart (closure half) pole = pole := by
    have h := hinv pole N17_2Chart.pole_mem
    rwa [incident_chart_pole hC.1 hC.2.1 hC.2.2] at h
  refine ⟨_, ⟨hs, ⟨hst.trans ((congrArg _ hRh.1).trans h0),
    hfn.trans ((congrArg _ hRh.2.1).trans h1), ?_⟩, disjoint_left.2 fun x hx hxr => ?_⟩, ?_⟩
  · rw [htr]; rintro _ ⟨y, hy, rfl⟩; exact hmaps (hR' hy)
  · have hx' : realPt x ∈ (R.map (InverseOn (incident C s.sign).chart (closure half))).trace := hx
    rw [htr] at hx'
    obtain ⟨y, hy, hye⟩ := hx'
    obtain ⟨z, hz, rfl⟩ := hR' hy
    rw [hinv z hz] at hye
    refine disjoint_left.1 hd hy ?_
    rw [← hbank, hye]
    exact mem_image_of_mem _ ⟨x, hxr, rfl⟩
  · rw [N17_2Chart.map_map hK' hK hR' hc' hmaps hqc]
    refine (N17_2Chart.map_congr (g := id) hR' ?_).trans (N1_1.map_id R)
    rintro _ ⟨a, ha, rfl⟩
    show (incident C s.sign).chart (InverseOn (incident C s.sign).chart (closure half) _) = _
    rw [hinv a ha]; rfl

end Pocket

/-! ### 2. Opposite pockets -/

theorem pockets_disjoint {M : Curve} (hl : FreeChord .left M) (hr : FreeChord .right M) :
    Disjoint (onSphere (incident M Side.left.sign).dom)
      (onSphere (incident M Side.right.sign).dom) := by
  refine disjoint_left.2 fun p hpl hpr => ?_
  have hsub := pocket_absorbs hr (isPreconnected_dom hl) (incident_dom_subset hl)
    (dom_disjoint_trace hl) ⟨p, hpl, hpr⟩
  have hm : realPt (Side.left.sign * 1) ∈ Side.left.physicalRay :=
    ⟨_, sign_mul_mem_ray .left one_pos, rfl⟩
  rcases closure_dom_cases hr (closure_mono hsub (base_mem_closure hl hm)) with h | h | h
  · exact realPt_not_mem_half _ (incident_dom_subset hr h)
  · exact ray_not_opp (s := .left) hm h
  · exact disjoint_left.1 hl.2.2 h (sign_mul_mem_ray .left one_pos)

/-- Chords drawn in opposite pockets of a middle curve are ordered and have disjoint interiors. -/
theorem opposite_pockets_separated {M cL cR : Curve} (hl : FreeChord .left M)
    (hr : FreeChord .right M) (hcL : FreeChord .right cL) (hcR : FreeChord .left cR) :
    (cR.map (incident M Side.right.sign).chart).trace ⊆
      closure (onSphere (incident (cL.map (incident M Side.left.sign).chart) Side.right.sign).dom) ∧
    Disjoint (cL.map (incident M Side.left.sign).chart).openTrace
      (cR.map (incident M Side.right.sign).chart).openTrace := by
  have hL : FreeChord .right (cL.map (incident M Side.left.sign).chart) :=
    freeChord_pocket_any hl hcL
  have hR : FreeChord .left (cR.map (incident M Side.right.sign).chart) :=
    freeChord_pocket_any hr hcR
  have hLt := trace_pocket_subset hl hcL.2.1.2.2
  have hRt := trace_pocket_subset hr hcR.2.1.2.2
  have hdj := pockets_disjoint hl hr
  have hm : realPt (Side.right.sign * 1) ∈ Side.right.physicalRay :=
    ⟨_, sign_mul_mem_ray .right one_pos, rfl⟩
  have hsub := subset_dom_of_adjacent hL (isPreconnected_dom hr) (incident_dom_subset hr)
    (disjoint_left.2 fun x hx hxL =>
      disjoint_left.1 (hdj.closure_left (isOpen_dom hr)) (hLt hxL) hx) hm (base_mem_closure hr hm)
  refine ⟨hRt.trans (closure_mono hsub), disjoint_left.2 fun x hxL hxR => ?_⟩
  have hxM : x ∉ M.trace := disjoint_left.1 (pocket_openTrace_disjoint hl hcL) hxL
  have hxL' := N14_1.openTrace_subset_trace _ hxL
  have hxR' := N14_1.openTrace_subset_trace _ hxR
  rcases closure_dom_cases hl (hLt hxL') with h | h | h
  · rcases closure_dom_cases hr (hRt hxR') with h' | h' | h'
    · exact disjoint_left.1 hdj h h'
    · obtain ⟨t, ht, rfl⟩ := h'
      exact realPt_not_mem_half t (incident_dom_subset hl h)
    · exact hxM h'
  · obtain ⟨t, ht, rfl⟩ := h
    exact disjoint_left.1 hR.2.2 hxR' ht
  · exact hxM h

/-- The composed pocket of `U` and `W` lies in the pocket of the image of `W`. -/
theorem composite_dom_subset {U W : Curve} (hU : FreeChord .right U) (hW : FreeChord .left W) :
    (incident U Side.right.sign).chart '' onSphere (incident W Side.left.sign).dom ⊆
      onSphere (incident (W.map (incident U Side.right.sign).chart) Side.left.sign).dom := by
  have hX : FreeChord .left (W.map (incident U Side.right.sign).chart) :=
    freeChord_pocket_any hU hW
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hsc := incident_stripChart_free hU.1 hU.2.1 hU.2.2
  have hqc := continuousOn_incident_free hU.1 hU.2.1 hU.2.2
  have hbank : (incident U Side.right.sign).chart '' Side.left.physicalRay = U.openTrace :=
    (incident_side_of_free hU.1 hU.2.1 hU.2.2).2.2.2.2.2.2.2.2
  have hcW := hW.2.1.2.2
  have htr := N4_1.trace_map_compact hK hcW hqc
  have hDh := incident_dom_subset hW
  have hWc := (isPreconnected_dom hW).image _ (hqc.mono (hDh.trans subset_closure))
  have hWh : (incident U Side.right.sign).chart '' onSphere (incident W Side.left.sign).dom ⊆
      half := by
    rintro _ ⟨z, hz, rfl⟩
    exact incident_dom_subset hU (hsc.1.1.1.2.2.1.mapsTo (hDh hz))
  have hWd : Disjoint ((incident U Side.right.sign).chart ''
      onSphere (incident W Side.left.sign).dom)
      (W.map (incident U Side.right.sign).chart).trace := by
    rw [htr]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwe⟩
    have hwz := hsc.2 (hcW hw) (subset_closure (hDh hz)) hwe
    exact disjoint_left.1 (dom_disjoint_trace hW) hz (hwz ▸ hw)
  have hcl : ∀ p ∈ Side.left.physicalRay, (incident U Side.right.sign).chart p ∈
      closure ((incident U Side.right.sign).chart '' onSphere (incident W Side.left.sign).dom) := by
    intro p hp
    have hpc : p ∈ closure half := by
      obtain ⟨t, -, rfl⟩ := hp; exact N9_8.realPt_mem_closure_half t
    exact ((hqc p hpc).mono (hDh.trans subset_closure)).mem_closure_image (base_mem_closure hW hp)
  by_cases hfree : ∃ p ∈ Side.left.physicalRay, p ∈ U.trace
  · obtain ⟨p, hp, hpU⟩ := hfree
    have hpo := mem_openTrace_of_ray hU hpU hp
    rw [← hbank] at hpo
    obtain ⟨t, ht, rfl⟩ := hpo
    exact subset_dom_of_adjacent hX hWc hWh hWd hp (hcl t ht)
  · have hUl : FreeChord .left U := ⟨hU.1, hU.2.1, disjoint_left.2 fun x hx hxr =>
      hfree ⟨realPt x, ⟨x, hxr, rfl⟩, hx⟩⟩
    have hm : realPt (Side.left.sign * 1) ∈ Side.left.physicalRay :=
      ⟨_, sign_mul_mem_ray .left one_pos, rfl⟩
    have hdj := pockets_disjoint hUl hU
    have hsub := subset_dom_of_adjacent hX (isPreconnected_dom hUl) (incident_dom_subset hUl)
      (disjoint_left.2 fun x hx hxX => disjoint_left.1 (hdj.closure_right (isOpen_dom hUl)) hx
        (trace_pocket_subset hU hcW hxX)) hm (base_mem_closure hUl hm)
    have hy : (incident U Side.right.sign).chart (realPt (Side.left.sign * 1)) ∈ U.openTrace :=
      hbank ▸ mem_image_of_mem _ hm
    have hyc : (incident U Side.right.sign).chart (realPt (Side.left.sign * 1)) ∈
        closure (onSphere (incident U Side.left.sign).dom) := by
      have hb : (incident U Side.left.sign).chart '' Side.right.physicalRay = U.openTrace :=
        (incident_side_of_free hUl.1 hUl.2.1 hUl.2.2).2.2.2.2.2.2.2.2
      rw [← hb] at hy
      obtain ⟨_, ⟨t, -, rfl⟩, hte⟩ := hy
      rw [← hte]
      exact ChartChoice.chart_mem_closure (incident_stripChart_free hUl.1 hUl.2.1 hUl.2.2)
        (N9_8.realPt_mem_closure_half t)
    rcases closure_dom_cases hX (closure_mono hsub hyc) with h | h | h
    · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (hcl _ hm) _ (isOpen_dom hX) h
      exact pocket_absorbs hX hWc hWh hWd ⟨z, hz2, hz1⟩
    · exact subset_dom_of_adjacent hX hWc hWh hWd h (hcl _ hm)
    · rw [htr] at h
      obtain ⟨w, hw, hwe⟩ := h
      have hwz := hsc.2 (hcW hw) (N9_8.realPt_mem_closure_half _) hwe
      exact absurd (sign_mul_mem_ray .left one_pos)
        (disjoint_left.1 hW.2.2 (show realPt (Side.left.sign * 1) ∈ W.trace from hwz ▸ hw))

/-! ### 3. The comparison chart -/

theorem inverseOn_apply {q : SphereMap} {K : Set Sph} (hi : InjOn q K) {z : Sph} (hz : z ∈ K) :
    InverseOn q K (q z) = z := by
  have h : InverseOn q K (q z) ∈ K ∧ q (InverseOn q K (q z)) = q z :=
    Classical.epsilon_spec (p := fun x => x ∈ K ∧ q x = q z) ⟨z, hz, rfl⟩
  exact hi h.1 hz h.2

/-- Undoing one normalized strip chart after another one with a smaller image. -/
theorem stripChart_inverse_comp {q g : SphereMap} {U W : Region}
    (hq : StripChart q U (pt 0) pole) (hg : StripChart g W (pt 0) pole) (hWU : W ⊆ U) :
    StripChart (InverseOn q (closure half) ∘ g) (InverseOn q (closure half) '' W) (pt 0) pole ∧
      InverseOn q (closure half) '' W ⊆ half ∧
      EqOn (q ∘ InverseOn q (closure half) ∘ g) g (closure half) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqc : ContinuousOn q (closure half) := hq.1.1.2
  have hinv : ∀ z ∈ closure half, InverseOn q (closure half) (q z) = z :=
    fun z hz => inverseOn_apply hq.2 hz
  have hclU : closure U ⊆ q '' closure half := by
    refine closure_minimal ?_ (hK.image_of_continuousOn hqc).isClosed
    rw [← hq.1.1.1.2.2.1.image_eq]; exact image_mono subset_closure
  have hgm : MapsTo g (closure half) (q '' closure half) := fun z hz =>
    hclU (closure_mono hWU (ChartChoice.chart_mem_closure hg hz))
  have hic := N14_1.continuousOn_inverseOn hK hqc hq.2
  have hii : InjOn (InverseOn q (closure half)) (q '' closure half) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hinv a ha, hinv b hb] at h; rw [h]
  have hhalf : ∀ p ∈ U, InverseOn q (closure half) p ∈ half ∧
      q (InverseOn q (closure half) p) = p := fun p hp => by
    rw [← hq.1.1.1.2.2.1.image_eq] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    rw [hinv z (subset_closure hz)]; exact ⟨hz, rfl⟩
  have hD : InverseOn q (closure half) '' W ⊆ half := by
    rintro _ ⟨p, hp, rfl⟩; exact (hhalf p (hWU hp)).1
  have hpU : pole ∉ U := ChartChoice.pole_not_mem hq
  have hconf := N17_2Chart.conformal hpU hq
  have hiconf := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hconf
  have hopen : IsOpen (InverseOn q (closure half) '' W) := by
    have he : InverseOn q (closure half) '' W = half ∩ q ⁻¹' W := by
      ext z; constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨h1, h2⟩ := hhalf p (hWU hp)
        exact ⟨h1, by rw [mem_preimage, h2]; exact hp⟩
      · rintro ⟨h1, h2⟩
        exact ⟨q z, h2, hinv z (subset_closure h1)⟩
    rw [he]
    exact hq.1.1.1.2.2.2.1.isOpen_inter_preimage (OnePoint.isOpenMap_coe _ N1_1.isOpen_H)
      hg.1.1.1.2.1.1
  have hWK : W ⊆ q '' closure half := (hWU.trans subset_closure).trans hclU
  have hconn : IsConnected (InverseOn q (closure half) '' W) :=
    hg.1.1.1.2.1.2.image _ (hic.mono hWK)
  have hcont : ContinuousOn (InverseOn q (closure half) ∘ g) (closure half) :=
    hic.comp hg.1.1.2 hgm
  have hinj : InjOn (InverseOn q (closure half) ∘ g) (closure half) := fun a ha b hb h =>
    hg.2 ha hb (hii (hgm ha) (hgm hb) h)
  have hbij : BijOn (InverseOn q (closure half) ∘ g) half (InverseOn q (closure half) '' W) := by
    refine ⟨fun z hz => mem_image_of_mem _ (hg.1.1.1.2.2.1.mapsTo hz), hinj.mono subset_closure, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hg.1.1.1.2.2.1.surjOn hp
    exact ⟨z, hz, rfl⟩
  have hdiff : ∀ z : ℂ, pt z ∈ half → (InverseOn q (closure half) ∘ g) (pt z) ≠ pole →
      DifferentiableAt ℂ (localCoord (InverseOn q (closure half) ∘ g)) z := fun z hz _ => by
    have hgU : g (pt z) ∈ U := hWU (hg.1.1.1.2.2.1.mapsTo hz)
    have hgne : g (pt z) ≠ pole := fun h => hpU (h ▸ hgU)
    have hgd : DifferentiableAt ℂ (localCoord g) z := hg.1.1.1.2.2.2.2 z hz hgne
    have hUo : IsOpen {w : ℂ | pt w ∈ U} :=
      OnePoint.continuous_coe.isOpen_preimage _ hq.1.1.1.2.1.1
    have hmem : localCoord g z ∈ {w : ℂ | pt w ∈ U} := by
      show pt (value (g (pt z))) ∈ U
      rw [N17_2Chart.pt_value hgne]; exact hgU
    have hid : DifferentiableAt ℂ (Function.invFunOn (localCoord q) QuantumZipper.H)
        (localCoord g z) := (hiconf.1 _ hmem).differentiableAt (hUo.mem_nhds hmem)
    refine (hid.comp z hgd).congr_of_eventuallyEq ?_
    filter_upwards [N1_1.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz)] with w hw
    obtain ⟨h1, h2⟩ := hhalf _ (hWU (hg.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 hw)))
    obtain ⟨c, hc, hce⟩ := h1
    have e1 : localCoord g w = localCoord q c := by
      show value (g (pt w)) = value (q (pt c))
      rw [show pt c = InverseOn q (closure half) (g (pt w)) from hce, h2]
    show value (InverseOn q (closure half) (g (pt w))) =
      Function.invFunOn (localCoord q) QuantumZipper.H (localCoord g w)
    rw [e1, hconf.2.2.1.leftInvOn_invFunOn hc, ← hce]
    rfl
  refine ⟨⟨⟨⟨⟨hq.1.1.1.1, ⟨hopen, hconn⟩, hbij, hcont.mono subset_closure, hdiff⟩, hcont⟩, ?_, ?_⟩,
    hinj⟩, hD, fun z hz => ?_⟩
  · show InverseOn q (closure half) (g (pt 0)) = pt 0
    have h := hinv (pt 0) N6_6.pt_zero_mem_closure_half
    rw [hq.1.2.1] at h
    rw [hg.1.2.1]; exact h
  · show InverseOn q (closure half) (g pole) = pole
    have h := hinv pole N17_2Chart.pole_mem
    rw [hq.1.2.2] at h
    rw [hg.1.2.2]; exact h
  · obtain ⟨y, hy, hye⟩ := hgm hz
    show q (InverseOn q (closure half) (g z)) = g z
    rw [← hye, hinv y hy]

/-- Conjugation of a strip chart by `exchange`. -/
theorem stripChart_conj {f : SphereMap} {D : Region} {s : Side} (hf : StripChart f D (pt 0) pole)
    (hD : D ⊆ half) (hb : f '' s.physicalRay = s.physicalRay) :
    StripChart (exchange ∘ f ∘ exchange) (exchange '' D) (pt 0) pole ∧ exchange '' D ⊆ half ∧
      bank (exchange ∘ f ∘ exchange) s.opp = s.opp.physicalRay := by
  have hex : StripChart exchange half pole (pt 0) := stripChart_exchange
  have h1 := N17_2Comp.stripChart_comp (ChartChoice.pole_not_mem hf) hf hex Subset.rfl
  rw [hf.1.2.1, hf.1.2.2, hf.1.1.1.2.2.1.image_eq] at h1
  have h2 := N17_2Comp.stripChart_comp N17_2Comp.pole_not_mem_half hex h1 hD
  rw [hex.1.2.1, hex.1.2.2] at h2
  refine ⟨h2, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hex.1.1.1.2.2.1.mapsTo (hD hz)
  · have hso : s.opp.opp = s := by cases s <;> rfl
    show (exchange ∘ f ∘ exchange) '' s.opp.physicalRay = s.opp.physicalRay
    rw [image_comp, image_comp, exchange_physicalRay, hso, hb, exchange_physicalRay]

theorem map_conj_revEx {f : SphereMap} (hfc : ContinuousOn f (closure half))
    (hfm : MapsTo f (closure half) (closure half)) {c : Curve} (hc : c.trace ⊆ closure half) :
    (revEx c).map (exchange ∘ f ∘ exchange) = revEx (c.map f) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hexc : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hcr : c.rev.trace ⊆ closure half := by rw [N14_1.trace_rev_eq]; exact hc
  unfold revEx
  rw [N3_2.rev_map hK hc hfc, N17_2Chart.map_map hK hK hcr hfc hfm hexc,
    N17_2Chart.map_map hK hK hcr hexc N3_2.mapsTo_exchange
      (hexc.comp (hfc.comp hexc N3_2.mapsTo_exchange) (hfm.comp N3_2.mapsTo_exchange))]
  refine congrArg (Curve.map c.rev) (funext fun z => ?_)
  show exchange (f (exchange (exchange z))) = exchange (f z)
  rw [N3_2.exchange_exchange]

theorem revEx_map_conj {f : SphereMap} (hfc : ContinuousOn f (closure half))
    (hfm : MapsTo f (closure half) (closure half)) {c : Curve} (hc : c.trace ⊆ closure half) :
    revEx (c.map (exchange ∘ f ∘ exchange)) = (revEx c).map f := by
  have hcr : (revEx c).trace ⊆ closure half := by
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    unfold revEx
    exact trace_map_subset N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
      (by rw [N14_1.trace_rev_eq]; exact hc)
  have h := map_conj_revEx hfc hfm hcr
  rw [revEx_invol hc] at h
  rw [h]
  exact revEx_invol (trace_map_subset hfc hfm hcr)

/-! ### 4. Downward walks as transported upward walks -/

/-- A downward walk is the transport of an upward walk around the curve `N`, when `N` is the
reversed middle curve read through the chart `f`. -/
theorem downWalk_eq_map {k : ℝ} {s : Side} {u v : Wall} {U M N : Curve} {f : SphereMap}
    {D : Region} (hk : ordinary k) (h73 : N7_3At k) (hUp : UpProps s u U) (hv : v.valid)
    (hf : StripChart f D (pt 0) pole) (hD : D ⊆ half) (hb : f '' s.physicalRay = s.physicalRay)
    (hN : FreeChord s.opp N)
    (hNe : N.map (exchange ∘ f ∘ exchange) = revEx (pocketPullback s U M))
    (hwall : ∀ a : ℝ, 0 < a → FreeChord s.opp (N.map (exchange ∘ f ∘ exchange)) →
      EqOn ((exchange ∘ f ∘ exchange) ∘ (incident N s.opp.sign).chart)
        ((incident (N.map (exchange ∘ f ∘ exchange)) s.opp.sign).chart ∘ dilation a)
        (closure half) →
      v.inSide (incident N s.opp.sign) = ((physRemaining s u U).flip.inSide
        (incident (N.map (exchange ∘ f ∘ exchange)) s.opp.sign)).dil a⁻¹)
    {T : Curve → Curve}
    (hT : ∀ V', FreeChord s V' → downTransport s U (V'.map (exchange ∘ f ∘ exchange)) = T V') :
    downWalkCode k hk.1 s u M U = ((bufferedWalks k s.opp v N).map Prod.fst).map T ∧
      ∀ᵐ V' ∂(bufferedWalks k s.opp v N).map Prod.fst, FreeChord s V' := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hso : s.opp.opp = s := by cases s <;> rfl
  obtain ⟨hsc, hsub, hbk⟩ := stripChart_conj hf hD hb
  obtain ⟨h1, h2, h3, a, ha, hch⟩ := stripChart_incident_push_dil hsc hsub hbk hN.1 hN.2.1 hN.2.2
  have hN' : FreeChord s.opp (N.map (exchange ∘ f ∘ exchange)) := ⟨h1, h2, h3⟩
  have hpush := upWalk_push_stripChart_eq hk (Wall.valid_flip hUp.2.1.1) hv ha h73 hsc
    hN.1 hN.2.1 hN.2.2 h1 h2 h3 hch (hwall a ha hN' hch)
  have hX : ∀ᵐ V' ∂(bufferedWalks k s.opp v N).map Prod.fst, FreeChord s V' :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_freeChord s)).2
      ((bufferedWalks_upProps hk hv h73 hN).mono fun W h => by
        have h4 := h.1; rwa [hso] at h4)
  refine ⟨?_, hX⟩
  rw [hNe] at hpush hN'
  obtain ⟨hd, hr⟩ := downWalk_push hk h73 hUp hN'
  have hdp : Measurable fun V : Curve => downPullbackEx s U V :=
    measurable_curry_comp (f := downPullbackEx s) (measurable_downPullbackEx s)
      measurable_const measurable_id
  have hdt : Measurable fun V : Curve => downTransport s U V :=
    measurable_curry_comp (f := downTransport s) (measurable_downTransport s)
      measurable_const measurable_id
  have hfm : AEMeasurable (fun c : Curve => c.map (exchange ∘ f ∘ exchange))
      ((bufferedWalks k s.opp v N).map Prod.fst) :=
    N17_2Chart.aemeasurable_map hK hsc.1.1.2 (hX.mono fun _ h => h.2.1.2.2)
  calc downWalkCode k hk.1 s u M U
      = (downWalkCode k hk.1 s u M U).map (fun V => downTransport s U (downPullbackEx s U V)) :=
        ((Measure.map_congr (hr.mono fun V h => h.1)).trans Measure.map_id).symm
    _ = ((downWalkCode k hk.1 s u M U).map fun V => downPullbackEx s U V).map
          fun V => downTransport s U V := (Measure.map_map hdt hdp).symm
    _ = (((bufferedWalks k s.opp v N).map Prod.fst).map
          fun c => c.map (exchange ∘ f ∘ exchange)).map fun V => downTransport s U V := by
        rw [hd, ← hpush]
    _ = ((bufferedWalks k s.opp v N).map Prod.fst).map
          (fun V' => downTransport s U (V'.map (exchange ∘ f ∘ exchange))) :=
        AEMeasurable.map_map_of_aemeasurable hdt.aemeasurable hfm
    _ = ((bufferedWalks k s.opp v N).map Prod.fst).map T := Measure.map_congr (hX.mono hT)

/-! ### 5. The composed pocket of two upward walks -/

/-- Transport from the reversed composed pocket. -/
def downComposite (uu : Curve × Curve) (V' : Curve) : Curve :=
  (compositeTransport (uu, revEx V')).rev

/-- Reading in the reversed composed pocket. -/
def readBack (uu : Curve × Curve) (X : Curve) : Curve :=
  revEx (N3_2.readLeft (readRight uu, readRight (uu.1, X)))

theorem measurable_compositeTransport_right (uu : Curve × Curve) :
    Measurable fun c : Curve => compositeTransport (uu, c) :=
  measurable_pair_comp (F := compositeTransport) measurable_compositeTransport
    measurable_const measurable_id

theorem measurable_downComposite (uu : Curve × Curve) : Measurable (downComposite uu) :=
  N17_2Rev.continuous_rev.measurable.comp
    ((measurable_compositeTransport_right uu).comp measurable_revEx)

theorem measurable_readBack (uu : Curve × Curve) : Measurable (readBack uu) :=
  measurable_revEx.comp (measurable_pair_comp (F := N3_2.readLeft) N3_2.measurable_readLeft
    measurable_const (measurable_pair_comp (F := readRight) measurable_readRight
      measurable_const measurable_id))

section Composite
variable {uu : Curve × Curve}

theorem compositeTransport_free (hU : FreeChord .right uu.1) (hW : FreeChord .left (readRight uu))
    {d : Side} {c : Curve} (hc : FreeChord d c) :
    compositeTransport (uu, c) = (c.map (incident (readRight uu) Side.left.sign).chart).map
      (incident uu.1 Side.right.sign).chart := by
  have h1 : joinLeft (readRight uu, c) = c.map (incident (readRight uu) Side.left.sign).chart :=
    pocketTransport_eq (s := .right) hW.1 hW.2.1 hW.2.2 hc.2.1
  have h2 := pocketTransport_eq (s := .left) hU.1 hU.2.1 hU.2.2 (freeChord_pocket_any hW hc).2.1
  show N3_2.joinRight (uu.1, joinLeft (readRight uu, c)) = _
  rw [h1]; exact h2

theorem readBack_composite (hU : FreeChord .right uu.1) (hW : FreeChord .left (readRight uu))
    {d : Side} {c : Curve} (hc : FreeChord d c) :
    readBack uu (compositeTransport (uu, c)) = revEx c := by
  have hc₁ := freeChord_pocket_any hW hc
  have h1 : readRight (uu.1, compositeTransport (uu, c)) =
      c.map (incident (readRight uu) Side.left.sign).chart := by
    rw [compositeTransport_free hU hW hc]
    exact pocketPullback_map (s := .left) hU hc₁.1 hc₁.2.1
  have h2 : N3_2.readLeft (readRight uu, c.map (incident (readRight uu) Side.left.sign).chart) =
      c := pocketPullback_map (s := .right) hW hc.1 hc.2.1
  unfold readBack
  rw [h1, h2]

theorem downComposite_good (hU : FreeChord .right uu.1) (hW : FreeChord .left (readRight uu))
    {d : Side} {V' : Curve} (hV : FreeChord d V') :
    readBack uu (downComposite uu V').rev = V' ∧ (downComposite uu V').Simple ∧
      FreeChord d.opp (downComposite uu V').rev := by
  have hc := freeChord_revEx hV
  have hf : FreeChord d.opp (compositeTransport (uu, revEx V')) := by
    rw [compositeTransport_free hU hW hc]
    exact freeChord_pocket_any hU (freeChord_pocket_any hW hc)
  unfold downComposite
  rw [rev_rev_curve]
  exact ⟨(readBack_composite hU hW hc).trans (revEx_invol hV.2.1.2.2), simple_rev_curve hf.1, hf⟩

end Composite

set_option maxHeartbeats 1000000 in
/-- Both downward walks around `M`, drawn in the composed pocket, are transported upward walks
around the reversed curve. -/
theorem two_down_at {k : ℝ} {p : Profile} {uu : Curve × Curve} {c : Curve} (hk : ordinary k)
    (hp : p.valid) (he : p.endsOK) (hone : p.one = none) (h73 : N7_3At k)
    (hL : UpProps .left (p.wall .left) uu.1)
    (hj : N3_2.joinRight (uu.1, readRight uu) = uu.2)
    (hR : UpProps .right ((p.afterUp .left (incident uu.1 Side.right.sign)
      (physRemaining .left (p.wall .left) uu.1)).wall .right) (readRight uu))
    (hR0 : UpProps .right (p.wall .right) uu.2)
    (hcl : FreeChord .left c) (hcr : FreeChord .right c) :
    let p₁ := p.afterUp .left (incident uu.1 Side.right.sign)
      (physRemaining .left (p.wall .left) uu.1)
    let p₂ := p₁.afterUp .right (incident (readRight uu) Side.left.sign)
      (physRemaining .right (p₁.wall .right) (readRight uu))
    let M := compositeTransport (uu, c)
    let X := (bufferedWalks k .right (p₂.turned.wall .right) (revEx c)).map Prod.fst
    let Y := (bufferedWalks k .left (p₂.turned.wall .left) (revEx c)).map Prod.fst
    (downWalkCode k hk.1 .left (p.wall .left) M uu.1 = X.map (downComposite uu) ∧
      ∀ᵐ V' ∂X, FreeChord .left V') ∧
    (downWalkCode k hk.1 .right (p.wall .right) M uu.2 = Y.map (downComposite uu) ∧
      ∀ᵐ V' ∂Y, FreeChord .right V') := by
  intro p₁ p₂ M X Y
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨hl, hp₂v, -⟩ := twoSide_facts hp he hone hL hj hR
  have hr : p₂.wall .right = physRemaining .right (p₁.wall .right) (readRight uu) :=
    Profile.afterUp_wall_self p₁ .right _ _
  have hp₁w : p₁.wall .right = (p.wall .right).inSide (incident uu.1 Side.right.sign) :=
    (Profile.afterUp_wall_opp p .left _ _).trans (if_pos (show p.required .right from Or.inl hone))
  have hU : FreeChord .right uu.1 := hL.1
  have hW : FreeChord .left (readRight uu) := hR.1
  have hX₀ : FreeChord .left uu.2 := hR0.1
  have hU2 : (readRight uu).map (incident uu.1 Side.right.sign).chart = uu.2 :=
    (pocketTransport_eq (s := .left) hU.1 hU.2.1 hU.2.2 hW.2.1).symm.trans hj
  have hq₁ := continuousOn_incident_free hU.1 hU.2.1 hU.2.2
  have hq₂ := continuousOn_incident_free hW.1 hW.2.1 hW.2.2
  have hqU := continuousOn_incident_free hX₀.1 hX₀.2.1 hX₀.2.2
  have hm₂ := mapsTo_incident_free hW
  have hsc₁ := incident_stripChart_free hU.1 hU.2.1 hU.2.2
  have hsc₂ := incident_stripChart_free hW.1 hW.2.1 hW.2.2
  have hscU := incident_stripChart_free hX₀.1 hX₀.2.1 hX₀.2.2
  have hD₂ := incident_dom_subset hW
  have hMe : M = (c.map (incident (readRight uu) Side.left.sign).chart).map
      (incident uu.1 Side.right.sign).chart := compositeTransport_free hU hW hcl
  have hNl : FreeChord .left (revEx c) := freeChord_revEx hcr
  have hNr : FreeChord .right (revEx c) := freeChord_revEx hcl
  have hct := hcl.2.1.2.2
  constructor
  · -- the left walk, read through the second pocket
    have hc₁ := freeChord_pocket_any hW hcl
    have hread : pocketPullback .left uu.1 M =
        c.map (incident (readRight uu) Side.left.sign).chart := by
      rw [hMe]; exact pocketPullback_map (s := .left) hU hc₁.1 hc₁.2.1
    refine downWalk_eq_map (s := .left) hk h73 hL (hp₂v |> Profile.turned_valid |>.1 .right) hsc₂
      hD₂ (incident_image_base hW.1 hW.2.1 hW.2.2) hNr ?_ (fun a ha hN' hch => ?_) fun V' hV => ?_
    · rw [hread]; exact map_conj_revEx hq₂ hm₂ hct
    · have hw : p₂.turned.wall .right = ((physRemaining .left (p.wall .left) uu.1).inSide
          (incident (readRight uu) Side.left.sign)).flip := congrArg Wall.flip hl
      rw [hw]
      exact wall_inSide_flip_comp_dil (s := .left) ha hL.2.1.1 hW hN' hNr hch
    · have hrv := freeChord_revEx hV
      have e1 := revEx_map_conj hq₂ hm₂ hV.2.1.2.2
      have e2 : joinLeft (readRight uu, revEx V') =
          (revEx V').map (incident (readRight uu) Side.left.sign).chart :=
        pocketTransport_eq (s := .right) hW.1 hW.2.1 hW.2.2 hrv.2.1
      show (N3_2.joinRight (uu.1, revEx (V'.map _))).rev =
        (N3_2.joinRight (uu.1, joinLeft (readRight uu, revEx V'))).rev
      rw [e1, e2]
  · -- the right walk, read through the comparison chart
    have hg := N17_2Comp.stripChart_comp (ChartChoice.pole_not_mem hsc₁) hsc₁ hsc₂ hD₂
    rw [hsc₁.1.2.1, hsc₁.1.2.2] at hg
    have hsub := composite_dom_subset hU hW
    rw [hU2] at hsub
    obtain ⟨hψ, hψD, hψe⟩ := stripChart_inverse_comp hscU hg hsub
    have hψc := hψ.1.1.2
    have hψm : MapsTo (InverseOn (incident uu.2 Side.left.sign).chart (closure half) ∘
        (incident uu.1 Side.right.sign).chart ∘ (incident (readRight uu) Side.left.sign).chart)
        (closure half) (closure half) := fun z hz =>
      closure_mono hψD (ChartChoice.chart_mem_closure hψ hz)
    have hcomp : ∀ {d : Side} {e : Curve}, FreeChord d e →
        (e.map (InverseOn (incident uu.2 Side.left.sign).chart (closure half) ∘
          (incident uu.1 Side.right.sign).chart ∘
            (incident (readRight uu) Side.left.sign).chart)).map
              (incident uu.2 Side.left.sign).chart =
        (e.map (incident (readRight uu) Side.left.sign).chart).map
          (incident uu.1 Side.right.sign).chart := fun {d e} hc => by
      rw [N17_2Chart.map_map hK hK hc.2.1.2.2 hψc hψm hqU,
        N17_2Chart.map_map hK hK hc.2.1.2.2 hq₂ hm₂ hq₁]
      exact N17_2Chart.map_congr hc.2.1.2.2 hψe
    have hψh : ∀ {d : Side} {e : Curve}, FreeChord d e →
        (e.map (InverseOn (incident uu.2 Side.left.sign).chart (closure half) ∘
          (incident uu.1 Side.right.sign).chart ∘
            (incident (readRight uu) Side.left.sign).chart)).Simple ∧
        halfChord (e.map (InverseOn (incident uu.2 Side.left.sign).chart (closure half) ∘
          (incident uu.1 Side.right.sign).chart ∘
            (incident (readRight uu) Side.left.sign).chart)) := fun {d e} hc => by
      obtain ⟨h1, h2, h3, -⟩ := map_ends_and_openTrace hK hc.2.1.2.2 hψc hψ.2 hc.1
      exact ⟨h1, h2.trans ((congrArg _ hc.2.1.1).trans hψ.1.2.1),
        h3.trans ((congrArg _ hc.2.1.2.1).trans hψ.1.2.2),
        trace_map_subset hψc hψm hc.2.1.2.2⟩
    have hbank : (InverseOn (incident uu.2 Side.left.sign).chart (closure half) ∘
        (incident uu.1 Side.right.sign).chart ∘ (incident (readRight uu) Side.left.sign).chart) ''
          Side.right.physicalRay = Side.right.physicalRay := by
      have b₂ : (incident (readRight uu) Side.left.sign).chart '' Side.right.physicalRay =
          (readRight uu).openTrace :=
        (incident_side_of_free hW.1 hW.2.1 hW.2.2).2.2.2.2.2.2.2.2
      have bU : (incident uu.2 Side.left.sign).chart '' Side.right.physicalRay =
          uu.2.openTrace :=
        (incident_side_of_free hX₀.1 hX₀.2.1 hX₀.2.2).2.2.2.2.2.2.2.2
      have ho := (map_ends_and_openTrace hK hW.2.1.2.2 hq₁ hsc₁.2 hW.1).2.2.2
      rw [hU2] at ho
      rw [image_comp, image_comp, b₂, ← ho, ← bU, ← image_comp]
      refine (image_congr fun z hz => ?_).trans (image_id _)
      obtain ⟨t, -, rfl⟩ := hz
      exact inverseOn_apply hscU.2 (N9_8.realPt_mem_closure_half t)
    have hread : pocketPullback .right uu.2 M =
        c.map (InverseOn (incident uu.2 Side.left.sign).chart (closure half) ∘
          (incident uu.1 Side.right.sign).chart ∘
            (incident (readRight uu) Side.left.sign).chart) := by
      rw [hMe, ← hcomp hcl]
      exact pocketPullback_map (s := .right) hX₀ (hψh hcl).1 (hψh hcl).2
    refine downWalk_eq_map (s := .right) hk h73 hR0 ((Profile.turned_valid hp₂v).1 .left) hψ hψD
      hbank hNl ?_ (fun a ha hN' hch => ?_) fun V' hV => ?_
    · rw [hread]; exact map_conj_revEx hψc hψm hct
    · have hw : p₂.turned.wall .left = (physRemaining .right ((p.wall .right).inSide
          (incident uu.1 Side.right.sign)) (readRight uu)).flip := by
        rw [← hp₁w]; exact congrArg Wall.flip hr
      have hd₁ := hR.2.1
      have h := physRemaining_inSide_pullback (s := .right) (u := p.wall .right) (U₁ := uu.1)
        (U' := readRight uu) ha (hp.1 .right) hU hW (by rw [hU2]; exact hX₀)
        (hp₁w ▸ hR.2.1) (by rw [hU2]; exact hR0.2.1) hNl hN' (by rw [hU2]; exact hch)
      rw [hU2] at h
      rw [hw]; exact h
    · have hrv := freeChord_revEx hV
      have e1 := revEx_map_conj hψc hψm hV.2.1.2.2
      have e2 := pocketTransport_eq (s := .right) hX₀.1 hX₀.2.1 hX₀.2.2 (hψh hrv).2
      have e3 := compositeTransport_free hU hW hrv
      show (pocketTransport .right uu.2 (revEx (V'.map _))).rev =
        (compositeTransport (uu, revEx V')).rev
      rw [e1, e3]
      exact congrArg Curve.rev (e2.trans (hcomp hrv))

set_option maxHeartbeats 1000000 in
/-- The fibre of the backward pass over both upward walks. -/
theorem two_down_fiber {k : ℝ} {p : Profile} {uu : Curve × Curve} (hk : ordinary k)
    (hp : p.valid) (he : p.endsOK) (hone : p.one = none) (h72 : N7_2At k) (h73 : N7_3At k)
    (hL : UpProps .left (p.wall .left) uu.1)
    (hj : N3_2.joinRight (uu.1, readRight uu) = uu.2)
    (hR : UpProps .right ((p.afterUp .left (incident uu.1 Side.right.sign)
      (physRemaining .left (p.wall .left) uu.1)).wall .right) (readRight uu))
    (hR0 : UpProps .right (p.wall .right) uu.2)
    {κD : Kernel Curve (Curve × Curve)} [IsMarkovKernel κD]
    (hκD : ∀ M, κD M = (downWalkCode k hk.1 .left (p.wall .left) M uu.1).prod
      (downWalkCode k hk.1 .right (p.wall .right) M uu.2)) {ν : Measure Curve} :
    let p₁ := p.afterUp .left (incident uu.1 Side.right.sign)
      (physRemaining .left (p.wall .left) uu.1)
    let p₂ := p₁.afterUp .right (incident (readRight uu) Side.left.sign)
      (physRemaining .right (p₁.wall .right) (readRight uu))
    ν = inChart ((incident uu.1 Side.right.sign).chart ∘
      (incident (readRight uu) Side.left.sign).chart) (p₂.ordinaryLaw k) →
    let K' := (ν ⊗ₘ κD).map fun z =>
      (readBack uu z.1, (readBack uu z.2.1.rev, readBack uu z.2.2.rev))
    IsProbabilityMeasure K' ∧
    K'.map Prod.fst = p₂.turned.ordinaryLaw k ∧
    Given K' Prod.fst Prod.snd (fun M' =>
      ((bufferedWalks k .right (p₂.turned.wall .right) M').map Prod.fst).prod
        ((bufferedWalks k .left (p₂.turned.wall .left) M').map Prod.fst)) ∧
    ∀ᵐ z ∂(ν ⊗ₘ κD), compositeTransport (uu, revEx (readBack uu z.1)) = z.1 ∧
      (downComposite uu (readBack uu z.2.1.rev) = z.2.1 ∧ z.2.1.Simple ∧
        FreeChord .right z.2.1.rev) ∧
      (downComposite uu (readBack uu z.2.2.rev) = z.2.2 ∧ z.2.2.Simple ∧
        FreeChord .left z.2.2.rev) := by
  intro p₁ p₂ hν K'
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨-, hp₂v, hp₂one, hp₂e, hall, -⟩ := twoSide_facts hp he hone hL hj hR
  have hU : FreeChord .right uu.1 := hL.1
  have hW : FreeChord .left (readRight uu) := hR.1
  have hq₁ := continuousOn_incident_free hU.1 hU.2.1 hU.2.2
  have hq₂ := continuousOn_incident_free hW.1 hW.2.1 hW.2.2
  have hm₂ := mapsTo_incident_free hW
  have hte : p₂.turned.endsOK :=
    (Profile.turned_endsOK_of_nonpos hp₂v hp₂e fun s _ x hx => (hall s).2.2 x hx).1
  have htv : p₂.turned.valid := Profile.turned_valid hp₂v
  have hsamp : Sampler sampleStage := (h73 .left (p.wall .left) (hp.1 .left)).1
  obtain ⟨-, -, -, hprob, hmid⟩ := ordinaryLaw_of_n7_2 hp₂e (h72 p₂ hp₂v)
  haveI := hprob
  have hc : ∀ᵐ c ∂p₂.ordinaryLaw k, FreeChord .left c ∧ FreeChord .right c :=
    hmid.mono fun c h => ⟨freeChord_of_middle h (show p₂.required .left from Or.inl hp₂one),
      freeChord_of_middle h (show p₂.required .right from Or.inl hp₂one)⟩
  have hν' : ν = (p₂.ordinaryLaw k).map fun c => compositeTransport (uu, c) := by
    rw [hν]
    refine Measure.map_congr (hc.mono fun c h => ?_)
    show c.map _ = compositeTransport (uu, c)
    rw [compositeTransport_free hU hW h.1, N17_2Chart.map_map hK hK h.1.2.1.2.2 hq₂ hm₂ hq₁]
  have hctm := measurable_compositeTransport_right uu
  have hrb := measurable_readBack uu
  have hdc := measurable_downComposite uu
  have hrbr : Measurable fun V : Curve => readBack uu V.rev :=
    hrb.comp N17_2Rev.continuous_rev.measurable
  haveI : IsProbabilityMeasure ν := by
    rw [hν']; exact (Measure.isProbabilityMeasure_map_iff hctm.aemeasurable).2 inferInstance
  -- the good curves
  have hrt : Measurable fun M : Curve => compositeTransport (uu, revEx (readBack uu M)) :=
    hctm.comp (measurable_revEx.comp hrb)
  have hMgood : ∀ᵐ M ∂ν, (FreeChord .right (readBack uu M) ∧ FreeChord .left (readBack uu M)) ∧
      compositeTransport (uu, revEx (readBack uu M)) = M := by
    have hset : MeasurableSet {M : Curve |
        (FreeChord .right (readBack uu M) ∧ FreeChord .left (readBack uu M)) ∧
        compositeTransport (uu, revEx (readBack uu M)) = M} :=
      ((hrb (measurableSet_freeChord .right)).inter (hrb (measurableSet_freeChord .left))).inter
        (measurableSet_eq_fun hrt measurable_id)
    rw [hν']
    refine (ae_map_iff hctm.aemeasurable hset).2 (hc.mono fun c h => ?_)
    rw [readBack_composite hU hW h.1, revEx_invol h.1.2.1.2.2]
    exact ⟨⟨freeChord_revEx h.1, freeChord_revEx h.2⟩, rfl⟩
  have hrtV : Measurable fun V : Curve => downComposite uu (readBack uu V.rev) := hdc.comp hrbr
  have hgV : ∀ d : Side, MeasurableSet {V : Curve |
      downComposite uu (readBack uu V.rev) = V ∧ V.Simple ∧ FreeChord d V.rev} := fun d =>
    (measurableSet_eq_fun hrtV measurable_id).inter (N4_5I.measurableSet_simple.inter
      (N17_2Rev.continuous_rev.measurable (measurableSet_freeChord d)))
  have hdown : ∀ᵐ M ∂ν,
      (κD M).map (fun vv => (readBack uu vv.1.rev, readBack uu vv.2.rev)) =
        ((bufferedWalks k .right (p₂.turned.wall .right) (readBack uu M)).map Prod.fst).prod
          ((bufferedWalks k .left (p₂.turned.wall .left) (readBack uu M)).map Prod.fst) ∧
      ∀ᵐ vv ∂κD M, (downComposite uu (readBack uu vv.1.rev) = vv.1 ∧ vv.1.Simple ∧
          FreeChord .right vv.1.rev) ∧
        (downComposite uu (readBack uu vv.2.rev) = vv.2 ∧ vv.2.Simple ∧
          FreeChord .left vv.2.rev) := by
    filter_upwards [hMgood] with M hM
    have hN := hM.1
    have hcl : FreeChord .left (revEx (readBack uu M)) := freeChord_revEx hN.1
    have hcr : FreeChord .right (revEx (readBack uu M)) := freeChord_revEx hN.2
    obtain ⟨⟨e1, a1⟩, e2, a2⟩ := two_down_at hk hp he hone h73 hL hj hR hR0 hcl hcr
    rw [hM.2, revEx_invol hN.1.2.1.2.2] at e1 e2
    rw [revEx_invol hN.1.2.1.2.2] at a1 a2
    haveI : IsProbabilityMeasure ((bufferedWalks k .right (p₂.turned.wall .right)
        (readBack uu M)).map Prod.fst) := by
      rw [← upWalkCode_eq hk (htv.1 .right) h73 hN.1.1 hN.1.2.1 hN.1.2.2]
      exact isProbabilityMeasure_upWalkCode hk.1 .right hsamp _
    haveI : IsProbabilityMeasure ((bufferedWalks k .left (p₂.turned.wall .left)
        (readBack uu M)).map Prod.fst) := by
      rw [← upWalkCode_eq hk (htv.1 .left) h73 hN.2.1 hN.2.2.1 hN.2.2.2]
      exact isProbabilityMeasure_upWalkCode hk.1 .left hsamp _
    haveI := isProbabilityMeasure_downWalkCode hk.1 .left hsamp (p.wall .left) M uu.1
    haveI := isProbabilityMeasure_downWalkCode hk.1 .right hsamp (p.wall .right) M uu.2
    have b1 : (downWalkCode k hk.1 .left (p.wall .left) M uu.1).map
        (fun V => readBack uu V.rev) = (bufferedWalks k .right (p₂.turned.wall .right)
          (readBack uu M)).map Prod.fst := by
      rw [e1, Measure.map_map hrbr hdc]
      exact (Measure.map_congr (a1.mono fun V h => (downComposite_good hU hW h).1)).trans
        Measure.map_id
    have b2 : (downWalkCode k hk.1 .right (p.wall .right) M uu.2).map
        (fun V => readBack uu V.rev) = (bufferedWalks k .left (p₂.turned.wall .left)
          (readBack uu M)).map Prod.fst := by
      rw [e2, Measure.map_map hrbr hdc]
      exact (Measure.map_congr (a2.mono fun V h => (downComposite_good hU hW h).1)).trans
        Measure.map_id
    have g1 : ∀ᵐ V ∂downWalkCode k hk.1 .left (p.wall .left) M uu.1,
        downComposite uu (readBack uu V.rev) = V ∧ V.Simple ∧ FreeChord .right V.rev := by
      rw [e1]
      refine (ae_map_iff hdc.aemeasurable (hgV .right)).2 (a1.mono fun V h => ?_)
      obtain ⟨h1, h2, h3⟩ := downComposite_good hU hW h
      exact ⟨by rw [h1], h2, h3⟩
    have g2 : ∀ᵐ V ∂downWalkCode k hk.1 .right (p.wall .right) M uu.2,
        downComposite uu (readBack uu V.rev) = V ∧ V.Simple ∧ FreeChord .left V.rev := by
      rw [e2]
      refine (ae_map_iff hdc.aemeasurable (hgV .left)).2 (a2.mono fun V h => ?_)
      obtain ⟨h1, h2, h3⟩ := downComposite_good hU hW h
      exact ⟨by rw [h1], h2, h3⟩
    rw [hκD M]
    refine ⟨?_, ?_⟩
    · rw [← b1, ← b2]
      exact (Measure.map_prod_map _ _ hrbr hrbr).symm
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae g1,
        Measure.quasiMeasurePreserving_snd.ae g2] with vv h1 h2
      exact ⟨h1, h2⟩
  have hΨ : Measurable fun vv : Curve × Curve => (readBack uu vv.1.rev, readBack uu vv.2.rev) :=
    (hrbr.comp measurable_fst).prodMk (hrbr.comp measurable_snd)
  have hR3 : Measurable fun z : Curve × (Curve × Curve) =>
      (readBack uu z.1, (readBack uu z.2.1.rev, readBack uu z.2.2.rev)) :=
    (hrb.comp measurable_fst).prodMk (hΨ.comp measurable_snd)
  have hfst : (ν ⊗ₘ κD).map Prod.fst = ν := Measure.fst_compProd ν κD
  have hK'ν : K'.map Prod.fst = ν.map (readBack uu) := by
    have h1 : K'.map Prod.fst = (ν ⊗ₘ κD).map (readBack uu ∘ Prod.fst) :=
      Measure.map_map measurable_fst hR3
    rw [h1, ← Measure.map_map hrb measurable_fst, hfst]
  -- a Borel version of the forward kernel
  let k₁ : Kernel Curve Curve :=
    ⟨fun M' => upWalkCode k hk.1 .right (p₂.turned.wall .right, M'),
      (measurable_upWalkCode hk.1 .right hsamp).comp measurable_prodMk_left⟩
  let k₂ : Kernel Curve Curve :=
    ⟨fun M' => upWalkCode k hk.1 .left (p₂.turned.wall .left, M'),
      (measurable_upWalkCode hk.1 .left hsamp).comp measurable_prodMk_left⟩
  haveI : IsMarkovKernel k₁ := ⟨fun _ => isProbabilityMeasure_upWalkCode hk.1 .right hsamp _⟩
  haveI : IsMarkovKernel k₂ := ⟨fun _ => isProbabilityMeasure_upWalkCode hk.1 .left hsamp _⟩
  have hcode : ∀ M' : Curve, FreeChord .right M' → FreeChord .left M' → (k₁ ×ₖ k₂) M' =
      ((bufferedWalks k .right (p₂.turned.wall .right) M').map Prod.fst).prod
        ((bufferedWalks k .left (p₂.turned.wall .left) M').map Prod.fst) := fun M' h1 h2 => by
    rw [Kernel.prod_apply, ← upWalkCode_eq hk (htv.1 .right) h73 h1.1 h1.2.1 h1.2.2,
      ← upWalkCode_eq hk (htv.1 .left) h73 h2.1 h2.2.1 h2.2.2]
    rfl
  refine ⟨(Measure.isProbabilityMeasure_map_iff hR3.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [hK'ν, hν', Measure.map_map hrb hctm]
    refine (Measure.map_congr (hc.mono fun c h => readBack_composite hU hW h.1)).trans ?_
    rw [map_revEx_eq_reverseLaw]
    exact reverseLaw_ordinaryLaw_eq_turned hp₂e hte (h72 p₂ hp₂v) (h72 p₂.turned htv)
  · have h1 : Given (ν ⊗ₘ κD) Prod.fst Prod.snd (fun M => κD M) := given_of_compProd
    have h3 : ∀ᵐ z ∂(ν ⊗ₘ κD), (κD z.1).map
        (fun vv => (readBack uu vv.1.rev, readBack uu vv.2.rev)) = (k₁ ×ₖ k₂) (readBack uu z.1) := by
      refine ae_of_ae_map (p := fun M => (κD M).map
        (fun vv => (readBack uu vv.1.rev, readBack uu vv.2.rev)) = (k₁ ×ₖ k₂) (readBack uu M))
        measurable_fst.aemeasurable ?_
      rw [hfst]
      filter_upwards [hdown, hMgood] with M h hM
      rw [h.1, hcode _ hM.1.1 hM.1.2]
    have h2 := given_transport h1
      (Ψ := fun q : Curve × (Curve × Curve) => (readBack uu q.2.1.rev, readBack uu q.2.2.rev))
      (hΨ.comp measurable_snd) (g := readBack uu) hrb (L := fun M' => (k₁ ×ₖ k₂) M')
      (k₁ ×ₖ k₂).measurable (fun M' => inferInstance) h3
    refine N20_0.given_kernel_congr
      (given_map_aem hR3.aemeasurable measurable_fst measurable_snd (k₁ ×ₖ k₂).measurable h2) ?_
    rw [hK'ν]
    have h5 : ∀ᵐ M' ∂ν.map (readBack uu), FreeChord .right M' ∧ FreeChord .left M' :=
      (ae_map_iff hrb.aemeasurable ((measurableSet_freeChord .right).inter
        (measurableSet_freeChord .left))).2 (hMgood.mono fun M h => h.1)
    filter_upwards [h5] with M' h
    exact hcode M' h.1 h.2
  · have hE : MeasurableSet {z : Curve × (Curve × Curve) |
        compositeTransport (uu, revEx (readBack uu z.1)) = z.1 ∧
        (downComposite uu (readBack uu z.2.1.rev) = z.2.1 ∧ z.2.1.Simple ∧
          FreeChord .right z.2.1.rev) ∧
        (downComposite uu (readBack uu z.2.2.rev) = z.2.2 ∧ z.2.2.Simple ∧
          FreeChord .left z.2.2.rev)} :=
      (measurable_fst (measurableSet_eq_fun hrt measurable_id)).inter
        ((measurable_snd (measurable_fst (hgV .right))).inter
          (measurable_snd (measurable_snd (hgV .left))))
    refine (Measure.ae_compProd_iff hE).2 ?_
    filter_upwards [hMgood, hdown] with M h1 h2
    exact h2.2.mono fun vv h => ⟨h1.2, h⟩

/-! ### 6. The law of the new middle curve between two walks -/

theorem given_of_equiv_comp {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω → X} {G : Ω → Z}
    {K : Y → Measure Z} (e : X ≃ᵐ Y) (h : Given P (fun ω => e (F ω)) G K) :
    Given P F G (fun x => K (e x)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hF : AEMeasurable F P :=
    (e.symm.measurable.comp_aemeasurable h1).congr
      (Filter.Eventually.of_forall fun ω => e.symm_apply_apply (F ω))
  have hm : P.map (fun ω => e (F ω)) = (P.map F).map e :=
    (AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hF).symm
  rw [hm] at h3 h4
  refine ⟨hF, h2, h3.comp_measurable e.measurable, ae_of_ae_map e.measurable.aemeasurable h4,
    fun A B hA hB => ?_⟩
  have h6 := h5 (e.symm ⁻¹' A) B (e.symm.measurable hA) hB
  simpa only [mem_preimage, MeasurableEquiv.symm_apply_apply, preimage_preimage] using h6

/-- Around a curve with nonnegative walls the middle curve, given both walks, is the balanced
curve between them. -/
theorem given_between {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (he : p.endsOK)
    (hone : p.one = none) (hnn : ∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x)
    (h72 : N7_2At k) (h73 : N7_3At k) (hup : UpExchangeAt k)
    {μ : Measure (Curve × (Curve × Curve))} [IsProbabilityMeasure μ]
    (hfst : μ.map Prod.fst = p.ordinaryLaw k)
    (hG : Given μ Prod.fst Prod.snd (fun M' =>
      ((bufferedWalks k .right (p.wall .right) M').map Prod.fst).prod
        ((bufferedWalks k .left (p.wall .left) M').map Prod.fst))) :
    (∀ᵐ q ∂μ, q.2.2.Simple ∧ halfChord q.2.2 ∧ Disjoint q.2.2.realTrace Side.right.ray ∧
      q.2.1.Simple ∧ halfChord q.2.1 ∧
      q.2.1.trace ⊆ closure (onSphere (incident q.2.2 Side.right.sign).dom) ∧
      Disjoint q.2.2.openTrace q.2.1.openTrace) ∧
    Given μ Prod.snd Prod.fst
      (fun vv => betweenLaw vv.2 vv.1 (adjLaw k (avoid k) (avoid k))) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hsamp : Sampler sampleStage := (h73 .left (p.wall .left) (hp.1 .left)).1
  have hrL : p.required .left := Or.inl hone
  have hrR : p.required .right := Or.inl hone
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  have hM : ∀ᵐ M ∂μ.map Prod.fst, FreeChord .left M ∧ FreeChord .right M := by
    rw [hfst]
    exact hmid.mono fun M h => ⟨freeChord_of_middle h hrL, freeChord_of_middle h hrR⟩
  let k₁ : Kernel Curve Curve :=
    ⟨fun M' => upWalkCode k hk.1 .left (p.wall .left, M'),
      (measurable_upWalkCode hk.1 .left hsamp).comp measurable_prodMk_left⟩
  let k₂ : Kernel Curve Curve :=
    ⟨fun M' => upWalkCode k hk.1 .right (p.wall .right, M'),
      (measurable_upWalkCode hk.1 .right hsamp).comp measurable_prodMk_left⟩
  haveI : IsMarkovKernel k₁ := ⟨fun _ => isProbabilityMeasure_upWalkCode hk.1 .left hsamp _⟩
  haveI : IsMarkovKernel k₂ := ⟨fun _ => isProbabilityMeasure_upWalkCode hk.1 .right hsamp _⟩
  have hcode : ∀ M' : Curve, FreeChord .left M' → FreeChord .right M' →
      k₁ M' = (bufferedWalks k .left (p.wall .left) M').map Prod.fst ∧
      k₂ M' = (bufferedWalks k .right (p.wall .right) M').map Prod.fst := fun M' h1 h2 =>
    ⟨upWalkCode_eq hk (hp.1 .left) h73 h1.1 h1.2.1 h1.2.2,
      upWalkCode_eq hk (hp.1 .right) h73 h2.1 h2.2.1 h2.2.2⟩
  have hσ : Measurable fun q : Curve × (Curve × Curve) => (q.1, q.2.swap) :=
    measurable_fst.prodMk (measurable_swap.comp measurable_snd)
  haveI : IsProbabilityMeasure (μ.map fun q => (q.1, q.2.swap)) :=
    (Measure.isProbabilityMeasure_map_iff hσ.aemeasurable).2 inferInstance
  have hσfst : (μ.map fun q => (q.1, q.2.swap)).map Prod.fst = μ.map Prod.fst :=
    Measure.map_map measurable_fst hσ
  have h3 : ∀ᵐ q ∂μ, (((bufferedWalks k .right (p.wall .right) q.1).map Prod.fst).prod
      ((bufferedWalks k .left (p.wall .left) q.1).map Prod.fst)).map (fun vv => vv.swap) =
        (k₁ ×ₖ k₂) q.1 := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hM] with q h
    obtain ⟨e1, e2⟩ := hcode q.1 h.1 h.2
    rw [← e1, ← e2, Kernel.prod_apply]
    exact Measure.prod_swap
  have h2 := given_transport hG (Ψ := fun q : Curve × (Curve × Curve) => q.2.swap)
    (measurable_swap.comp measurable_snd) (g := id) measurable_id
    (L := fun M' => (k₁ ×ₖ k₂) M') (k₁ ×ₖ k₂).measurable (fun M' => inferInstance) h3
  have hG' : Given (μ.map fun q => (q.1, q.2.swap)) Prod.fst Prod.snd (fun M' =>
      ((bufferedWalks k .left (p.wall .left) M').map Prod.fst).prod
        ((bufferedWalks k .right (p.wall .right) M').map Prod.fst)) := by
    refine N20_0.given_kernel_congr
      (given_map_aem hσ.aemeasurable measurable_fst measurable_snd (k₁ ×ₖ k₂).measurable h2) ?_
    rw [hσfst]
    filter_upwards [hM] with M' h
    obtain ⟨e1, e2⟩ := hcode M' h.1 h.2
    rw [Kernel.prod_apply, e1, e2]
  obtain ⟨hae, hrev⟩ := twoSide_up_exchange hk hp he hone h72 h73 hup
    (μ.map fun q => (q.1, q.2.swap)) inferInstance (hσfst.trans hfst) hG'
  constructor
  · have h4 := ae_of_ae_map hσ.aemeasurable (ae_of_ae_map measurable_snd.aemeasurable hae)
    filter_upwards [h4] with q h
    exact (twoSide_facts hp he hone h.1 h.2.1 h.2.2).2.2.2.2.2.2
  · have hbet : Given (μ.map fun q => (q.1, q.2.swap)) Prod.snd Prod.fst
        (fun vv => betweenLaw vv.1 vv.2 (adjLaw k (avoid k) (avoid k))) := by
      refine N20_0.given_kernel_congr hrev ?_
      filter_upwards [hae] with vv h
      obtain ⟨-, hv, hone', -, -, hz, h1s, h1h, h1f, h2s, h2h, h2sub, hdisj⟩ :=
        twoSide_facts hp he hone h.1 h.2.1 h.2.2
      have hadj := ordinaryLaw_zero_eq_adjLaw hk hv fun s _ x hx => hz hnn s x hx
      have hw : ∀ s : Side, Profile.redrawWeight _ k s = avoid k :=
        fun s => if_pos (Or.inl hone')
      rw [hw, hw] at hadj
      have hU : FreeChord .right vv.1 := h.1.1
      have hW : FreeChord .left (readRight vv) := h.2.2.1
      have hq := continuousOn_incident_free hU.1 hU.2.1 hU.2.2
      have hqi := (incident_stripChart_free hU.1 hU.2.1 hU.2.2).2
      have hread : vv.2.map (InverseOn (incident vv.1 Side.right.sign).chart (closure half)) =
          readRight vv := by
        have e : (readRight vv).map (incident vv.1 Side.right.sign).chart = vv.2 :=
          (pocketTransport_eq (s := .left) hU.1 hU.2.1 hU.2.2 hW.2.1).symm.trans h.2.1
        conv_lhs => rw [← e]
        rw [N17_2Chart.map_map hK (hK.image_of_continuousOn hq) hW.2.1.2.2 hq
          (fun z hz => mem_image_of_mem _ hz) (N14_1.continuousOn_inverseOn hK hq hqi)]
        exact (N17_2Chart.map_congr (g := id) hW.2.1.2.2 fun z hz =>
          inverseOn_apply hqi hz).trans (N1_1.map_id _)
      have hB := (isBetween_composite h1s h1h h1f h2s h2h h2sub hdisj).2.2
      have hB' := hB
      rw [show vv.2.map (InverseOn (incident vv.1 1).chart (closure half)) = readRight vv
        from hread] at hB'
      have hfin := betweenLaw_eq_inChart h1h.1 h1h.2.1 hB'
        (ChartChoice.adjLaw_dil hk.1 (avoid k) (avoid k))
        (N3_2.ae_trace hk.1 (N3_2.ordered_adj (avoid k) (avoid k)))
      rw [hfin]
      exact congrArg _ hadj
    have h5 := given_of_map hσ.aemeasurable measurable_snd measurable_fst hbet
    exact given_of_equiv_comp (F := fun q : Curve × (Curve × Curve) => q.2)
      (MeasurableEquiv.prodComm (α := Curve) (β := Curve)) h5

/-! ### 7. The backward pass -/

theorem map_split_compProd {μL μR : Measure Curve} [IsProbabilityMeasure μL]
    [IsProbabilityMeasure μR] {κL κR : Kernel Curve Curve} [IsMarkovKernel κL] [IsMarkovKernel κR]
    {κ : Kernel (Curve × Curve) (Curve × Curve)} [IsMarkovKernel κ]
    (hκ : ∀ uu, κ uu = (κL uu.1).prod (κR uu.2)) :
    ((μL ⊗ₘ κL).prod (μR ⊗ₘ κR)).map (fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))) =
      (μL.prod μR) ⊗ₘ κ := by
  have hs : Measurable fun w : (Curve × Curve) × (Curve × Curve) =>
      ((w.1.1, w.2.1), (w.1.2, w.2.2)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf1 : Measurable fun w : (Curve × Curve) × (Curve × Curve) =>
      f ((w.1.1, w.2.1), (w.1.2, w.2.2)) := hf.comp hs
  have hf2 : Measurable fun wL : Curve × Curve =>
      ∫⁻ wR, f ((wL.1, wR.1), (wL.2, wR.2)) ∂(μR ⊗ₘ κR) := hf1.lintegral_prod_right'
  have hf3 : Measurable fun uu : Curve × Curve => ∫⁻ vv, f (uu, vv) ∂κ uu :=
    hf.lintegral_kernel_prod_right'
  rw [lintegral_map hf hs, lintegral_prod _ hf1.aemeasurable, Measure.lintegral_compProd hf2,
    Measure.lintegral_compProd hf, lintegral_prod _ hf3.aemeasurable]
  refine lintegral_congr fun UL => ?_
  have hf4 : ∀ VL : Curve, Measurable fun wR : Curve × Curve => f ((UL, wR.1), (VL, wR.2)) :=
    fun VL => hf.comp (by fun_prop)
  have hf5 : Measurable fun q : (Curve × Curve) × Curve => f ((UL, q.1.2), (q.1.1, q.2)) :=
    hf.comp (by fun_prop)
  have hf6 : Measurable fun q : Curve × Curve => ∫⁻ VR, f ((UL, q.2), (q.1, VR)) ∂κR q.2 :=
    hf5.lintegral_kernel_prod_right' (κ := κR.comap Prod.snd measurable_snd)
  calc ∫⁻ VL, ∫⁻ wR, f ((UL, wR.1), (VL, wR.2)) ∂(μR ⊗ₘ κR) ∂κL UL
      = ∫⁻ VL, ∫⁻ UR, ∫⁻ VR, f ((UL, UR), (VL, VR)) ∂κR UR ∂μR ∂κL UL :=
        lintegral_congr fun VL => Measure.lintegral_compProd (hf4 VL)
    _ = ∫⁻ UR, ∫⁻ VL, ∫⁻ VR, f ((UL, UR), (VL, VR)) ∂κR UR ∂κL UL ∂μR :=
        lintegral_lintegral_swap hf6.aemeasurable
    _ = ∫⁻ UR, ∫⁻ vv, f ((UL, UR), vv) ∂κ (UL, UR) ∂μR := by
        refine lintegral_congr fun UR => ?_
        rw [hκ (UL, UR)]
        exact (lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable).symm

theorem ae_ae_of_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) {E : Set Y}
    (hE : MeasurableSet E) (hG : ∀ᵐ ω ∂P, G ω ∈ E) : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, y ∈ E := by
  obtain ⟨h1, -, h3, -, h5⟩ := h
  have hK : AEMeasurable (fun x => K x Eᶜ) (P.map F) :=
    (Measure.measurable_coe hE.compl).comp_aemeasurable h3
  have h6 := h5 univ Eᶜ MeasurableSet.univ hE.compl
  have h7 : P {ω | F ω ∈ (univ : Set X) ∧ G ω ∈ Eᶜ} = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hG)
    exact hω.2
  rw [h7, preimage_univ, Measure.restrict_univ, ← lintegral_map' hK h1] at h6
  filter_upwards [(lintegral_eq_zero_iff' hK).1 h6.symm] with x hx
  exact ae_iff.2 hx

/-- `R` is drawn in the pocket of `M` on the side `s`; a Borel formulation. -/
def InPocket (s : Side) (M R : Curve) : Prop :=
  FreeChord s.opp (pocketPullback s.opp M R) ∧
    pocketTransport s.opp M (pocketPullback s.opp M R) = R

theorem measurableSet_inPocket (s : Side) :
    MeasurableSet {q : Curve × Curve | InPocket s q.1 q.2} :=
  ((measurable_pocketPullback s.opp) (measurableSet_freeChord s.opp)).inter
    (measurableSet_eq_fun (measurable_curry_comp (f := pocketTransport s.opp)
      (measurable_pocketTransport s.opp) measurable_fst (measurable_pocketPullback s.opp))
      measurable_snd)

theorem inPocket_iff {s : Side} {M R : Curve} (hM : FreeChord s M) :
    InPocket s M R ↔ ∃ c, FreeChord s.opp c ∧ c.map (incident M s.sign).chart = R := by
  have hso : s.opp.opp = s := by cases s <;> rfl
  have hM' : FreeChord s.opp.opp M := by rw [hso]; exact hM
  have e : ∀ c, FreeChord s.opp c →
      pocketTransport s.opp M c = c.map (incident M s.sign).chart := fun c hc => by
    have h := pocketTransport_eq hM'.1 hM'.2.1 hM'.2.2 hc.2.1
    rwa [hso] at h
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, (e _ h1).symm.trans h2⟩
  · rintro ⟨c, hc, rfl⟩
    have h := pocketPullback_map hM' hc.1 hc.2.1
    rw [hso] at h
    show FreeChord s.opp (pocketPullback s.opp M _) ∧ pocketTransport s.opp M _ = _
    rw [h]
    exact ⟨hc, e c hc⟩

theorem inPocket_of_safeWalks {s : Side} {M : Curve} {W : WalkPair} (hM : FreeChord s M)
    (h : SafeWalks s M W) : InPocket s M W.2.rev := by
  obtain ⟨-, h2, -, h4, h5, -, h7⟩ := h
  refine (inPocket_iff hM).2 (exists_pocket_curve hM (simple_rev_curve h4) h2 ?_ ?_)
  · rw [N14_1.trace_rev_eq]; exact h7
  · rw [N14_1.trace_rev_eq]
    exact h5.mono_left subset_union_right

set_option maxHeartbeats 1000000 in
/-- **The backward pass of the exchange interface for a profile with two walls**, from the exact
statements of nodes 7.2 and 7.3 and the exchange of one upward walk. -/
theorem twoWall_orderB_of_up_exchange {k : ℝ} {p : Profile}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hone : p.one = none)
    (h72 : N7_2At k) (h73 : N7_3At k) (hup : UpExchangeAt k)
    (J : Measure (Curve × Walks)) (hJP : IsProbabilityMeasure J)
    (hJfst : J.map Prod.fst = p.ordinaryLaw k)
    (hGK : Given J Prod.fst Prod.snd (p.K k)) :
    ∃ (p₂ : Curve × Curve → Profile) (K_up : Curve × Curve → Measure (Curve × (Curve × Curve))),
      Given J (fun z => (z.2.1.1, z.2.2.1)) (fun z => (z.1, (z.2.1.2, z.2.2.2))) K_up ∧
      ∀ᵐ uu ∂J.map (fun z => (z.2.1.1, z.2.2.1)),
        let U_L := uu.1; let U_R := uu.2
        let q₁ := incident U_L 1
        let U_R' := readRight (U_L, U_R)
        let q₂ := incident U_R' (-1)
        let p₂t := (p₂ uu).turned
        (p₂ uu).valid ∧ (p₂ uu).one = none ∧
        (∀ s : Side, ((p₂ uu).wall s).bottom = 0 ∧ ((p₂ uu).wall s).top = 0 ∧
          ∀ x : ℝ, 0 ≤ x → ((p₂ uu).wall s).val x ≤ 0) ∧
        U_L.Simple ∧ halfChord U_L ∧ Disjoint U_L.realTrace Side.right.ray ∧
        U_R.Simple ∧ halfChord U_R ∧ U_R.trace ⊆ closure (onSphere q₁.dom) ∧
        Disjoint U_L.openTrace U_R.openTrace ∧
        let toM2 : Curve → Curve := fun M => revEx (N3_2.readLeft (U_R', readRight (U_L, M)))
        let toVL : Curve → Curve := fun V => revEx (N3_2.readLeft (U_R', readRight (U_L, V.rev)))
        let toVR : Curve → Curve := fun V => revEx (N3_2.readLeft (U_R', readRight (U_L, V.rev)))
        let K' := (K_up uu).map (fun mvv => (toM2 mvv.1, (toVL mvv.2.1, toVR mvv.2.2)))
        IsProbabilityMeasure K' ∧
        K'.map Prod.fst = p₂t.ordinaryLaw k ∧
        Given K' Prod.fst Prod.snd (fun M' =>
          ((bufferedWalks k .right (p₂t.wall .right) M').map Prod.fst).prod
            ((bufferedWalks k .left (p₂t.wall .left) M').map Prod.fst)) ∧
        (∀ᵐ mvv ∂K_up uu,
          compositeTransport ((U_L, U_R), revEx (toM2 mvv.1)) = mvv.1 ∧
          (compositeTransport ((U_L, U_R), revEx (toVL mvv.2.1))).rev = mvv.2.1 ∧
          (compositeTransport ((U_L, U_R), revEx (toVR mvv.2.2))).rev = mvv.2.2 ∧
          mvv.2.1.Simple ∧ halfChord mvv.2.1.rev ∧ Disjoint mvv.2.1.rev.realTrace Side.right.ray ∧
          mvv.2.2.Simple ∧ halfChord mvv.2.2.rev ∧
          mvv.2.2.rev.trace ⊆ closure (onSphere (incident mvv.2.1.rev 1).dom) ∧
          Disjoint mvv.2.1.rev.openTrace mvv.2.2.rev.openTrace ∧
          (toVR mvv.2.2).Simple ∧ halfChord (toVR mvv.2.2) ∧
          Disjoint (toVR mvv.2.2).realTrace Side.right.ray ∧
          (toVL mvv.2.1).Simple ∧ halfChord (toVL mvv.2.1) ∧
          (toVL mvv.2.1).trace ⊆ closure (onSphere (incident (toVR mvv.2.2) 1).dom) ∧
          Disjoint (toVR mvv.2.2).openTrace (toVL mvv.2.1).openTrace) ∧
        Given K' Prod.snd Prod.fst
          (fun vv => betweenLaw vv.2 vv.1 (adjLaw k (avoid k) (avoid k))) := by
  haveI : IsProbabilityMeasure J := hJP
  have hrL : p.required .left := Or.inl hone
  have hrR : p.required .right := Or.inl hone
  have huL : (p.wall .left).valid := hp.1 .left
  have huR : (p.wall .right).valid := hp.1 .right
  have hsamp : Sampler sampleStage := (h73 .left (p.wall .left) huL).1
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  have hM_good : ∀ᵐ M ∂J.map Prod.fst, FreeChord .left M ∧ FreeChord .right M := by
    rw [hJfst]
    exact hmid.mono fun M h => ⟨freeChord_of_middle h hrL, freeChord_of_middle h hrR⟩
  -- the kernels of the upward and downward walks
  let a₁ : Kernel Curve Curve :=
    ⟨fun M => upWalkCode k hk.1 .left (p.wall .left, M),
      (measurable_upWalkCode hk.1 .left hsamp).comp measurable_prodMk_left⟩
  let a₂ : Kernel Curve Curve :=
    ⟨fun M => upWalkCode k hk.1 .right (p.wall .right, M),
      (measurable_upWalkCode hk.1 .right hsamp).comp measurable_prodMk_left⟩
  have hb₁ : Measurable fun x : Curve × (Curve × Curve) =>
      downWalkCode k hk.1 .left (p.wall .left) x.1 x.2.1 := by
    have h0 : Measurable fun x : Curve × (Curve × Curve) =>
        ((p.wall .left, x.1), x.2.1) := by fun_prop
    have h := (measurable_downWalkCode hk.1 .left hsamp).comp h0
    exact h
  have hb₂ : Measurable fun x : Curve × (Curve × Curve) =>
      downWalkCode k hk.1 .right (p.wall .right) x.1 x.2.2 := by
    have h0 : Measurable fun x : Curve × (Curve × Curve) =>
        ((p.wall .right, x.1), x.2.2) := by fun_prop
    have h := (measurable_downWalkCode hk.1 .right hsamp).comp h0
    exact h
  let b₁ : Kernel (Curve × (Curve × Curve)) Curve := ⟨_, hb₁⟩
  let b₂ : Kernel (Curve × (Curve × Curve)) Curve := ⟨_, hb₂⟩
  haveI : IsMarkovKernel a₁ := ⟨fun _ => isProbabilityMeasure_upWalkCode hk.1 .left hsamp _⟩
  haveI : IsMarkovKernel a₂ := ⟨fun _ => isProbabilityMeasure_upWalkCode hk.1 .right hsamp _⟩
  haveI : IsMarkovKernel b₁ :=
    ⟨fun _ => isProbabilityMeasure_downWalkCode hk.1 .left hsamp _ _ _⟩
  haveI : IsMarkovKernel b₂ :=
    ⟨fun _ => isProbabilityMeasure_downWalkCode hk.1 .right hsamp _ _ _⟩
  let K₁ : Kernel Curve (Curve × Curve) := a₁ ×ₖ a₂
  let K₂ : Kernel (Curve × (Curve × Curve)) (Curve × Curve) := b₁ ×ₖ b₂
  -- the joint law with both upward walks first
  let σ : Curve × Walks → Curve × ((Curve × Curve) × (Curve × Curve)) :=
    fun z => (z.1, ((z.2.1.1, z.2.2.1), (z.2.1.2, z.2.2.2)))
  have hσ : Measurable σ := by fun_prop
  haveI : IsProbabilityMeasure (J.map σ) := (Measure.isProbabilityMeasure_map_iff hσ.aemeasurable).2 inferInstance
  have hσfst : (J.map σ).map Prod.fst = J.map Prod.fst := Measure.map_map measurable_fst hσ
  have hsplit : ∀ᵐ z ∂J, (p.K k z.1).map
      (fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))) = (K₁ ⊗ₖ K₂) z.1 := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hM_good] with z hM
    have h1 := (bufferedWalks_characterization hk huL h73 hM.1.1 hM.1.2.1 hM.1.2.2).2.2.2.2
    have h2 := (bufferedWalks_characterization hk huR h73 hM.2.1 hM.2.2.1 hM.2.2.2).2.2.2.2
    have hKs : p.K k z.1 = (bufferedWalks k .left (p.wall .left) z.1).prod
        (bufferedWalks k .right (p.wall .right) z.1) := by
      simp [Profile.K, Profile.sideKernel, hrL, hrR]
    rw [hKs, h1, h2, Kernel.compProd_apply_eq_compProd_sectR]
    haveI : IsMarkovKernel (⟨fun U => downWalkCode k hk.1 .left (p.wall .left) z.1 U,
        measurable_downWalkCode_right hk.1 .left hsamp (p.wall .left) z.1⟩ : Kernel Curve Curve) :=
      ⟨fun _ => isProbabilityMeasure_downWalkCode hk.1 .left hsamp _ _ _⟩
    haveI : IsMarkovKernel (⟨fun U => downWalkCode k hk.1 .right (p.wall .right) z.1 U,
        measurable_downWalkCode_right hk.1 .right hsamp (p.wall .right) z.1⟩ :
          Kernel Curve Curve) :=
      ⟨fun _ => isProbabilityMeasure_downWalkCode hk.1 .right hsamp _ _ _⟩
    haveI := isProbabilityMeasure_upWalkCode hk.1 .left hsamp (p.wall .left, z.1)
    haveI := isProbabilityMeasure_upWalkCode hk.1 .right hsamp (p.wall .right, z.1)
    have h3 : K₁ z.1 = (upWalkCode k hk.1 .left (p.wall .left, z.1)).prod
        (upWalkCode k hk.1 .right (p.wall .right, z.1)) := Kernel.prod_apply _ _ _
    rw [h3]
    exact map_split_compProd fun uu => Kernel.prod_apply b₁ b₂ (z.1, uu)
  have hG₂ : Given (J.map σ) Prod.fst Prod.snd (fun M => (K₁ M) ⊗ₘ (K₂.sectR M)) := by
    have h := given_transport hGK
      (Ψ := fun q : Curve × Walks => ((q.2.1.1, q.2.2.1), (q.2.1.2, q.2.2.2))) (by fun_prop)
      (g := id) measurable_id (L := fun M => (K₁ ⊗ₖ K₂) M) (K₁ ⊗ₖ K₂).measurable
      (fun M => inferInstance) hsplit
    refine N20_0.given_kernel_congr (given_map_aem hσ.aemeasurable measurable_fst measurable_snd
      (K₁ ⊗ₖ K₂).measurable h) (Filter.Eventually.of_forall fun M => ?_)
    exact Kernel.compProd_apply_eq_compProd_sectR K₁ K₂ M
  -- the exchange of both upward walks
  have hτ : Measurable fun z : Curve × ((Curve × Curve) × (Curve × Curve)) => (z.1, z.2.1) := by
    fun_prop
  haveI : IsProbabilityMeasure ((J.map σ).map fun z => (z.1, z.2.1)) :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).2 inferInstance
  have hτfst : ((J.map σ).map fun z => (z.1, z.2.1)).map Prod.fst = J.map Prod.fst :=
    (Measure.map_map measurable_fst hτ).trans hσfst
  have hGup : Given ((J.map σ).map fun z => (z.1, z.2.1)) Prod.fst Prod.snd (fun M =>
      ((bufferedWalks k .left (p.wall .left) M).map Prod.fst).prod
        ((bufferedWalks k .right (p.wall .right) M).map Prod.fst)) := by
    have h := given_transport hG₂
      (Ψ := fun q : Curve × ((Curve × Curve) × (Curve × Curve)) => q.2.1) (by fun_prop)
      (g := id) measurable_id (L := fun M => K₁ M) K₁.measurable (fun M => inferInstance)
      (Filter.Eventually.of_forall fun z => Measure.fst_compProd (K₁ z.1) (K₂.sectR z.1))
    refine N20_0.given_kernel_congr
      (given_map_aem hτ.aemeasurable measurable_fst measurable_snd K₁.measurable h) ?_
    rw [hτfst]
    filter_upwards [hM_good] with M hM
    rw [← upWalkCode_eq hk huL h73 hM.1.1 hM.1.2.1 hM.1.2.2,
      ← upWalkCode_eq hk huR h73 hM.2.1 hM.2.2.1 hM.2.2.2]
    exact Kernel.prod_apply _ _ _
  obtain ⟨huu, hGM⟩ := twoSide_up_exchange hk hp he hone h72 h73 hup
    ((J.map σ).map fun z => (z.1, z.2.1)) inferInstance (hτfst.trans hJfst) hGup
  have hGM' := given_of_map (P := J.map σ) hτ.aemeasurable measurable_snd measurable_fst hGM
  obtain ⟨κM, hκM, hκae, hGfib⟩ := given_compProd_swap (K₁ := K₁) (K₂ := K₂) hG₂ hGM'
  haveI := hκM
  have hπ : Measurable fun z : Curve × Walks => (z.2.1.1, z.2.2.1) := by fun_prop
  have hmap₂ : (J.map σ).map (Prod.fst ∘ Prod.snd) = J.map fun z => (z.2.1.1, z.2.2.1) :=
    Measure.map_map (measurable_fst.comp measurable_snd) hσ
  have hmap₁ : ((J.map σ).map fun z => (z.1, z.2.1)).map Prod.snd =
      J.map fun z => (z.2.1.1, z.2.2.1) :=
    (Measure.map_map measurable_snd hτ).trans hmap₂
  have hGJ : Given J (fun z => (z.2.1.1, z.2.2.1)) (fun z => (z.1, (z.2.1.2, z.2.2.2)))
      (fun uu => (κM uu) ⊗ₘ (K₂.sectL uu)) :=
    given_of_map hσ.aemeasurable (measurable_fst.comp measurable_snd)
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hGfib
  -- the good events of the joint law
  let E₃ : Set (Curve × (Curve × Curve)) := {q | (FreeChord .left q.1 ∧ FreeChord .right q.1) ∧
    InPocket .left q.1 q.2.1.rev ∧ InPocket .right q.1 q.2.2.rev}
  have hrev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hE₃ : MeasurableSet E₃ :=
    ((measurable_fst (measurableSet_freeChord .left)).inter
      (measurable_fst (measurableSet_freeChord .right))).inter
      (((measurable_fst.prodMk (hrev.comp (measurable_fst.comp measurable_snd)))
        (measurableSet_inPocket .left)).inter
        ((measurable_fst.prodMk (hrev.comp (measurable_snd.comp measurable_snd)))
          (measurableSet_inPocket .right)))
  have hJE : ∀ᵐ z ∂J, UpProps .right (p.wall .right) z.2.2.1 ∧
      (z.1, (z.2.1.2, z.2.2.2)) ∈ E₃ := by
    have hE : MeasurableSet {z : Curve × Walks | UpProps .right (p.wall .right) z.2.2.1 ∧
        (z.1, (z.2.1.2, z.2.2.2)) ∈ E₃} :=
      ((measurable_fst.comp (measurable_snd.comp measurable_snd))
        (measurableSet_upProps .right (p.wall .right))).inter
        ((show Measurable fun z : Curve × Walks => (z.1, (z.2.1.2, z.2.2.2)) by fun_prop) hE₃)
    refine N1_1.ae_of_given hGK hE ?_
    filter_upwards [hM_good] with M hM
    have hKs : p.K k M = (bufferedWalks k .left (p.wall .left) M).prod
        (bufferedWalks k .right (p.wall .right) M) := by
      simp [Profile.K, Profile.sideKernel, hrL, hrR]
    obtain ⟨i1, s1, -⟩ :=
      bufferedWalks_characterization hk huL h73 hM.1.1 hM.1.2.1 hM.1.2.2
    obtain ⟨i2, s2, -⟩ :=
      bufferedWalks_characterization hk huR h73 hM.2.1 hM.2.2.1 hM.2.2.2
    haveI := i1
    haveI := i2
    rw [hKs]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae s1,
      Measure.quasiMeasurePreserving_snd.ae s2,
      Measure.quasiMeasurePreserving_snd.ae (bufferedWalks_upProps hk huR h73 hM.2)] with
      w h1 h2 h3
    exact ⟨h3, hM, inPocket_of_safeWalks (W := w.1) hM.1 h1,
      inPocket_of_safeWalks (W := w.2) hM.2 h2⟩
  have hUR : ∀ᵐ uu ∂J.map (fun z => (z.2.1.1, z.2.2.1)), UpProps .right (p.wall .right) uu.2 :=
    (ae_map_iff hπ.aemeasurable (measurable_snd (measurableSet_upProps .right _))).2
      (hJE.mono fun z h => h.1)
  have hfibE := ae_ae_of_given hGJ hE₃ (hJE.mono fun z h => h.2)
  rw [hmap₂] at hκae
  rw [hmap₁] at huu
  refine ⟨fun uu => (p.afterUp .left (incident uu.1 Side.right.sign)
      (physRemaining .left (p.wall .left) uu.1)).afterUp .right
        (incident (readRight uu) Side.left.sign)
        (physRemaining .right ((p.afterUp .left (incident uu.1 Side.right.sign)
          (physRemaining .left (p.wall .left) uu.1)).wall .right) (readRight uu)),
    _, hGJ, ?_⟩
  filter_upwards [hκae, huu, hUR, hfibE] with uu hκU hE hR0 hE₃U
  obtain ⟨hL, hj, hR⟩ := hE
  obtain ⟨-, hp₂v, hp₂one, hp₂e, hall, -, g1, g2, g3, g4, g5, g6, g7⟩ :=
    twoSide_facts hp he hone hL hj hR
  obtain ⟨t1, t2⟩ :=
    Profile.turned_endsOK_of_nonpos hp₂v hp₂e fun s _ x hx => (hall s).2.2 x hx
  obtain ⟨hP, hKfst, hKG, hinv⟩ := two_down_fiber hk hp he hone h72 h73 hL hj hR hR0
    (κD := K₂.sectL uu) (fun M => Kernel.prod_apply b₁ b₂ (M, uu)) (ν := κM uu) hκU
  haveI := hP
  have hto := congrArg (Option.map Side.opp) hp₂one
  obtain ⟨hfacts, hbet⟩ := given_between hk (Profile.turned_valid hp₂v) t1 hto
    (fun s x hx => t2 s (Or.inl hto) x hx) h72 h73 hup hKfst hKG
  have hrb := measurable_readBack uu
  have hR3 : Measurable fun z : Curve × (Curve × Curve) =>
      (readBack uu z.1, (readBack uu z.2.1.rev, readBack uu z.2.2.rev)) :=
    (hrb.comp measurable_fst).prodMk ((hrb.comp (hrev.comp (measurable_fst.comp
      measurable_snd))).prodMk (hrb.comp (hrev.comp (measurable_snd.comp measurable_snd))))
  refine ⟨hp₂v, hp₂one, hall, g1, g2, g3, g4, g5, g6, g7, hP, hKfst, hKG, ?_, hbet⟩
  filter_upwards [hinv, hE₃U, ae_of_ae_map hR3.aemeasurable hfacts] with z h1 h2 h3
  obtain ⟨m1, ⟨l1, l2, l3⟩, r1, r2, r3⟩ := h1
  obtain ⟨⟨hMl, hMr⟩, pl, pr⟩ := h2
  obtain ⟨cL, hcL, eL⟩ := (inPocket_iff hMl).1 pl
  obtain ⟨cR, hcR, eR⟩ := (inPocket_iff hMr).1 pr
  have hsep := opposite_pockets_separated hMl hMr hcL hcR
  rw [eL, eR] at hsep
  exact ⟨m1, l1, r1, l2, l3.2.1, l3.2.2, r2, r3.2.1, hsep.1, hsep.2, h3⟩

end IGBlueprint.Lib.N7_4
