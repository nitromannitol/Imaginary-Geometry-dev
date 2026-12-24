import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N34_3_RoomTools
import IGBlueprint.Lib.N29_7WallsCut
import IGBlueprint.Lib.N29_5Cells
import IGBlueprint.Lib.N29_5Projection

/-! Node 34.4: a calibrated lens moves with its walls by whole turns, also when the two walls touch.
`Lib/N34_3_LensShift` has this for disjoint walls, where the vertices of the lens are the two ends of
the log plane. Here a vertex may be a common point of the walls. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

/-- The packed point of a line at a parameter moves by the turn. -/
theorem phi_turn {a a' : Passage} (g : ℤ) (ea : ∀ t, a'.pos t = deck g (a.pos t)) (u : ℝ) :
    pt (N29_5.phi a'.pos u) = N34_3.turnHomeo g (pt (N29_5.phi a.pos u)) := by
  unfold N29_5.phi
  split_ifs with h1 h2
  · have h := N34_3.turnHomeo_vertex g (s := -1) (by norm_num)
    rw [Complex.ofReal_neg, Complex.ofReal_one] at h
    exact h.symm
  · have h := N34_3.turnHomeo_vertex g (s := 1) (by norm_num)
    rw [Complex.ofReal_one] at h
    exact h.symm
  · rw [← N29_5.packed_eq, ← N29_5.packed_eq, N34_3.turnHomeo_packed, ea]

theorem line_turn {a a' : Passage} {g : ℤ} (ha : N29_1.ProperLine a.pos)
    (ea : ∀ t, a'.pos t = deck g (a.pos t)) : N29_1.ProperLine a'.pos := by
  have h : N34_3.ProperLine a := ⟨ha.cont, ha.inj, ha.lo, ha.hi⟩
  have h' := h.shift ea
  exact ⟨h'.cont, h'.inj, h'.bot, h'.top⟩

/-- The part of a wall between the two vertices moves with the lens. -/
theorem wall_turn {a a' : Passage} {g : ℤ} (ha : N29_1.ProperLine a.pos)
    (ea : ∀ t, a'.pos t = deck g (a.pos t)) {x y : Sph} (hp : a.packedLine.precedes x y)
    (hne : x ≠ y) :
    a'.packedLine.precedes (N34_3.turnHomeo g x) (N34_3.turnHomeo g y) ∧
      (a'.packedLine.between (N34_3.turnHomeo g x) (N34_3.turnHomeo g y)).openTrace =
        N34_3.turnHomeo g '' (a.packedLine.between x y).openTrace ∧
      (a.packedLine.between x y).openTrace ⊆ packed '' range a.pos := by
  have ha' := line_turn ha ea
  have h1 := hp.1
  have h2 := hp.2.1
  rw [N29_5.trace_line a ha] at h1 h2
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := h1
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := h2
  have huv : u ≤ v := (N29_5.precedes_line a ha hu hv).1 hp
  have hlt : u < v := lt_of_le_of_ne huv fun h => hne (by rw [h])
  rw [← phi_turn g ea u, ← phi_turn g ea v]
  refine ⟨(N29_5.precedes_line a' ha' hu hv).2 huv, ?_, ?_⟩
  · rw [(N29_5.between_line a' ha' hu hv hlt).2, (N29_5.between_line a ha hu hv hlt).2,
      image_image, image_image, image_image]
    exact image_congr fun r _ => phi_turn g ea r
  · rw [(N29_5.between_line a ha hu hv hlt).2]
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans_lt hr.1, hr.2.trans_le hv.2⟩
    rw [N29_5.phi_of_mem _ hr', ← N29_5.packed_eq]
    exact mem_image_of_mem _ (mem_range_self _)

/-- The turned lens is valid as soon as the chart is finite off the two vertices. -/
theorem valid_turn (g : ℤ) {l : Lens} (hv : l.valid)
    (hfinite : ∀ z ∈ closure QuantumZipper.H \ {(0:ℂ)}, ∃ w, l.chart (pt z) = packed w) :
    (N34_3.shiftLens g l).valid := by
  obtain ⟨⟨hreg1, hreg2, hbij, hcont, hdiff⟩, hmaps, hcc, hbc, hpair⟩ := hv
  have hroom : (N34_3.shiftLens g l).room = N34_3.turnHomeo g '' l.room := by
    change packed '' (deck g '' points l.dom) = N34_3.turnHomeo g '' (packed '' points l.dom)
    rw [N34_3.turnHomeo_image_packed]
  have hsph : onSphere (N34_3.shiftLens g l).dom = N34_3.sphereAdd g '' onSphere l.dom := by
    change pt '' (deck g '' points l.dom) = N34_3.sphereAdd g '' (pt '' points l.dom)
    rw [image_image, image_image]
    rfl
  have hval : EqOn (pt ∘ unpack ∘ (N34_3.shiftLens g l).chart)
      (N34_3.sphereAdd g ∘ (pt ∘ unpack ∘ l.chart)) half := by
    intro x hx'
    obtain ⟨w, _, e⟩ := hmaps hx'
    change pt (unpack (N34_3.turnHomeo g (l.chart x))) =
      N34_3.sphereAdd g (pt (unpack (l.chart x)))
    rw [← e, N34_3.turnHomeo_packed, N34_3.unpack_packed, N34_3.unpack_packed,
      N34_3.sphereAdd_pt]
  refine ⟨⟨hreg1, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hsph]
    exact ⟨(N34_3.sphereAdd g).isOpenMap _ hreg2.1,
      hreg2.2.image _ (N34_3.sphereAdd g).continuous.continuousOn⟩
  · rw [hsph]
    exact (((N34_3.sphereAdd g).injective.injOn.bijOn_image).comp hbij).congr hval.symm
  · exact ((N34_3.sphereAdd g).continuous.comp_continuousOn hcont).congr hval
  · intro z hz _
    have hhalf : IsOpen QuantumZipper.H := by
      have : pt ⁻¹' half = QuantumZipper.H := by
        unfold half
        exact preimage_image_eq _ N34_3.pt_injective
      rw [← this]
      exact hreg1.1.preimage N34_3.continuous_pt
    have hzH : z ∈ QuantumZipper.H := by
      obtain ⟨w, hw', e⟩ := hz
      exact N34_3.pt_injective e ▸ hw'
    have hfin : ∀ y ∈ QuantumZipper.H, (pt ∘ unpack ∘ l.chart) (pt y) ≠ pole := fun y _ h' =>
      OnePoint.coe_ne_infty _ h'
    have e : localCoord (pt ∘ unpack ∘ (N34_3.shiftLens g l).chart) =ᶠ[𝓝 z]
        fun y => localCoord (pt ∘ unpack ∘ l.chart) y + (fullTurn:ℂ) * g * Complex.I := by
      refine Filter.eventually_of_mem (hhalf.mem_nhds hzH) fun y hy => ?_
      unfold localCoord
      simp only [Function.comp_def]
      have := hval (mem_image_of_mem pt hy)
      simp only [Function.comp_def] at this
      rw [this, N34_3.sphereAdd_pt]
      rfl
    exact (((hdiff z hz (hfin z hzH)).add_const _).congr_of_eventuallyEq e)
  · intro x hx'
    change N34_3.turnHomeo g (l.chart x) ∈ packed '' (deck g '' points l.dom)
    rw [← N34_3.turnHomeo_image_packed]
    exact mem_image_of_mem _ (hmaps hx')
  · exact (N34_3.turnHomeo g).continuous.comp_continuousOn hcc
  · rw [hroom, ← (N34_3.turnHomeo g).image_closure]
    exact ((N34_3.turnHomeo g).injective.injOn.bijOn_image).comp hbc
  · have hlift : ∀ z ∈ closure QuantumZipper.H \ {(0:ℂ)},
        (N34_3.shiftLens g l).liftMap z = l.liftMap z + (fullTurn:ℂ) * g * Complex.I := by
      intro z hz
      obtain ⟨w, e⟩ := hfinite z hz
      change unpack (N34_3.turnHomeo g (l.chart (pt z))) = unpack (l.chart (pt z)) + _
      rw [e, N34_3.turnHomeo_packed, N34_3.unpack_packed, N34_3.unpack_packed]
      rfl
    refine ⟨hpair.1, fun z hz w hw' hzw => ?_⟩
    rw [hlift z hz, hlift w hw', add_sub_add_right_eq_sub]
    exact hpair.2 z hz w hw' hzw

theorem vertex_ne {l : Lens} (hv : l.valid) : l.entry ≠ l.exit := fun h =>
  OnePoint.coe_ne_infty (0:ℂ)
    (hv.2.2.2.1.injOn N34_3.zero_mem_closure_half N34_3.pole_mem_closure_half h)

/-- A lens stays incident to its walls when all is moved by `g` sheets. The walls may touch. -/
theorem incident_turn (g : ℤ) {l : Lens} {a c a' c' : Passage} (ha : a.line) (hc : c.line)
    (ea : ∀ t, a'.pos t = deck g (a.pos t)) (ec : ∀ t, c'.pos t = deck g (c.pos t))
    (h : l.incident a c) : (N34_3.shiftLens g l).incident a' c' := by
  have pa := N29_5.properLine_of_line ha
  have pc := N29_5.properLine_of_line hc
  obtain ⟨hv, hgap, hw⟩ := h
  have hcd := N29_7.chartData_of_walls hv pa pc hw
  have hne := vertex_ne hv
  obtain ⟨ha1, ha2, -⟩ := wall_turn pa ea hw.1 hne
  obtain ⟨hc1, hc2, -⟩ := wall_turn pc ec hw.2.1 hne
  refine ⟨valid_turn g hv fun z hz => ⟨_, hcd.packed_eq z hz⟩, ?_, ha1, hc1, ?_, ?_⟩
  · rw [N34_3.gap_shift ea ec]
    obtain ⟨z, hz, e⟩ := hgap
    refine ⟨N34_3.planeAdd g z, mem_image_of_mem _ hz, ?_⟩
    have e1 := (N34_3.planeAdd g).image_connectedComponentIn hz
    change N34_3.planeAdd g '' points l.dom = _
    rw [e, e1]
  · refine ha2.trans ?_
    rw [hw.2.2.1]
    unfold bank
    rw [image_image]
    rfl
  · refine hc2.trans ?_
    rw [hw.2.2.2]
    unfold bank
    rw [image_image]
    rfl

/-- The calibration moves with the lens. -/
theorem calibrated_turn (g : ℤ) {l : Lens} {a c a' c' : Passage} (ha : a.line) (hc : c.line)
    (ea : ∀ t, a'.pos t = deck g (a.pos t)) (ec : ∀ t, c'.pos t = deck g (c.pos t))
    (haI : a'.I = a.I) (haa : a'.arg = a.arg) (hcI : c'.I = c.I) (hca : c'.arg = c.arg)
    (h : l.incident a c) (hcal : l.calibrated a c) :
    (N34_3.shiftLens g l).calibrated a' c' := by
  have pa := N29_5.properLine_of_line ha
  have pc := N29_5.properLine_of_line hc
  have hne := vertex_ne h.1
  have ha3 := (wall_turn pa ea h.2.2.1 hne).2.2
  have hc3 := (wall_turn pc ec h.2.2.2.1 hne).2.2
  rw [h.2.2.2.2.1] at ha3
  rw [h.2.2.2.2.2] at hc3
  have key : ∀ (w w' : Passage) (e : Side), (∀ t, w'.pos t = deck g (w.pos t)) → w'.I = w.I →
      w'.arg = w.arg → bank l.chart e ⊆ packed '' range w.pos → l.agrees w e →
      (N34_3.shiftLens g l).agrees w' e := by
    intro w w' e ew hI harg hbank hag s hs t ht hst x hxr y hyr hxs hyt
    have read : ∀ (u : ℝ), u ∈ e.ray → ∀ r : ℝ,
        (N34_3.shiftLens g l).liftMap u = w'.pos r → l.liftMap u = w.pos r := by
      intro u hu r hur
      have hm : l.chart (realPt u) ∈ bank l.chart e :=
        mem_image_of_mem _ (mem_image_of_mem _ hu)
      obtain ⟨q, ⟨r', rfl⟩, hq⟩ := hbank hm
      have hq' : l.chart (pt (u:ℂ)) = packed (w.pos r') := hq.symm
      have h1 : l.liftMap u = w.pos r' := by
        show unpack (l.chart (pt (u:ℂ))) = _
        rw [hq', N34_3.unpack_packed]
      have h2 : (N34_3.shiftLens g l).liftMap u = deck g (w.pos r') := by
        show unpack (N34_3.turnHomeo g (l.chart (pt (u:ℂ)))) = _
        rw [hq', N34_3.turnHomeo_packed, N34_3.unpack_packed]
      rw [h2, ew] at hur
      have h3 := congrArg (deck (-g)) hur
      rw [N34_3.deck_neg_deck, N34_3.deck_neg_deck] at h3
      rw [h1, h3]
    rw [harg]
    exact hag s (hI ▸ hs) t (hI ▸ ht) hst x hxr y hyr (read x hxr s hxs) (read y hyr t hyt)
  exact ⟨key a a' .right ea haI haa ha3 hcal.1, key c c' .left ec hcI hca hc3 hcal.2⟩

end IGBlueprint.Lib.N34_4
