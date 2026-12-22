import IGBlueprint.Lib.N60_3FinCor
import IGBlueprint.Lib.N60_3FinArm

/-!
# Node 60.3: every access of a late comparison (`AccessStep`)

An access which is not a later tip is a point of the cut, off its slit; so it is the image of one point of the chord of the slit only, and
`access_core` applies. The arm is the image of the walk with another clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N47_2Fin (turn_frame dth_roundIn roundIn_dth continuousOn_roundIn roundIn_self)
open IGBlueprint.Outward (tipChord)
open IGBlueprint.Lib.N60_1Fin (band_half trace_band band_closed_img hol_comp frame_hol fill_miss real_mem_half)

theorem accessStep : AccessStep := by
  intro d c t x hF hL hlater
  have hu := hF.pos
  have hW := hF.whole
  have hcv := hL.valid
  have ht := hL.lt
  have hsl := hL.slit
  obtain ⟨hav, harc⟩ := hL.rep
  set L := c.slit d.K d.w d.g with hLd
  set Z := c.walks d.K d.w d.g with hZ
  set φ := L.state.chart with hφ
  set q := L.state.past with hq
  set ψ : SphereMap := slitMap d c with hψ
  set X := N47_2Fin.cut c d.K d.w d.u d.g with hX
  set Y := (tipChord L d.K).map exchange with hY
  set U := Fusion.cell d with hU
  set Φ := Fusion.chart d with hΦ
  set r := Fusion.r d with hr
  set T := Fusion.time d with hT
  have hT2 := turn_frame hcv.1 hcv.2.1
  have hg := hsl.geo
  obtain ⟨hfirst, hord, hband, -, -, hdisks⟩ := hL.comp
  have hφh : MapsTo φ half half := fun p hp => (hg.up hp).1
  have hφc : MapsTo φ (closure half) (closure half) := hg.maps
  have hψc : ContinuousOn ψ (closure half) := slitMap_cont hL
  have hψi : InjOn ψ half := fun a ha b hb e => hg.inj ha hb (hT2.inj e)
  have hψm : MapsTo ψ half half := hT2.maps.comp hφh
  have hψcl : MapsTo ψ (closure half) (closure half) := hT2.maps'.comp hφc
  have hψd : DifferentiableOn ℂ (localCoord ψ) H := hol_comp (frame_hol hcv.1 hcv.2.1) hsl.hol hφh
  -- the traces
  have hart : (r.arc t).trace = X.trace := congrArg _ harc
  have hpl : ContinuousOn (c.place d.u) (closure half) := (continuousOn_roundIn hu).comp hT2.cont.continuousOn hT2.maps'
  have hYb : Y.trace ⊆ N60_1Fin.band Z := trace_band hord
  have hYc : Y.trace ⊆ closure half := hYb.trans (band_half hord)
  have hYe : Y.trace = exchange '' (tipChord L d.K).trace := N6_3Fin.map_trace_of N17_2Rev.continuous_exchange _
  have hFc : ContinuousOn (c.place d.u ∘ φ) (closure half) := hpl.comp hg.cont hφc
  have hqf : (q.map (c.place d.u)).finish = c.tip d.K d.w d.u d.g := N15_4Fin.finish_map_on hpl hg.sub
  obtain ⟨-, -, htq, hpart, hdis⟩ := hfirst
  have hXe : X = (N47_2Fin.boundary c d.K d.w d.u d.g).part 0 ((N47_2Fin.boundary c d.K d.w d.u d.g).firstTime {(q.map (c.place d.u)).finish}) := by
    rw [hqf]; rfl
  have hTc : (tipChord L d.K).trace ⊆ closure half := fun w hw => by
    have h1 : exchange w ∈ closure half := hYc (hYe ▸ mem_image_of_mem _ hw)
    rw [← N3_2.exchange_exchange w]
    exact N47_2Fin.turn_exchange.maps' h1
  have hXt : X.trace = (roundIn d.u ∘ ψ) '' Y.trace := by
    have h1 := N19_2.trace_map_eq hTc (hFc.comp N17_2Rev.continuous_exchange.continuousOn N47_2Fin.turn_exchange.maps')
    rw [hXe, hpart, hYe, ← image_comp]
    exact h1
  have hXd : diskToHalf d.u '' X.trace = ψ '' Y.trace := by
    rw [hXt, ← image_comp]
    exact image_congr fun w hw => (dth_roundIn hu (hψcl (hYc hw))).2
  have hXf : X.finish = pt (r.tip t) := by rw [← harc]; exact hW.arc_finish t
  have hPt : (Fusion.past d).trace = diskToHalf d.u '' (pt '' r.trace T) := by
    rw [← hW.arc_trace]; exact N6_3Fin.map_trace_of (N59_2Fin.continuous_diskToHalf d.u hu) _
  -- the cell
  obtain ⟨⟨-, -, huc, -, -⟩, hext, -⟩ := hF.marked
  have hUs : U ⊆ half \ (Fusion.past d).trace := connectedComponentIn_subset _ _
  have hUh := hUs.trans sdiff_subset
  have hbdp : ∀ y : ℝ, Φ (realPt y) ∈ (Fusion.past d).trace := fun y => by
    refine hF.sub ?_
    rw [hext.1.2.1.1.frontier_eq, N77_3Fin.closure_eq hext]
    exact ⟨mem_image_of_mem _ (N9_8.realPt_mem_closure_half y), fun h =>
      (N4_5B.realPt_mem_frontier y).2 (N49_2Fin.half_of_img hext hUh (N9_8.realPt_mem_closure_half y) h)⟩
  -- an access off the later tips
  have key : ∀ y : ℝ, Φ (realPt y) ∉ later d t → ∃ ζ ∈ Y.trace, ψ ζ = Φ (realPt y) ∧ φ ζ ∉ q.trace := fun y hl => by
    have h1 := hbdp y
    rw [hPt] at h1
    obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, e⟩ := h1
    have hst : s < t := by
      by_contra hn
      exact hl ⟨s, ⟨not_lt.1 hn, hs.2⟩, e⟩
    have h2 : Φ (realPt y) ∈ ψ '' Y.trace := by
      rw [← hXd, ← hart, hW.arc_trace, ← e]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨s, ⟨zero_le, hst.le⟩, rfl⟩)
    obtain ⟨ζ, hζ, e2⟩ := h2
    have hcl := hYc hζ
    refine ⟨ζ, hζ, e2, fun h3 => ?_⟩
    have h4 : c.place d.u (φ ζ) ∈ (q.map (c.place d.u)).trace := by
      rw [N19_2.trace_map_eq hg.sub hpl]
      exact mem_image_of_mem _ h3
    have h5 : c.place d.u (φ ζ) ∈ X.trace := by rw [hXt]; exact ⟨ζ, hζ, rfl⟩
    have hm := N15_3G1Cut.firstTime_mem (N47_2Fin.boundary c d.K d.w d.u d.g) {(q.map (c.place d.u)).finish}
    rw [hXe, N15_1.trace_part _ le_rfl hm.1 hm.2] at h5
    obtain ⟨v, hv, e3⟩ := h5
    rcases hv.2.lt_or_eq with h6 | h6
    · refine disjoint_left.1 (hdis v ⟨hv.1, h6⟩) ?_ h4
      rw [N15_1.trace_part _ le_rfl hv.1 (h6.le.trans hm.2)]
      exact ⟨v, ⟨hv.1, le_rfl⟩, e3⟩
    · have h7 : X.finish = c.place d.u (φ ζ) := by rw [hXe, N31_6.finish_part, ← h6, e3]
      refine hl ⟨t, ⟨le_rfl, ht.le⟩, ?_⟩
      show diskToHalf d.u (pt (r.tip t)) = _
      rw [← hXf, h7, ← e2]
      exact (dth_roundIn hu (hψcl hcl)).2
  -- the cell is off the fill
  have hmiss : Disjoint (roundIn d.u '' U) (planarFill X.trace) := by
    refine fill_miss ((isPreconnected_connectedComponentIn).image _ ((continuousOn_roundIn hu).mono (hUh.trans subset_closure)))
      (disjoint_left.2 ?_) (a := pt 0) ⟨_, huc, roundIn_self hu⟩ (by rw [← harc]; exact hL.out)
    rintro _ ⟨w, hw, rfl⟩ h1
    refine (hUs hw).2 ?_
    rw [← hart, hW.arc_trace] at h1
    obtain ⟨z, ⟨s, hs, rfl⟩, e⟩ := h1
    rw [hPt, ← (dth_roundIn hu (subset_closure (hUh hw))).2, ← e]
    exact mem_image_of_mem _ (mem_image_of_mem _ ⟨s, ⟨hs.1, hs.2.trans ht.le⟩, rfl⟩)
  have hin : ∀ ζ ∈ half, ψ ζ ∈ U → ζ ∉ N60_1Fin.band Z := fun ζ _ hζU hb => by
    have h1 := band_closed_img hord hFc hdisks hb
    refine disjoint_left.1 hmiss (mem_image_of_mem _ hζU) ?_
    exact hband.2.1 ▸ h1
  -- the ball off the later tips
  have hTcpt : IsCompact (later d t) :=
    isCompact_Icc.image ((N59_2Fin.continuous_diskToHalf d.u hu).comp (OnePoint.continuous_coe.comp hW.tip_cont))
  have hcw : ContinuousWithinAt (fun z : ℂ => Φ (pt z)) (closure H) (x : ℂ) :=
    (hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => N47_2Fin.mem_closure_pt.2 hz) _ (real_mem_half x)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 (hcw (hTcpt.isClosed.isOpen_compl.mem_nhds hlater))
  obtain ⟨ζ₀, hζ₀, e₀, hn₀⟩ := key x hlater
  have hnear : ∃ V, IsOpen V ∧ Φ (realPt x) ∈ V ∧ V ∩ half ⊆ ψ '' half := by
    rw [← e₀]; exact near_turn hT2 (near_image hg hsl.hol (hYc hζ₀) hn₀)
  obtain ⟨s, ε, hε, τ, h1, h2⟩ := access_core hord hδ hψc hψi hψm hψd hext hUh hin hnear fun y hy ζ hζ e => by
    obtain ⟨ξ, hξ, e', hn⟩ := key y (hb ⟨hy, real_mem_half y⟩)
    have h3 : φ ζ = φ ξ := hT2.inj (e.trans e'.symm)
    exact hg.inj_seen (seen_of_off hζ (by show φ ζ ∉ q.trace; rw [h3]; exact hn)) (seen_of_off (hYc hξ) hn) h3 ▸ hξ
  -- the clock of the arm
  obtain ⟨χ, hχ, hχs, hA, -⟩ := arm_clock hL s
  have hI : ∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Icc (0 : ℝ) 1 := fun y hy => Ioo_subset_Icc_self (h1 y hy).1
  refine ⟨s, ε, hε, χ ∘ τ, fun y hy => ⟨⟨?_, ?_⟩, ?_⟩, fun y hy y' hy' hyy => ?_⟩
  · have := hχs ⟨le_rfl, zero_le_one⟩ (hI y hy) (h1 y hy).1.1; rwa [hχ.zero] at this
  · have := hχs (hI y hy) ⟨zero_le_one, le_rfl⟩ (h1 y hy).1.2; rwa [hχ.one] at this
  · show (arm d c s).run (χ (τ y)) = _
    rw [hA, hχ.run _ (hI y hy)]; exact (h1 y hy).2
  · have h3 := h2 hy hy' hyy
    show s.sign * χ (τ y') < s.sign * χ (τ y)
    simp only at h3
    rcases sq_sign s with h | h <;> rw [h] at h3 ⊢
    · have := hχs (hI y' hy') (hI y hy) (by linarith); linarith
    · have := hχs (hI y hy) (hI y' hy') (by linarith); linarith

end IGBlueprint.Lib.N60_3Fin
