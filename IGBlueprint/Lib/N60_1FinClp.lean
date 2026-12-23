import IGBlueprint.Lib.N60_1FinPlc

/-!
# Node 60.1: the outer collar of a late comparison (`CollarStep`)

`ψ` is the chart of the slit of the candidate in the parent half-plane, `Y` the chord between its two walks. The cut is the image of `Y`, and
its fill the image of the band. An access of the fused cell over the open half-plane which is not a later tip lies on the cut, off the slit;
so it is the image of a point of `Y` in the open half-plane, and `collar_core` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N47_2Fin (Turn turn_frame dth_roundIn roundIn_dth continuousOn_roundIn roundIn_self)
open IGBlueprint.Outward (tipChord)

theorem collarStep : CollarStep := by
  intro d c t x hu hmk hW hcv ht hrep hcmp hsl h0 hp hlater
  obtain ⟨hav, harc⟩ := hrep
  set L := c.slit d.K d.w d.g with hL
  set Z := c.walks d.K d.w d.g with hZ
  set φ := L.state.chart with hφ
  set q := L.state.past with hq
  set ψ : SphereMap := c.frame ∘ φ with hψ
  set X := cut c d.K d.w d.u d.g with hX
  set Y := (tipChord L d.K).map exchange with hY
  set U := Fusion.cell d with hU
  set Φ := Fusion.chart d with hΦ
  set r := Fusion.r d with hr
  set T := Fusion.time d with hT
  have hT2 := turn_frame hcv.1 hcv.2.1
  have hg := hsl.geo
  obtain ⟨hfirst, hord, hband, -, -, hdisks⟩ := hcmp
  have hφh : MapsTo φ half half := fun p hp => (hg.up hp).1
  have hφc : MapsTo φ (closure half) (closure half) := hφh.closure_of_continuousOn hg.cont
  have hψc : ContinuousOn ψ (closure half) := hT2.cont.comp_continuousOn hg.cont
  have hψi : InjOn ψ half := fun a ha b hb e => hg.inj ha hb (hT2.inj e)
  have hψm : MapsTo ψ half half := hT2.maps.comp hφh
  have hψcl : MapsTo ψ (closure half) (closure half) := hT2.maps'.comp hφc
  have hψd : DifferentiableOn ℂ (localCoord ψ) H := hol_comp (frame_hol hcv.1 hcv.2.1) hsl.hol hφh
  have hho : IsOpen (half : Set Sph) := OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H
  -- the traces
  have hart : (r.arc t).trace = X.trace := congrArg _ harc
  have hpl : ContinuousOn (c.place d.u) (closure half) := (continuousOn_roundIn hu).comp hT2.cont.continuousOn hT2.maps'
  have hYb : Y.trace ⊆ band Z := trace_band hord
  have hYc : Y.trace ⊆ closure half := hYb.trans (band_half hord)
  have hYe : Y.trace = exchange '' (tipChord L d.K).trace := N6_3Fin.map_trace_of N17_2Rev.continuous_exchange _
  have hFc : ContinuousOn (c.place d.u ∘ φ) (closure half) :=
    ((continuousOn_roundIn hu).comp hT2.cont.continuousOn hT2.maps').comp hg.cont hφc
  have hqf : (q.map (c.place d.u)).finish = c.tip d.K d.w d.u d.g :=
    N15_4Fin.finish_map_on ((continuousOn_roundIn hu).comp hT2.cont.continuousOn hT2.maps') hg.sub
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
  obtain ⟨⟨-, -, huc, -, -⟩, hext, -⟩ := hmk
  have hUc : IsComp (half \ (Fusion.past d).trace) U := ⟨pt d.u, connectedComponentIn_nonempty_iff.1 ⟨_, huc⟩, rfl⟩
  have hUs : U ⊆ half \ (Fusion.past d).trace := connectedComponentIn_subset _ _
  have hAo : IsOpen (half \ (Fusion.past d).trace) := hho.sdiff (N9_8.isClosed_trace _)
  have hbdp : ∀ y : ℝ, Φ (realPt y) ∈ half → Φ (realPt y) ∈ (Fusion.past d).trace := fun y hy => by
    by_contra hn
    have h1 : Φ (realPt y) ∈ closure U := by
      rw [N77_3Fin.closure_eq hext]; exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half y)
    have h2 := comp_rel hAo hUc ⟨h1, hy, hn⟩
    exact (N4_5B.realPt_mem_frontier y).2 (N49_2Fin.half_of_img hext (hUs.trans sdiff_subset) (N9_8.realPt_mem_closure_half y) h2)
  -- a point over the half-plane, off the later tips
  have key : ∀ y : ℝ, Φ (realPt y) ∈ half → (∀ s ∈ Icc t T, Φ (realPt y) ≠ diskToHalf d.u (pt (r.tip s))) →
      ∃ ζ ∈ half ∩ band Z, ψ ζ = Φ (realPt y) := fun y hy hl => by
    have h1 := hbdp y hy
    rw [hPt] at h1
    obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, e⟩ := h1
    have hst : s < t := by
      by_contra hn
      exact hl s ⟨not_lt.1 hn, hs.2⟩ e.symm
    have h2 : Φ (realPt y) ∈ ψ '' Y.trace := by
      rw [← hXd, ← hart, hW.arc_trace, ← e]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨s, ⟨zero_le, hst.le⟩, rfl⟩)
    obtain ⟨ζ, hζ, e2⟩ := h2
    have hcl := hYc hζ
    have hnq : φ ζ ∉ q.trace := fun h3 => by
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
        refine hl t ⟨le_rfl, ht.le⟩ ?_
        rw [← hXf, h7, ← e2]
        exact (dth_roundIn hu (hψcl hcl)).2.symm
    refine ⟨ζ, ⟨?_, hYb hζ⟩, e2⟩
    have hφζ : φ ζ ∈ half := turn_back hT2 (by show ψ ζ ∈ half; rw [e2]; exact hy)
    rcases N5_2Fin.closure_half_cases' hcl with h | rfl | ⟨v, rfl⟩
    · exact h
    · rw [hφ, hg.inf] at hφζ; exact absurd hφζ N17_2Comp.pole_not_mem_half
    · by_cases hv : v = 0
      · rw [hv, N7_3Fin.realPt_zero, hφ, hg.tip] at hnq
        exact absurd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ hnq
      · obtain ⟨s, hs⟩ : ∃ s : Side, v ∈ s.ray := by
          rcases N4_5H.ray_cases .left hv with h | h; exacts [⟨_, h⟩, ⟨_, h⟩]
        rcases hg.bd s v hs with h | ⟨y', -, h⟩
        · exact absurd h hnq
        · rw [hφ, h] at hφζ; exact absurd hφζ (N4_5B.realPt_mem_frontier y').2
  -- the cell is off the fill
  have hmiss : Disjoint (roundIn d.u '' U) (planarFill X.trace) := by
    have hUh := hUs.trans sdiff_subset
    refine fill_miss ((isPreconnected_connectedComponentIn).image _ ((continuousOn_roundIn hu).mono (hUh.trans subset_closure)))
      (disjoint_left.2 ?_) (a := pt 0) ⟨_, huc, roundIn_self hu⟩ (by rw [← harc]; exact h0)
    rintro _ ⟨w, hw, rfl⟩ h1
    refine (hUs hw).2 ?_
    rw [← hart, hW.arc_trace] at h1
    obtain ⟨z, ⟨s, hs, rfl⟩, e⟩ := h1
    rw [hPt, ← (dth_roundIn hu (subset_closure (hUh hw))).2, ← e]
    exact mem_image_of_mem _ (mem_image_of_mem _ ⟨s, ⟨hs.1, hs.2.trans ht.le⟩, rfl⟩)
  have hin : ∀ ζ ∈ half, ψ ζ ∈ U → ζ ∉ band Z := fun ζ hζ hζU hb => by
    have h1 := band_closed_img hord hFc hdisks hb
    refine disjoint_left.1 hmiss (mem_image_of_mem _ hζU) ?_
    exact hband.2.1 ▸ h1
  -- the half-ball
  have hψo : IsOpen (ψ '' half) := open_image hψi hψm hψd
  have hTcpt : IsCompact ((fun s : ℝ≥0 => diskToHalf d.u (pt (r.tip s))) '' Icc t T) :=
    isCompact_Icc.image ((N59_2Fin.continuous_diskToHalf d.u hu).comp (OnePoint.continuous_coe.comp hW.tip_cont))
  have hO : IsOpen (ψ '' half \ ((fun s : ℝ≥0 => diskToHalf d.u (pt (r.tip s))) '' Icc t T)) := hψo.sdiff hTcpt.isClosed
  have hxO : Φ (realPt x) ∈ ψ '' half \ ((fun s : ℝ≥0 => diskToHalf d.u (pt (r.tip s))) '' Icc t T) := by
    obtain ⟨ζ, hζ, e⟩ := key x hp hlater
    exact ⟨⟨ζ, hζ.1, e⟩, fun ⟨s, hs, e'⟩ => hlater s hs e'.symm⟩
  have hcw : ContinuousWithinAt (fun z : ℂ => Φ (pt z)) (closure H) (x : ℂ) :=
    (hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => N47_2Fin.mem_closure_pt.2 hz) _ (real_mem_half x)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 (hcw (hO.mem_nhds hxO))
  have hb' : ∀ z ∈ closure H ∩ ball (x : ℂ) δ, Φ (pt z) ∈ ψ '' half \ ((fun s : ℝ≥0 => diskToHalf d.u (pt (r.tip s))) '' Icc t T) :=
    fun z hz => hb ⟨hz.2, hz.1⟩
  obtain ⟨hinj, s, hrun⟩ := collar_core hord hδ hψc hψi hψm hψd hext (hUs.trans sdiff_subset) hin (fun z hz => (hb' z hz).1) fun y hy => by
    have h1 := hb' y ⟨real_mem_half y, hy⟩
    refine key y ?_ fun s hs e => h1.2 ⟨s, hs, e.symm⟩
    obtain ⟨ζ, hζ, e⟩ := h1.1
    have h2 := hψm hζ
    rwa [e] at h2
  have hεb : ball (x : ℂ) (δ/2) ⊆ ball (x : ℂ) δ := ball_subset_ball (by linarith)
  refine ⟨s, δ/2, by linarith, hinj.mono (image_mono (inter_subset_inter_right _ hεb)), ?_, ?_⟩
  · have hZc : (Z s).trace ⊆ closure half := by cases s; exacts [hord.2.2.1.2.2, hord.2.2.2.1.2.2]
    have e : c.originalArm d.K d.w d.g s = (Z s).map ψ := by
      show ((Z s).map ((exchange ∘ c.frame) ∘ φ)).map exchange = _
      refine (N17_2Chart.map_map (h := (exchange ∘ c.frame) ∘ φ) isClosed_closure.isCompact isCompact_univ hZc
        (N17_2Rev.continuous_exchange.comp_continuousOn hψc) (mapsTo_univ _ _) N17_2Rev.continuous_exchange.continuousOn).trans ?_
      congr 1
      funext w
      exact N3_2.exchange_exchange _
    show ((linePiece (x + s.sign * (δ/2)) (x - s.sign * (δ/2))).map Φ).subarc _
    rw [e]
    exact hrun (δ/2) ⟨by linarith, by linarith⟩
  · refine hmiss.mono_left ?_
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ (hext.1.2.2.1.mapsTo ⟨z, hz.1, rfl⟩)

end IGBlueprint.Lib.N60_1Fin
