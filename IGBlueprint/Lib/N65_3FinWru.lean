import IGBlueprint.Lib.N65_3FinWcu

/-!
# Node 65.3, `WallStep`: the wall in the chart of a late cut

`access_cut`: near a real point over the open half-plane which is on no tip between the comparison and the cut, the chart of the cut runs along one of the two arms of
the comparison (`N60_3Fin.accessStep`, with the chart of the cut in place of the chart of the cell).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N47_2Fin (turn_frame dth_roundIn roundIn_dth continuousOn_roundIn roundIn_self)
open IGBlueprint.Outward (tipChord)
open IGBlueprint.Lib.N60_1Fin (band_half trace_band band_closed_img hol_comp frame_hol fill_miss real_mem_half)
open IGBlueprint.Lib.N60_3Fin (Late arm slitMap slitMap_cont near_turn near_image access_core seen_of_off arm_clock sq_sign)

/-- The tips between the times `t` and `T`. -/
def between (d : Fusion) (t T : ℝ≥0) : Set Sph := (fun s => diskToHalf d.u (pt ((Fusion.r d).tip s))) '' Icc t T

/-- **The wall of a late cut.** -/
theorem access_cut {d : Fusion} {c : Candidate} {t T : ℝ≥0} {x : ℝ} {Φ : SphereMap} {U : Region} (hu : d.u ∈ H) (hW : N47_2Fin.Whole (Fusion.r d))
    (hL : Late d c t) (hS : Scut d T Φ U) (ht : t < T) (hxh : Φ (realPt x) ∈ half) (hlater : Φ (realPt x) ∉ between d t T) :
    ∃ s, ∃ ε > 0, N60_3Fin.Runs (arm d c s) s Φ (Ioo (x - ε) (x + ε)) := by
  have hcv := hL.valid
  have hsl := hL.slit
  obtain ⟨hav, harc⟩ := hL.rep
  set L := c.slit d.K d.w d.g with hLd
  set Z := c.walks d.K d.w d.g with hZ
  set φ := L.state.chart with hφ
  set q := L.state.past with hq
  set ψ : SphereMap := slitMap d c with hψ
  set X := N47_2Fin.cut c d.K d.w d.u d.g with hX
  set Y := (tipChord L d.K).map exchange with hY
  set r := Fusion.r d with hr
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
  -- the cell
  have hext := hS.ext
  have hUh := hS.sub
  -- an access off the later tips
  have key : ∀ y : ℝ, Φ (realPt y) ∈ half → Φ (realPt y) ∉ between d t T → ∃ ζ ∈ Y.trace, ψ ζ = Φ (realPt y) ∧ φ ζ ∉ q.trace := fun y hyh hl => by
    obtain ⟨s, hs, e⟩ := hS.bdry _ (N9_8.realPt_mem_closure_half y) (N4_5B.realPt_mem_frontier y).2 hyh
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
    refine fill_miss ((hext.1.2.1.2.isPreconnected).image _ ((continuousOn_roundIn hu).mono (hUh.trans subset_closure)))
      (disjoint_left.2 ?_) (a := pt 0) ⟨_, hS.mem, roundIn_self hu⟩ (by rw [← harc]; exact hL.out)
    rintro _ ⟨w, hw, rfl⟩ h1
    refine disjoint_left.1 hS.off hw ?_
    rw [← hart, hW.arc_trace] at h1
    obtain ⟨z, ⟨s, hs, rfl⟩, e⟩ := h1
    rw [← (dth_roundIn hu (subset_closure (hUh hw))).2, ← e]
    exact ⟨s, ⟨hs.1, hs.2.trans ht.le⟩, rfl⟩
  have hin : ∀ ζ ∈ half, ψ ζ ∈ U → ζ ∉ N60_1Fin.band Z := fun ζ _ hζU hb => by
    have h1 := band_closed_img hord hFc hdisks hb
    refine disjoint_left.1 hmiss (mem_image_of_mem _ hζU) ?_
    exact hband.2.1 ▸ h1
  -- the ball off the later tips
  have hTcpt : IsCompact (between d t T) :=
    isCompact_Icc.image ((N59_2Fin.continuous_diskToHalf d.u hu).comp (OnePoint.continuous_coe.comp hW.tip_cont))
  have hcw : ContinuousWithinAt (fun z : ℂ => Φ (pt z)) (closure H) (x : ℂ) :=
    (hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => N47_2Fin.mem_closure_pt.2 hz) _ (real_mem_half x)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 (hcw ((N17_2Far.isOpen_half.inter hTcpt.isClosed.isOpen_compl).mem_nhds ⟨hxh, hlater⟩))
  obtain ⟨ζ₀, hζ₀, e₀, hn₀⟩ := key x hxh hlater
  have hnear : ∃ V, IsOpen V ∧ Φ (realPt x) ∈ V ∧ V ∩ half ⊆ ψ '' half := by
    rw [← e₀]; exact near_turn hT2 (near_image hg hsl.hol (hYc hζ₀) hn₀)
  obtain ⟨s, ε, hε, τ, h1, h2⟩ := access_core hord hδ hψc hψi hψm hψd hext hUh hin hnear fun y hy ζ hζ e => by
    obtain ⟨ξ, hξ, e', hn⟩ := key y (hb ⟨hy, real_mem_half y⟩).1 (hb ⟨hy, real_mem_half y⟩).2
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

end IGBlueprint.Lib.N65_3Fin
