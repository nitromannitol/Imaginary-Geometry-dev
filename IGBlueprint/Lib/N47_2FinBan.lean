import IGBlueprint.Lib.N47_2FinBanIsl
import IGBlueprint.Lib.N47_2FinPla
import IGBlueprint.Lib.N17_2Close

/-!
# Node 47.2: `BandStep`, from the half-plane of the slit to the disc

The gaps of the two walks are the disks of the band of the chord (`band_pre`). The chart of the slit, followed by the round chart, is an
embedding of the closed band which is conformal inside the gaps, so the band goes over (`pre_map`). The complement of the image is
connected, since there is no island (`no_island`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem spin_target {e : ℝ} (he : e ≠ 0) : Spin (targetMap e) := by
  have h : targetMap e = exchange ∘ translate (-(e : ℂ)⁻¹) ∘ exchange := by
    have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
    funext x
    induction x using OnePoint.rec with
    | infty =>
      show realPt e = exchange (translate _ (exchange pole))
      rw [N59_2Fin.exchange_pole]
      show _ = exchange (pt (0 + -(e : ℂ)⁻¹))
      rw [zero_add, N59_2Fin.exchange_of_ne (neg_ne_zero.2 (inv_ne_zero he')), inv_neg, neg_neg, inv_inv]; rfl
    | coe z =>
      show (if z = -(e : ℂ) then pole else pt (e * z / (e + z))) = exchange (translate _ (exchange (pt z)))
      by_cases hz : z = 0
      · subst hz
        rw [N59_2Fin.exchange_zero, N59_2Fin.translate_pole, N59_2Fin.exchange_pole,
          ite_eq_right (fun h => he' (by rw [← neg_neg (e : ℂ), ← h, neg_zero]))]
        simp
      rw [N59_2Fin.exchange_of_ne hz]
      show _ = exchange (pt (-z⁻¹ + -(e : ℂ)⁻¹))
      by_cases h1 : z = -(e : ℂ)
      · rw [ite_eq_left h1, h1, show -(-(e : ℂ))⁻¹ + -(e : ℂ)⁻¹ = 0 by rw [inv_neg]; ring, N59_2Fin.exchange_zero]
      · have h2 : (e : ℂ) + z ≠ 0 := fun h => h1 (by linear_combination h)
        have h3 : -z⁻¹ + -(e : ℂ)⁻¹ = -((e + z) / (e * z)) := by field_simp; ring
        rw [ite_eq_right h1, h3, N59_2Fin.exchange_of_ne (neg_ne_zero.2 (div_ne_zero h2 (mul_ne_zero he' hz))), inv_neg, neg_neg, inv_div]
  rw [h]
  exact spin_exchange.comp ((spin_translate _).comp spin_exchange)

/-- **The chart of a candidate is a chart of the disc.** -/
theorem strip_place {d : Candidate} {u : ℂ} (hu : u ∈ H) (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) :
    StripChart (d.place u) disc (d.place u (pt 0)) (d.place u pole) := by
  have hT := turn_frame he h0
  have hS : Spin d.frame := by
    unfold Candidate.frame
    refine Spin.comp ?_ (spin_exchange.comp (spin_translate d.x))
    split_ifs with h
    · exact ⟨Function.injective_id, fun hf => by rw [image_id]; exact hf⟩
    · exact spin_target (value_ne_zero he h0 h)
  have h1 := hS.strip N17_2Close.stripChart_id
  rw [hT.image] at h1
  have h2 := N17_2Comp.stripChart_comp (fun h => pole_cdisc (subset_closure h)) (strip_roundIn hu) h1 Subset.rfl
  rwa [(bijOn_roundIn hu).image_eq] at h2

/-- The outside of the closed disc is connected. -/
theorem outside_conn {p : Sph} (hp : p ∉ closure disc) : p ∈ connectedComponentIn (closure disc)ᶜ pole := by
  induction p using OnePoint.rec with
  | infty => exact mem_connectedComponentIn hp
  | coe w =>
    have hw : 1 < ‖w‖ := not_le.1 fun h => hp (mem_cdisc.2 h)
    have ha : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
    have h1 := (fill_plane (isCompact_closedBall (0 : ℂ) 1) (R := 1) (fun z hz => mem_closedBall_zero_iff.1 hz) ha w).2
      ((QuantumZipper.CA.Topo.isPreconnected_setOf_lt_norm 1).subset_connectedComponentIn ha
        (fun z hz h => (mem_closedBall_zero_iff.1 h).not_gt hz) hw)
    rwa [← mem_compl_iff, compl_fill, ← cdisc_eq] at h1

theorem geo_simple {f : SphereMap} {q : Curve} (hg : N42_1Fin.Geo f q) (htip : q.finish ∈ half) : q.Simple :=
  hg.simple ⟨q.start, run_mem q mem0, q.finish, run_mem q mem1, fun e => N7_3Fin.realPt_not_half 0 (by
    rw [N7_3Fin.realPt_zero, ← hg.start, e]; exact htip)⟩

/-- **From the half-plane of the slit to the disc.** -/
theorem bandStep : BandStep := by
  intro K u d c Z T hu he h0 hS hT f A X
  obtain ⟨hPc, hPi, hPb, hPp⟩ := placeStep d u hu he h0
  have hPs := strip_place hu he h0
  have hPcl : closure disc = d.place u '' closure half := (N38_1Fin.frontier_strip hPs).2.1
  set P := d.place u with hP
  have hg := hS.geo
  set g := c.state.chart with hgdef
  set q := c.state.past with hq
  have hH := hT.order
  set Y := T.map exchange with hY
  have hY0 : Y.start = pole ∧ Y.finish = pt 0 ∧ Y.trace = exchange '' T.trace := by
    obtain ⟨σ, hσ⟩ := exists_seen (c := T) N17_2Rev.continuous_exchange.continuousOn N7_1C.exchange_injective.injOn
    exact ⟨by rw [hσ.start, hT.start, N59_2Fin.exchange_zero], by rw [hσ.finish, hT.finish, N59_2Fin.exchange_pole], hσ.trace⟩
  have hpre := band_pre hH hY0.1 hY0.2.1
  have hF := closed_eq hpre
  have hcl : IsClosed Z.closed := hF ▸ band_closed hH
  have hseen : Z.closed ⊆ N42_1Fin.Seen g q := hF ▸ band_seen hH hS.off
  have hsub : Z.closed ⊆ closure half := fun x hx => by
    rcases hseen hx with h | rfl | rfl | ⟨s, t, -, rfl, -⟩
    exacts [subset_closure h, N17_2Chart.pole_mem, N17_2Chart.pt_zero_mem, real_cl t]
  have hfc : ContinuousOn f (closure half) := hPc.comp hg.cont hg.maps
  have hfm : MapsTo f (closure half) (closure disc) := fun x hx => hPcl ▸ mem_image_of_mem P (hg.maps hx)
  have hemb : Emb f Z (gaps Z) := by
    refine ⟨hfc.mono hsub, fun x hx y hy e => ?_, fun C hC h => N17_2Comp.pole_not_mem_half ((gap_sub hC).1 h), fun C hC z hz => ?_⟩
    · exact hg.inj_seen (hseen hx) (hseen hy) (hPi (hg.maps (hsub hx)) (hg.maps (hsub hy)) e)
    · obtain ⟨w, hw, e⟩ := (gap_sub hC).1 hz
      obtain rfl : w = z := OnePoint.coe_injective e
      have h1 := hg.pt_coord hw
      have h2 : ∀ v ∈ H, P (pt (localCoord g v)) ≠ pole := fun v hv e1 => by
        have := hPb.mapsTo (show pt (localCoord g v) ∈ half from ⟨_, (hg.pt_coord hv).1, rfl⟩)
        rw [e1] at this
        obtain ⟨_, -, e2⟩ := this
        exact OnePoint.coe_ne_infty _ e2
      refine ⟨by show P (g (pt w)) ≠ pole; rw [h1.2]; exact h2 w hw, ?_⟩
      have h3 : DifferentiableAt ℂ (localCoord P ∘ localCoord g) w :=
        (hPs.1.1.1.2.2.2.2 _ ⟨_, h1.1, rfl⟩ (h2 w hw)).comp w (hS.hol.differentiableAt (N1_1.isOpen_H.mem_nhds hw))
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [N1_1.isOpen_H.mem_nhds hw] with v hv
      show value (P (g (pt v))) = value (P (pt (localCoord g v)))
      rw [(hg.pt_coord hv).2]
  have hYs : Y.trace ⊆ Z.closed := trace_closed hpre
  have hTs : T.trace ⊆ closure half := fun x hx => by
    have h1 := N17_2Raw.mapsTo_exchange (hsub (hYs (hY0.2.2 ▸ mem_image_of_mem exchange hx)))
    rwa [N3_2.exchange_exchange] at h1
  have hXe : X = Y.map f := (N17_2Chart.map_map compact_chalf compact_chalf hTs N17_2Rev.continuous_exchange.continuousOn
    N17_2Raw.mapsTo_exchange hfc).symm
  have hpm : Pre A ((fun C => C.image f) '' gaps Z) X := hXe ▸ pre_map hpre hemb
  have hcm : A.closed = f '' Z.closed := closed_map hpre hemb
  have hAc : IsClosed A.closed := hcm ▸ (hcl.isCompact.image_of_continuousOn hemb.cont).isClosed
  have hAs : A.closed ⊆ closure disc := hcm ▸ image_subset_iff.2 fun x hx => hfm (hsub hx)
  have hAp : pole ∉ A.closed := fun h => pole_cdisc (hAs h)
  have hAn : IsConnected A.closedᶜ := by
    suffices key : ∀ p ∉ A.closed, p ∈ connectedComponentIn A.closedᶜ pole by
      rw [show A.closedᶜ = connectedComponentIn A.closedᶜ pole from Subset.antisymm key (connectedComponentIn_subset _ _)]
      exact isConnected_connectedComponentIn_iff.2 hAp
    intro p hp
    by_contra hn
    set V := connectedComponentIn A.closedᶜ p with hV
    have hpV : p ∈ V := mem_connectedComponentIn hp
    have hVo : IsOpen V := isOpen_comp hAc.isOpen_compl p
    have hVs : V ⊆ A.closedᶜ := connectedComponentIn_subset _ _
    have hVd : V ⊆ closure disc := fun x hx => by
      by_contra h1
      have h2 := connectedComponentIn_mono pole (compl_subset_compl.2 hAs) (outside_conn h1)
      rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq hx] at hn
      exact hn hpV
    have hVd' : V ⊆ disc := fun x hx => by
      obtain ⟨z, hz⟩ : ∃ z, pt z = x := ⟨_, pt_value fun e => pole_cdisc (e ▸ hVd hx)⟩
      subst hz
      have h1 : pt ⁻¹' V ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 (mem_cdisc.1 (hVd hw))
      have h2 := interior_maximal h1 (hVo.preimage OnePoint.continuous_coe) hx
      rw [interior_closedBall _ one_ne_zero] at h2
      exact ⟨z, h2, rfl⟩
    have hWo : IsOpen (half ∩ P ⁻¹' V) := (hPc.mono subset_closure).isOpen_inter_preimage N1_1.isOpen_half hVo
    refine no_island hg hS.hol hS.tip hH hF hseen hWo inter_subset_left ?_ ?_ ?_
    · obtain ⟨x, hx, e⟩ := hPb.surjOn (hVd' hpV)
      exact ⟨x, hx, by show P x ∈ V; rw [e]; exact hpV⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨-, h1⟩ ⟨b, hb, rfl⟩
      exact hVs h1 (hcm ▸ mem_image_of_mem f hb)
    · intro x hx
      have hxc : x ∈ closure half := closure_mono inter_subset_left hx
      have h1 : P x ∈ closure V := closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hw.2)
        (((hPc x hxc).mono (inter_subset_left.trans subset_closure)).mem_closure_image hx)
      by_cases h2 : P x ∈ V
      · obtain ⟨y, hy, e⟩ := hPb.surjOn (hVd' h2)
        obtain rfl : y = x := hPi (subset_closure hy) hxc e
        exact Or.inl ⟨hy, h2⟩
      · have h3 : P x ∈ A.closed := by
          by_contra h4
          obtain ⟨y, h5, h6⟩ := _root_.mem_closure_iff.1 h1 _ (isOpen_comp hAc.isOpen_compl (P x)) (mem_connectedComponentIn h4)
          apply h2
          rw [hV, connectedComponentIn_eq h6, ← connectedComponentIn_eq h5]
          exact mem_connectedComponentIn h4
        rw [hcm] at h3
        obtain ⟨b, hb, e⟩ := h3
        exact Or.inr ⟨b, hb, hPi (hg.maps (hsub hb)) hxc e⟩
  have hsX : X.start = f pole ∧ X.trace = f '' Y.trace := by
    obtain ⟨σ, hσ⟩ := exists_seen (hemb.cont.mono hYs) (hemb.inj.mono hYs)
    rw [hXe]; exact ⟨by rw [hσ.start, hY0.1], hσ.trace⟩
  refine ⟨?_, ⟨ordered_of hpm hAc hAn, (fill_of hpm hAc hAn hAp).symm, hAs, fun hK => ?_⟩, fun s => ?_, fun C hC =>
    hemb.inj.mono (disk_closed hC), ?_⟩
  · rw [hsX.1]
    show P (g pole) = _
    rw [hg.inf]; exact hPp
  · refine (trace_closed hpm).antisymm ?_
    rw [hcm, hsX.2, hF]
    refine image_mono (union_subset (iUnion₂_subset fun C hC => ?_) (rim_trace hpre))
    exact subset_closure.trans (hT.full hK C hC)
  · obtain ⟨σ, hσ⟩ := exists_seen (hPc.mono hg.sub) (hPi.mono hg.sub)
    obtain ⟨ρ, hρ⟩ := exists_seen (hemb.cont.mono (walk_closed s)) (hemb.inj.mono (walk_closed s))
    have hst : (A s).start = f (pt 0) := by
      show ((Z s).map f).start = _
      rw [hρ.start, (hpre.walk s).2.1, hY0.2.1]
    refine N7_3Fin.simple_join ?_ (hσ.simple.2 (geo_simple hg hS.tip)) (hρ.simple.2 (hpre.walk s).1) fun p hp hp' => ?_
    · refine Eq.trans ?_ hst.symm
      rw [hσ.finish]
      show _ = P (g (pt 0))
      rw [hg.tip]
    · rw [hσ.trace] at hp
      replace hp' : p ∈ f '' (Z s).trace := hρ.trace ▸ hp'
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨b, hb, e⟩ := hp'
      have hbc := walk_closed s hb
      have h1 : g b = x := hPi (hg.maps (hsub hbc)) (hg.sub hx) e
      have h2 : b = pt 0 := seen_tip hg (hseen hbc) (h1 ▸ hx)
      refine Eq.trans ?_ hst.symm
      rw [← e, h2]
  · rw [disks_eq hpm, disks_eq hpre]

end IGBlueprint.Lib.N47_2Fin
