import IGBlueprint.Lib.N53_1FinETop
import IGBlueprint.Lib.N51_1FinTreFwd

/-!
# Node 53.1, `CutStep`: the stop of the chord at a label

`A` is the filling of a cell, `b` its chord, `Q` the change of time of the projection, `q` a label off the chord. `Lab.stop_mem`: the chord loses the label at a
time of `(0, 1)`. `Lab.first`: this is the image of the first visit of the filling. `Lab.born`: the component of the label is born at this time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N48_4Fin (Chd pole_mem after)
open IGBlueprint.Lib.N51_1Fin.Tre (trace_past)

variable {A b : Curve} {Q : ℝ → ℝ} {q : ℂ} {s t : ℝ}

/-- The filling of a cell, its chord, and a label off the chord. -/
structure Lab (A b : Curve) (Q : ℝ → ℝ) (q : ℂ) : Prop where
  chd : Chd b
  prj : Prj A b pole 1 Q
  fil : A.fillsBefore half pole
  full : A.trace = closure half
  mem : q ∈ H
  off : pt q ∉ b.trace

/-- The set of the times at which a component is not yet lost is open. -/
theorem keep (hb : pole ∉ Past b t) {x : Sph} (ht : t ∈ Icc (0:ℝ) 1) (ht1 : t < 1) (hx : x ∈ Sv (Past b t) pole) :
    ∃ u ∈ Ioo t 1, x ∈ Sv (Past b u) pole := by
  have hc := exists_cell (isClosed_past b t) pole_mem hb
  obtain ⟨u₀, hu₀, hpu⟩ : ∃ u₀ ∈ Ioo t 1, pole ∉ Past b u₀ := by
    have h1 : b.run ⁻¹' {pole}ᶜ ∈ 𝓝 t := (N36_2Fin.cont b).continuousAt.preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds fun e => hb ⟨t, ⟨ht.1, le_rfl⟩, e⟩)
    obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨u, u1, u2⟩ := exists_between (lt_min ht1 (show t < t + ε by linarith))
    refine ⟨u, ⟨u1, u2.trans_le (min_le_left _ _)⟩, ?_⟩
    rintro ⟨r, hr, e⟩
    rcases le_or_gt r t with h | h
    · exact hb ⟨r, ⟨hr.1, h⟩, e⟩
    · refine hε (a := r) ?_ e
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.2, u2.trans_le (min_le_right _ _)]
  have hc₀ := exists_cell (isClosed_past b u₀) pole_mem hpu
  obtain ⟨z, hz⟩ := hc₀.nonempty
  have hzt : z ∈ Sv (Past b t) pole := sv_anti (isClosed_past b t) (isClosed_past b u₀) (past_mono b hu₀.1.le) pole_mem hz
  -- a path in the component
  have hpc : IsPathConnected (Sv (Past b t) pole) := by
    have h1 : pt '' (pt ⁻¹' Sv (Past b t) pole) = Sv (Past b t) pole := image_preimage_eq_of_subset fun y hy => by
      obtain ⟨w, -, e⟩ := (hc.sub hy).1; exact ⟨w, e⟩
    have h2 : IsOpen (pt ⁻¹' Sv (Past b t) pole) := (hc.isOpen (isClosed_past b t)).preimage OnePoint.continuous_coe
    have h3 : IsConnected (pt ⁻¹' Sv (Past b t) pole) := by
      refine ⟨?_, OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 (by rw [show OnePoint.some '' (pt ⁻¹' _) = _ from h1]; exact hc.conn)⟩
      obtain ⟨y, hy⟩ := hc.nonempty
      obtain ⟨w, -, rfl⟩ := (hc.sub hy).1; exact ⟨w, hy⟩
    rw [← h1]
    exact ((h2.isConnected_iff_isPathConnected).1 h3).image OnePoint.continuous_coe
  obtain ⟨γ, hγ⟩ := hpc.joinedIn z hzt x hx
  have hL : IsClosed (range γ) := (isCompact_range γ.continuous).isClosed
  have h1 : b.run ⁻¹' (range γ)ᶜ ∈ 𝓝 t := (N36_2Fin.cont b).continuousAt.preimage_mem_nhds
    (hL.isOpen_compl.mem_nhds (by rintro ⟨r, e⟩; exact (hc.sub (hγ r)).2 ⟨t, ⟨ht.1, le_rfl⟩, e.symm⟩))
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨u, u1, u2⟩ := exists_between (lt_min hu₀.1 (show t < t + ε by linarith))
  have hu : u < u₀ := u2.trans_le (min_le_left _ _)
  have hcu := exists_cell (isClosed_past b u) pole_mem fun h => hpu (past_mono b hu.le h)
  have hzu : z ∈ Sv (Past b u) pole := sv_anti (isClosed_past b u) (isClosed_past b u₀) (past_mono b hu.le) pole_mem hz
  refine ⟨u, ⟨u1, hu.trans hu₀.2⟩, ?_⟩
  rw [hcu.comp_eq hzu]
  refine (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ ?_ ⟨1, γ.target⟩
  rintro _ ⟨r, rfl⟩
  refine ⟨(hc.sub (hγ r)).1, ?_⟩
  rintro ⟨y, hy, e⟩
  rcases le_or_gt y t with h | h
  · exact (hc.sub (hγ r)).2 ⟨y, ⟨hy.1, h⟩, e⟩
  · refine hε (a := y) ?_ ⟨r, e.symm⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.2, u2.trans_le (min_le_right _ _)]

namespace Lab

theorem surv (b : Curve) (ht : t ∈ Icc (0:ℝ) 1) : b.survivor half pole t = Sv (Past b t) pole := by
  show activeRegion half pole (b.part 0 t).trace = _
  rw [trace_past b ht]

variable (L : Lab A b Q q)
include L

theorem half_mem' : pt q ∈ half := ⟨q, L.mem, rfl⟩

theorem pole_offb (ht : t < 1) : pole ∉ Past b t := by
  rintro ⟨r, hr, e⟩; exact L.chd.fn' r ⟨hr.1, hr.2.trans_lt ht⟩ e

/-- The first visit of the filling. -/
theorem exists_first : ∃ s ∈ Icc (0:ℝ) 1, A.run s = pt q ∧ ∀ r ∈ Ico (0:ℝ) s, A.run r ≠ pt q := by
  have h1 : pt q ∈ A.trace := by rw [L.full]; exact subset_closure L.half_mem'
  obtain ⟨h2, h3⟩ := N17_2Step.firstTime_spec h1
  exact ⟨_, h2, h3, fun r hr e => absurd (N16_1Fin.firstTime_le ⟨hr.1, hr.2.le.trans h2.2⟩ e) (not_le.2 hr.2)⟩

omit L in
/-- The times at which the label is lost. -/
theorem lost_ne : {t ∈ Icc (0:ℝ) 1 | pt q ∉ b.survivor half pole t} = {t ∈ Icc (0:ℝ) 1 | pt q ∉ Sv (Past b t) pole} := by
  ext t
  exact and_congr_right fun ht => by rw [surv b ht]

theorem visited_lost {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (e : A.run s = pt q) : s < 1 ∧ pt q ∉ Sv (Past b (Q s)) pole := by
  constructor
  · refine lt_of_le_of_ne hs.2 fun h => ?_
    rw [h, L.prj.at_] at e
    exact OnePoint.infty_ne_coe _ e
  · rw [← L.prj.sv s hs]
    exact fun h => (sv_off h).2 ⟨s, ⟨hs.1, le_rfl⟩, e⟩

theorem Q_lt {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hs1 : s < 1) : Q s < 1 := by
  refine lt_of_le_of_ne (L.prj.mapsQ hs).2 fun h => ?_
  have h1 := exists_cell (isClosed_past A s) pole_mem (L.prj.not_mem hs1)
  rw [L.prj.sv s hs, h, sv_empty (show pole ∈ Past b 1 from ⟨1, ⟨zero_le_one, le_rfl⟩, L.chd.fn⟩)] at h1
  exact not_nonempty_empty h1.nonempty

/-- **The stop.** -/
theorem stop_spec : b.loses q ∈ Ioo (0:ℝ) 1 ∧ pt q ∉ Sv (Past b (b.loses q)) pole ∧ ∀ t ∈ Ico 0 (b.loses q), pt q ∈ Sv (Past b t) pole := by
  obtain ⟨s, hs, e, -⟩ := L.exists_first
  obtain ⟨s1, h1⟩ := L.visited_lost hs e
  set E := {t ∈ Icc (0:ℝ) 1 | pt q ∉ Sv (Past b t) pole} with hE
  have e1 : b.loses q = sInf E := congrArg sInf lost_ne
  have hbd : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
  have hsE : Q s ∈ E := ⟨L.prj.mapsQ hs, h1⟩
  have hlt : sInf E < 1 := (csInf_le hbd hsE).trans_lt (L.Q_lt hs s1)
  have h0 : 0 ≤ sInf E := le_csInf ⟨_, hsE⟩ fun t ht => ht.1.1
  have h2 : pt q ∉ Sv (Past b (sInf E)) pole := fun h => by
    obtain ⟨u, hu, hu'⟩ := keep (L.pole_offb hlt) ⟨h0, hlt.le⟩ hlt h
    refine absurd (le_csInf ⟨_, hsE⟩ fun t ht => ?_) (not_le.2 hu.1)
    by_contra hn
    exact ht.2 (sv_anti (isClosed_past b t) (isClosed_past b u) (past_mono b (not_le.1 hn).le) pole_mem hu')
  have h3 : ∀ t ∈ Ico 0 (sInf E), pt q ∈ Sv (Past b t) pole := fun t ht => by
    by_contra hn
    exact absurd (csInf_le hbd (⟨⟨ht.1, (ht.2.trans hlt).le⟩, hn⟩ : t ∈ E)) (not_le.2 ht.2)
  rw [e1]
  refine ⟨⟨lt_of_le_of_ne h0 fun h => h2 ?_, hlt⟩, h2, h3⟩
  -- nothing is lost at the time zero
  have e2 : Past b (sInf E) = {pt 0} := by
    rw [← h]; unfold Past; rw [Icc_self, image_singleton, L.chd.st]
  have e3 : half \ Past b (sInf E) = half := by
    rw [e2]; exact sdiff_singleton_eq_self (by rintro ⟨w, hw, e⟩; rw [OnePoint.coe_injective e] at hw; exact lt_irrefl (0:ℝ) hw)
  have hc := exists_cell (isClosed_past b (sInf E)) pole_mem (L.pole_offb hlt)
  obtain ⟨z, hz, ez⟩ := hc.comp
  rw [ez, e3]
  refine IsPreconnected.subset_connectedComponentIn ?_ (hc.sub hz).1 subset_rfl L.half_mem'
  exact (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

theorem stop_I : b.loses q ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self L.stop_spec.1

/-- **The stop is the image of the first visit.** -/
theorem first {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (e : A.run s = pt q) (hf : ∀ r ∈ Ico (0:ℝ) s, A.run r ≠ pt q) : Q s = b.loses q := by
  obtain ⟨h1, h2, h3⟩ := L.stop_spec
  obtain ⟨s1, h4⟩ := L.visited_lost hs e
  have h5 : b.loses q ≤ Q s := by
    by_contra hn
    exact h4 (h3 _ ⟨(L.prj.mapsQ hs).1, not_le.1 hn⟩)
  obtain ⟨r, hr, hrQ⟩ : b.loses q ∈ Q '' Icc 0 1 := L.prj.img.symm ▸ L.stop_I
  rcases le_or_gt s r with h | h
  · exact le_antisymm (hrQ ▸ L.prj.mono hs hr h) h5
  rw [← hrQ]
  have hr1 : r < 1 := h.trans s1
  have hcr := exists_cell (isClosed_past A r) pole_mem (L.prj.not_mem hr1)
  have hcs := exists_cell (isClosed_past A s) pole_mem (L.prj.not_mem s1)
  have h6 : pt q ∉ Sv (Past A r) pole := by rw [L.prj.sv r hr, hrQ]; exact h2
  have h7 : pt q ∈ half \ Past A r := ⟨L.half_mem', by rintro ⟨x, hx, e'⟩; exact hf x ⟨hx.1, hx.2.trans_lt h⟩ e'⟩
  have e1 : A.remaining half r = half \ Past A r := by unfold Curve.remaining; rw [trace_past A hr]
  have e2 : A.survivor half pole r = Sv (Past A r) pole := by
    show activeRegion half pole (A.part 0 r).trace = _
    rw [trace_past A hr]
  have h8 := L.fil r ⟨hr.1, hr1⟩ (connectedComponentIn (half \ Past A r) (pt q)) (by rw [e1]; exact ⟨_, h7, rfl⟩) (by
    rw [e2]; exact fun h' => h6 (h' ▸ mem_connectedComponentIn h7))
  rw [e2] at h8
  have h9 : s ≤ A.firstIn (Sv (Past A r) pole) := by
    refine le_trans ?_ h8
    exact le_csSup ⟨1, fun x hx => hx.1.2⟩ ⟨hs, by rw [e]; exact mem_connectedComponentIn h7⟩
  have h10 : Sv (Past A r) pole ⊆ half \ Past A s := fun x hx => by
    refine ⟨(hcr.sub hx).1, ?_⟩
    rintro ⟨y, hy, rfl⟩
    have h11 : s ≤ y := h9.trans (csInf_le ⟨0, fun x hx => hx.1.1⟩ ⟨⟨hy.1, hy.2.trans hs.2⟩, hx⟩)
    have h12 : y = s := le_antisymm hy.2 h11
    rw [h12, e] at hx; exact h6 hx
  refine (L.prj.inj s hs r hr).2 ((sv_anti (isClosed_past A r) (isClosed_past A s) (past_mono A h.le) pole_mem).antisymm ?_)
  obtain ⟨z, hz⟩ := hcs.nonempty
  rw [hcs.comp_eq hz]
  exact hcr.conn.subset_connectedComponentIn (sv_anti (isClosed_past A r) (isClosed_past A s) (past_mono A h.le) pole_mem hz) h10

/-- **The component of the label is born at the stop.** -/
theorem born : (b.part 0 (b.loses q)).detachedAt q ∧ b.born ((b.part 0 (b.loses q)).atPoint q) (b.loses q) := by
  obtain ⟨h1, h2, h3⟩ := L.stop_spec
  set σ := b.loses q
  have hσ := L.stop_I
  have e1 : (b.part 0 σ).trace = Past b σ := trace_past b hσ
  have h4 : pt q ∉ Past b σ := by
    rintro ⟨r, hr, e⟩; exact L.off ⟨r, ⟨hr.1, hr.2.trans hσ.2⟩, e⟩
  have hq : pt q ∈ half \ Past b σ := ⟨L.half_mem', h4⟩
  obtain ⟨V, k1, k2, k3, k4, k5, k6⟩ := pocket L.chd hσ L.half_mem' h4 h2
  have hfr : frontier V ⊆ Past b σ := fun x hx => by
    rw [k1.frontier_eq] at hx; exact (k6 hx.1).resolve_left hx.2
  have hV : connectedComponentIn (half \ Past b σ) (pt q) = V := by
    refine Subset.antisymm ?_ (k2.isPreconnected.subset_connectedComponentIn k3 fun x hx => ⟨k4 hx, disjoint_left.1 k5 hx⟩)
    exact N29_8Lens.sub_of_frontier isPreconnected_connectedComponentIn ⟨_, mem_connectedComponentIn hq, k3⟩
      (disjoint_left.2 fun x hx h => (connectedComponentIn_subset _ _ hx).2 (hfr h))
  have hc := exists_cell (isClosed_past b σ) pole_mem (L.pole_offb h1.2)
  have hdis : Disjoint V (Sv (Past b σ) pole) := disjoint_left.2 fun x hx hx' => h2 (by
    rw [hc.comp_eq hx']
    exact k2.isPreconnected.subset_connectedComponentIn (F := half \ Past b σ) hx (fun y hy => ⟨k4 hy, disjoint_left.1 k5 hy⟩) k3)
  have hcl : Disjoint V (closure (Sv (Past b σ) pole)) := hdis.closure_right k1
  have hpV : pole ∉ closure V := fun h => by
    rcases k6 h with h | h
    · exact disjoint_left.1 hcl h hc.mem_closure
    · exact L.pole_offb h1.2 h
  have eV : (b.part 0 σ).atPoint q = V := by unfold Curve.atPoint; rw [e1, hV]
  have eV' : (b.part 0 σ).offCell q = V := by unfold Curve.offCell; rw [e1, hV]
  have hmiss : Disjoint V b.trace := by
    rw [disjoint_left]
    rintro _ hx ⟨r, hr, rfl⟩
    rcases le_or_gt r σ with h | h
    · exact disjoint_left.1 k5 hx ⟨r, ⟨hr.1, h⟩, rfl⟩
    · obtain ⟨s, hs, es⟩ : σ ∈ Q '' Icc 0 1 := L.prj.img.symm ▸ hσ
      obtain ⟨τ, hτ, rfl⟩ : r ∈ Q '' Icc 0 1 := L.prj.img.symm ▸ hr
      have h5 := after L.prj hs hτ (show Q s < Q τ by rw [es]; exact h)
      rw [L.prj.sv s hs, es] at h5
      exact disjoint_left.1 hcl hx h5
  refine ⟨⟨by rw [e1]; exact hq, by rw [eV']; exact hpV⟩, ?_⟩
  rw [eV]
  refine ⟨h1, ⟨pt q, ⟨L.half_mem', L.off⟩, ?_⟩, ⟨pt q, by rw [e1]; exact hq, by rw [e1, hV]⟩, hpV, by rw [e1]; exact hfr, fun s hs => ?_⟩
  · refine (k2.isPreconnected.subset_connectedComponentIn (F := half \ b.trace) k3 fun x hx => ⟨k4 hx, disjoint_left.1 hmiss hx⟩).antisymm ?_
    rw [← hV]
    exact connectedComponentIn_mono _ fun x hx => ⟨hx.1, by rintro ⟨r, hr, e⟩; exact hx.2 ⟨r, ⟨hr.1, hr.2.trans hσ.2⟩, e⟩⟩
  · have hsI : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, (hs.2.trans h1.2).le⟩
    have hcs := exists_cell (isClosed_past b s) pole_mem (L.pole_offb (hs.2.trans h1.2))
    rw [surv b hsI, hcs.comp_eq (h3 s hs)]
    exact k2.isPreconnected.subset_connectedComponentIn (F := half \ Past b s) k3 fun x hx => ⟨k4 hx, fun h => disjoint_left.1 k5 hx (past_mono b hs.2.le h)⟩

end Lab

end IGBlueprint.Lib.N53_1Fin
