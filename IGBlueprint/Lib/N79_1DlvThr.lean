import IGBlueprint.Lib.N79_1DlvTal
import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N79_1PosStaCod
import IGBlueprint.Lib.N79_1RulMovDsk
import IGBlueprint.Lib.N79_1RulWllCrv
import IGBlueprint.Lib.N79_1RulNeaDet

/-!
# Node 79.1, line 2 of a grown cut: the first visit of the outer edge, and landed lines of one field

`through_edge`: the first visit of the outer edge, read through the closed map. `landed_graph`: a landed line 2 of `J` is a landed curve in the closed gap of line 1,
since its initial pieces are (`StayStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlv

open IGBlueprint N79_1Rul
open IGBlueprint.Root79Tail (Grown Closes)
open IGBlueprint.Lib.N79_1Dln (run_cont)

variable {I J : AnnularCut} {A C : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

theorem read_lid (hc : Closes I J Φ Φc) (mI : 0 < I.modulus) (mJ : 0 < J.modulus) : MapsTo (read Φc) (lid J) (lid I) := by
  rw [lid_eq J mJ, lid_eq I mI]
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, hc.maps z hz, rfl⟩

theorem pole_lid (mJ : 0 < J.modulus) : pole ∉ lid J := by
  rw [lid_eq J mJ]
  rintro ⟨z, -, h⟩
  exact OnePoint.coe_ne_infty z h

theorem edge_closed (J : AnnularCut) : IsClosed (insert pole J.oneEdge) :=
  N5_2Fin.isClosed_insert_pole (isClosed_eq Complex.continuous_re continuous_const)

theorem edge_iff (hc : Closes I J Φ Φc) (mJ : 0 < J.modulus) {x : Sph} (hx : x ∈ lid J) : x ∈ J.oneEdge ↔ read Φc x ∈ I.oneEdge := by
  rw [lid_eq J mJ] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have h1 : ∀ (K : AnnularCut) (w : ℂ), pt w ∈ K.oneEdge ↔ w.re = K.modulus := fun K w => by
    constructor
    · rintro ⟨v, hv, e⟩; rw [← OnePoint.coe_injective e]; exact hv
    · intro h; exact ⟨w, h, rfl⟩
  rw [h1]
  show _ ↔ pt (Φc z) ∈ I.oneEdge
  rw [h1]; exact hc.edge z hz

/-- **The first visit of the outer edge, read through the closed map.** -/
theorem through_edge (hc : Closes I J Φ Φc) (mI : 0 < I.modulus) (mJ : 0 < J.modulus) {c : Curve} (h : c.trace ⊆ lid J) :
    (c.map (read Φc)).through I.oneEdge = (c.through J.oneEdge).map (read Φc) := by
  have hf := cont_lid hc mJ
  have e1 : c.through J.oneEdge = c.through (insert pole J.oneEdge) := IGBlueprint.Lib.N79_1PosSta.through_congr fun x hx =>
    ⟨fun h1 => Or.inr h1, fun h1 => h1.resolve_left fun h2 => pole_lid mJ (h2 ▸ h hx)⟩
  have e2 : (c.map (read Φc)).through I.oneEdge = (c.map (read Φc)).through (insert pole I.oneEdge) := IGBlueprint.Lib.N79_1PosSta.through_congr fun x hx => by
    refine ⟨fun h1 => Or.inr h1, fun h1 => h1.resolve_left fun h2 => pole_lid mI ?_⟩
    rw [N61_3Fin.map_trace (hf.mono h)] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← h2]; exact read_lid hc mI mJ (h hy)
  rw [e1, e2]
  refine N77_3Fin.Sup.through_map (K := lid J) (E := lid J) hf h (edge_closed J) (edge_closed I) (fun x hx => ?_) ?_
  · constructor
    · rintro (h1 | h1)
      · exact absurd (h1 ▸ hx) (pole_lid mJ)
      · exact Or.inr ((edge_iff hc mJ hx).1 h1)
    · rintro (h1 | h1)
      · exact absurd (h1 ▸ read_lid hc mI mJ hx) (pole_lid mI)
      · exact Or.inr ((edge_iff hc mJ hx).2 h1)
  · refine Subset.trans ?_ h
    rw [N6_3Fin.trace_through]
    exact image_mono (Icc_subset_Icc le_rfl (N15_3G1Cut.firstTime_mem _ _).2)

/-- A closed disk without `∞` is in the closed strip. -/
theorem disk_lid (mJ : 0 < J.modulus) {D : Chamber} {second : Bool} (hD : D ∈ J.disks C second) (h : pole ∉ closure D.U) : closure D.U ⊆ lid J := by
  intro x hx
  rw [lid_eq J mJ]
  obtain ⟨w, rfl, h1, h2⟩ := N79_1RulMov.disk_re hD hx fun h3 => h (h3 ▸ hx)
  exact ⟨w, ⟨h1, h2⟩, rfl⟩

/-- **A landed line 2 is a landed curve in the closed gap.** -/
theorem landed_graph {p : PairParameters} (mJ : 0 < J.modulus) {h : Fld J.window} {G : Curve} (hG : J.graphAt p h true G)
    (thin : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, G.run r ∉ J.base)
    (stay : ∀ L, J.lineBefore p h true L → L.trace ⊆ N79_1RulMov.lane J C true) : Landed J C G := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hG
  have off : ∀ t ∈ Ico (0 : ℝ) 1, G.run t ∉ J.oneEdge := fun t ht hm => by
    have := N15_3G1Cut.firstTime_le (⟨ht.1, ht.2.le⟩ : t ∈ Icc (0 : ℝ) 1) hm
    rw [g4] at this
    exact absurd ht.2 (not_lt.2 this)
  -- the points in the open strip
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, G.run t ∉ J.base → G.run t ∈ closure (pt '' J.gap C true) := fun t ht hb => by
    have ti : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hs : G.run t ∈ J.strip := ((g5 ⟨t, ti, rfl⟩).resolve_right (off t ⟨ht.1.le, ht.2⟩)).resolve_right hb
    have hL : J.lineBefore p h true (G.part 0 t) := by
      refine ⟨N4_5B.simple_part g1 le_rfl ht.1 ht.2.le, (N60_4Fin.part_start G 0 t).trans g2, ?_, ?_, IGBlueprint.Lib.N79_1RulWll.follows_part g1 g6 ht⟩
      · rw [N60_4Fin.part_finish]; exact hs
      · rw [N60_4Fin.part_tr G le_rfl ht.1.le ht.2.le]
        rintro _ ⟨r, hr, rfl⟩
        exact (g5 ⟨r, ⟨hr.1, hr.2.trans ht.2.le⟩, rfl⟩).resolve_right (off r ⟨hr.1, hr.2.trans_lt ht.2⟩)
    refine (stay _ hL ?_).1
    rw [N60_4Fin.part_tr G le_rfl ht.1.le ht.2.le]
    exact ⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩
  refine ⟨g1, g2, g3, g4, g5, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hc : IsClosed (G.run ⁻¹' closure (pt '' J.gap C true)) := isClosed_closure.preimage (run_cont G)
  have h1 : t ∈ closure (G.run ⁻¹' closure (pt '' J.gap C true)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases ht.2.lt_or_eq with h1 | h1
    · obtain ⟨r, hr, hb⟩ := thin t (min 1 (t + ε)) ht.1 (lt_min h1 (by linarith)) (min_le_left _ _)
      refine ⟨r, key r ⟨ht.1.trans_lt hr.1, hr.2.trans_le (min_le_left _ _)⟩ hb, ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hr.1)]
      linarith [hr.2.trans_le (min_le_right _ _)]
    · subst h1
      obtain ⟨r, hr, hb⟩ := thin (max 0 (1 - ε)) 1 (le_max_left _ _) (max_lt one_pos (by linarith)) le_rfl
      refine ⟨r, key r ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩ hb, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr.2)]
      linarith [(le_max_right _ _).trans_lt hr.1]
  rw [hc.closure_eq] at h1
  exact h1

end IGBlueprint.Lib.N79_1Dlv
