import IGBlueprint.Lib.N11_4SqgA
import IGBlueprint.Lib.N11_4SraPair
import IGBlueprint.Lib.N11_4RdmFlank
import IGBlueprint.Lib.N11_4WlkFlkSet
import IGBlueprint.Lib.N11_4GeoArcs
import IGBlueprint.Lib.N10_9CpFin
import IGBlueprint.Lib.N7_3FinPiece

/-! # Node 11.4, `HullStepA`: the families of arcs of the first end

`famX_ok`, `ray_ok`, `famY_ok`: they are compact, and their members are simple arcs in the closed half plane. -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Sra
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Sde

attribute [-instance] curveTopology

variable {J : Junction} {i : Bool} {s : Side}

/-- Compact, and all members simple arcs in the closed half plane. -/
def Fam (K : Set Curve) : Prop := compactCurves K ∧ ∀ c ∈ K, c.Simple ∧ c.trace ⊆ closure half

theorem moved_trace (e : End) (m : ℝ) (c : Curve) : (movedTo e m c).trace = dilation (Real.exp (e.sign * m)) '' c.trace :=
  N7_1C.trace_map _ (N17_2Rev.continuous_dilation (Real.exp_pos _))

theorem famX_ok (hJ : J.OK) : Fam (famX J) := by
  obtain ⟨h1, h2⟩ := hJ.central.midCompact J.i
  refine ⟨N10_9Fin.compact_curves ((N11_4Ar.isCompact_of_compactCurves h1).image
    (N17_2Chart.continuous_mapCurve (N17_2Rev.continuous_dilation (Real.exp_pos _)))), ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨a, b, -⟩ := h2 c hc
  refine ⟨N6_5.simple_map_dilation a (Real.exp_pos _), ?_⟩
  rw [moved_trace]
  rintro _ ⟨q, hq, rfl⟩
  exact N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) (subset_closure (b hq))

/-- The middle arcs lie in the open half plane. -/
theorem famX_half (hJ : J.OK) {c : Curve} (hc : c ∈ famX J) : c.trace ⊆ half := by
  obtain ⟨c, hc, rfl⟩ := hc
  rw [moved_trace]
  rintro _ ⟨q, hq, rfl⟩
  exact N6_5.dilation_mapsTo_half (Real.exp_pos _) (((hJ.central.midCompact J.i).2 c hc).2.1 hq)

theorem one_ok {c : Curve} (h1 : c.Simple) (h2 : c.trace ⊆ closure half) : Fam {c} :=
  ⟨N10_9Fin.compact_curves isCompact_singleton, fun _ h => by rw [mem_singleton_iff.1 h]; exact ⟨h1, h2⟩⟩

theorem none_ok : Fam ∅ := ⟨N10_9Fin.compact_curves isCompact_empty, fun _ h => absurd h (notMem_empty _)⟩

/-- The wall lies off the open half plane. -/
theorem ray_off (s : Side) : (alongRay s).trace ⊆ closure half \ half := by
  rw [N7_3Fin.alongRay_trace]
  rintro _ (rfl | ⟨x, -, rfl⟩)
  · exact ⟨(other_cap .bottom 0).1, not_half_pole⟩
  · refine ⟨N4_5.pt_mem_closure_half (by simp), fun h => ?_⟩
    have := (N11_4FrD.half_eq (x : ℂ)).1 h
    simp at this

theorem rayArc_off (J : Junction) (s : Side) : (rayArc J s).trace ⊆ closure half \ half := by
  refine (IGBlueprint.R11w.Rdm.through_sub _ _).trans ?_
  rw [N11_4Rdn.trace_outward]
  exact ray_off s

theorem rayArc_simple (J : Junction) (s : Side) : (rayArc J s).Simple := by
  set z := J.e.outward (alongRay s) with hz
  have h1 : z.Simple := N11_4Rdn.simple_outward _ (N7_3Fin.alongRay_simple s)
  have h2 : z.start = J.e.turn (pt 0) :=
    (N11_4Rdn.outward_ends ⟨N14_1.alongRay_start s, N14_1.alongRay_finish s, fun _ h => (ray_off s h).1⟩).1
  have hc := N11_3Fin.run_cont z
  obtain ⟨x, hx, -, a2, a3⟩ := N11_3Fin.seg_through hc N11_3Fin.I0 N11_3Fin.I1 (N14_1.isClosed_atLevel (J.e.sign * -(20 * J.L)))
  simp only [sub_zero, one_mul, zero_add] at a2 a3
  have h3 : rayArc J s = N11_3Fin.seg z.run 0 x := by
    rw [← a3, ← N11_3Fin.seg_run z]; rfl
  have hx0 : 0 < x := by
    refine lt_of_le_of_ne hx.1 fun h => ?_
    rw [← h] at a2
    have h4 : J.e.turn (pt 0) ∈ atLevel (J.e.sign * -(20 * J.L)) := h2 ▸ a2 one_pos
    cases h5 : J.e
    · rw [h5] at h4; exact h4.2 (Or.inl rfl)
    · rw [h5] at h4; exact h4.1 (Or.inl N33_1Fin.exchange_zero)
  have h6 := N11_3Fin.seg_seg z.run 0 x 0 1
  rw [show (0 : ℝ) + (x - 0) * 0 = 0 by ring, show (0 : ℝ) + (x - 0) * 1 = x by ring] at h6
  rw [h3, ← h6]
  refine N11_4Rdn.simple_seg' (N11_3Fin.seg_cont hc N11_3Fin.I0 hx) fun u hu v hv e => ?_
  have := h1 (N11_3Fin.mid_mem N11_3Fin.I0 hx hu) (N11_3Fin.mid_mem N11_3Fin.I0 hx hv) e
  exact mul_left_cancel₀ (sub_ne_zero.2 hx0.ne') (add_left_cancel this)

theorem ray_ok (J : Junction) (s : Side) : Fam {rayArc J s} := one_ok (rayArc_simple J s) fun _ h => (rayArc_off J s h).1

theorem famY_box (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) : Fam (J.edge J.h s).K := by
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := (hJ.models.edgeBox J.h s hs).valid
  obtain ⟨h1, -⟩ := (hJ.models.edgeBox J.h s hs).valid
  refine ⟨h7, fun c hc => ⟨(h8 c hc).1, (h8 c hc).2.2.2.trans ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact subset_closure (h1.2.2 ⟨z, hz.1.1, rfl⟩)

theorem famY_twin (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) : Fam {c ∈ J.edgeK J.h s | c.trace ⊆ closure half} := by
  obtain ⟨h1, h2⟩ := hJ.central.edgeCompact J.h s hs
  exact ⟨N10_9Fin.compact_curves ((N11_4Ar.isCompact_of_compactCurves h1).inter_right (N17_2Chart.isClosed_traceIn isClosed_closure)),
    fun c hc => ⟨(h2 c hc.1).1, hc.2⟩⟩

end IGBlueprint.Lib.N11_4Sra
