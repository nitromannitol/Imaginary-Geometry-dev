import IGBlueprint.Lib.N7_4FinYCD
import IGBlueprint.Lib.N8_1FinHit

/-!
# Node 7.4: a stage and its rest after a cut

`eta_cut`: the trace after the cut, read in the chart. `off_cut`: the whole path misses the ray `s.opp` exactly
when the rest does. `flank_seg`: the image of the flank lies on the first part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Drv loc pushed locs realPt_inj realPt_mem sign_ne sign_opp sign_sq)
open IGBlueprint.Lib.N6_4Fin (Al img)
open IGBlueprint.Lib.N8_4Fin (ss)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_2Fin (Pre Cuts)

variable {k : ℝ} {s : Side} {v : Word} {a d : Stage} {T : ℝ≥0}

/-- The trace after the time `T`, read in the chart, before the end. -/
theorem eta_cut (ha : Pre a) (hT : 0 < T) (hTl : (T : ℝ≥0∞) < a.life) (hc : Cuts a T d) {u : ℝ≥0}
    (hu : (u : ℝ≥0∞) ≤ d.life) : pt (a.η (T + u)) = a.zipChart T (pt (d.η u)) := by
  obtain ⟨c, hcG, hcW, hcη⟩ := ha.exists_full
  obtain ⟨b, hb, hbW, hbη⟩ := N8_2Fin.exists_rest hcG hT
  have h1 : InteractingSLE.IsGeneratingTrace d.W u d.η := hc.pre.gen.1.mono hu
  have h2 : InteractingSLE.IsGeneratingTrace b.W u b.η := hb.1.1.mono (by rw [hb.2.1]; exact le_top)
  have h3 : d.η u = b.η u := h1.eq_of_le (InteractingSLE.Sec7.IsGeneratingTrace.congr_lt h2 fun r hr => by
    rw [hc.drv, hbW, hcW]) hc.pre.cont.continuousOn hc.pre.zero le_rfl
  have h4 : ((T + u : ℝ≥0) : ℝ≥0∞) ≤ a.life := by
    rw [ENNReal.coe_add, add_comm]
    rw [hc.life] at hu
    exact (add_le_add hu le_rfl).trans (tsub_add_cancel_of_le hTl.le).le
  rw [h3, ← hcη _ h4, hbη, N8_2Fin.zip_W hcW]

/-- The points of the rest. -/
theorem rest_pt (hd : Pre d) {p : Sph} (hp : p ∈ d.path.trace) :
    p = pole ∨ ∃ u : ℝ≥0, (u : ℝ≥0∞) ≤ d.life ∧ p = pt (d.η u) := by
  by_cases h : d.path.finish = p
  · rw [N6_3Fin.path_finish_eq hd.gen] at h
    unfold Stage.endPoint at h
    split_ifs at h with hl
    · exact .inl h.symm
    · exact .inr ⟨_, (ENNReal.coe_toNNReal hl).le, h.symm⟩
  · obtain ⟨t, h1, h2⟩ := N8_1Fin.mem_trace_path hd.gen hp h
    exact .inr ⟨t, h1.le, h2.symm⟩

theorem cut_trace (hc : Cuts a T d) : (a.segment T).finish = (d.path.map (a.zipChart T)).start ∧
    a.path.trace = (a.segment T).trace ∪ a.zipChart T '' d.path.trace := by
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hc.tail.1 hc.cont
  have hj : (a.segment T).finish = (d.path.map (a.zipChart T)).start := by
    rw [m1, hc.tip, hc.tail.2]
  exact ⟨hj, by rw [hc.path, N7_3Fin.trace_join hj, m3]⟩

/-- **The rest meets the first part only at its start.** -/
theorem rest_meet (hr : N42_1Fin.Reg v a) (ha : Pre a) (hT : 0 < T) (hTl : (T : ℝ≥0∞) < a.life) (hc : Cuts a T d)
    {p : Sph} (hp : p ∈ d.path.trace) (hm : a.zipChart T p ∈ (a.segment T).trace) : p = pt 0 := by
  have hP := zip_pre hr ha.cont hT hTl
  obtain ⟨t, ht, e⟩ := (N10_7Fin.mem_seg hr.gen).1 hm
  rcases rest_pt hc.pre hp with rfl | ⟨u, hu, rfl⟩
  · rw [hP.inf] at e
    exact absurd e (OnePoint.coe_ne_infty _)
  · rw [← eta_cut ha hT hTl hc hu] at e
    have h4 : ((T + u : ℝ≥0) : ℝ≥0∞) ≤ a.life := by
      rw [ENNReal.coe_add, add_comm]
      rw [hc.life] at hu
      exact (add_le_add hu le_rfl).trans (tsub_add_cancel_of_le hTl.le).le
    have h3 := hr.inj ((ENNReal.coe_le_coe.2 ht).trans hTl.le) h4 (LiftedFuture.pt_injective e)
    have h5 : u = 0 := by
      have : T + u ≤ T + 0 := by rw [← h3, add_zero]; exact ht
      exact le_antisymm (le_of_add_le_add_left this) bot_le
    rw [h5, hc.pre.gen.1.1]

/-- **The path misses the ray exactly when the rest does.** -/
theorem off_cut (hr : N42_1Fin.Reg v a) (ha : Pre a) (hT : 0 < T) (hTl : (T : ℝ≥0∞) < a.life) (hc : Cuts a T d)
    (e : Side) (hoff : Disjoint (a.segment T).trace e.physicalRay) :
    Disjoint a.path.trace e.physicalRay ↔ Disjoint d.path.trace e.physicalRay := by
  have hP := zip_pre hr ha.cont hT hTl
  have hG := hr.geo hT hTl.le
  obtain ⟨hj, hA⟩ := cut_trace hc
  constructor
  · intro h
    refine disjoint_left.2 ?_
    rintro _ hp ⟨x, hx, rfl⟩
    rcases hG.bd e x hx with h1 | ⟨y, hy, h1⟩
    · have h2 := rest_meet hr ha hT hTl hc hp h1
      rw [← N7_3Fin.realPt_zero] at h2
      exact N42_1Fin.ray_ne hx (realPt_inj h2)
    · exact disjoint_left.1 h (by rw [hA]; exact Or.inr ⟨_, hp, h1⟩) ⟨y, hy, rfl⟩
  · intro h
    rw [hA]
    refine disjoint_union_left.2 ⟨hoff, disjoint_left.2 ?_⟩
    rintro _ ⟨p, hp, rfl⟩ ⟨y, hy, hq⟩
    rcases N7_3Fin.closed_cases (hc.tail.1 hp) with h1 | h1 | ⟨x, rfl⟩
    · exact N7_3Fin.realPt_not_half y (hq ▸ hP.up h1)
    · rw [h1, hP.inf] at hq
      exact OnePoint.coe_ne_infty _ hq
    · rcases lt_trichotomy (e.sign * x) 0 with h2 | h2 | h2
      · rcases hG.bd e.opp x (by show 0 < e.opp.sign * x; rw [sign_opp]; linarith) with h3 | ⟨z, hz, h3⟩
        · exact disjoint_left.1 hoff h3 ⟨y, hy, hq⟩
        · have h4 := realPt_inj (h3.symm.trans hq.symm)
          have h5 : 0 < e.opp.sign * z := hz
          have h6 : 0 < e.sign * y := hy
          rw [h4, sign_opp] at h5
          linarith
      · rw [(mul_eq_zero.1 h2).resolve_left (sign_ne e), N7_3Fin.realPt_zero, hG.tip] at hq
        exact disjoint_left.1 hoff (N7_3Fin.finish_mem _) ⟨y, hy, hq⟩
      · exact disjoint_left.1 h hp ⟨x, h2, rfl⟩

end IGBlueprint.Lib.N7_4Fin
