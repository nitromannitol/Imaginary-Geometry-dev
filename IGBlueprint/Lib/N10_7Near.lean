import IGBlueprint.Lib.N10_7Connector
import IGBlueprint.Lib.N10_7WalkTrace

/-!
# The first walk near a set

The chart of the incident pocket of a middle arc keeps the physical ray of its side, so the
pieces of the first walk which sample no stage lie on that ray. Hence off the ray the first
walk meets a set only through its stochastic pieces.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N10_7
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass

theorem disjoint_middle_physicalRay {M : Curve} (hm : Middle M) (s : Side) :
    Disjoint M.trace s.physicalRay := by
  rw [disjoint_left]
  rintro p hp ⟨x, hx, rfl⟩
  have hx0 : x ≠ 0 := fun h => by
    subst h
    exact lt_irrefl (0 : ℝ) (by simpa [Side.ray] using hx)
  rcases N5_2.trace_open_or_endpoint M hp with ho | he
  · exact N8_2PocketTop.realPt_notMem_half _ (hm.2.2 ho)
  · rcases he with h0 | h1
    · have e : ((x : ℝ) : ℂ) = 0 := OnePoint.coe_injective (h0.trans hm.1.1)
      exact hx0 (by exact_mod_cast e)
    · exact OnePoint.coe_ne_infty _ ((show realPt x = M.finish from h1).trans hm.1.2.1)

/-- The disk chart keeps the starting point and the closed physical ray of its side. -/
theorem disk_chart_ray {r : SideRun} (hM : Middle r.M) :
    r.disk.chart (pt 0) = pt 0 ∧
      r.disk.chart '' closure r.s.physicalRay ⊆ closure r.s.physicalRay := by
  obtain ⟨_, _, hside, hbase, _, _, hentry, _⟩ :=
    N7_3ActiveStep.full_ray_pocket_ext (c := r.M) (s := r.s) hM.2.1 hM.1
      (disjoint_middle_physicalRay hM r.s)
  have himage : r.disk.chart '' r.s.physicalRay = r.s.physicalRay := by
    have h : (incident r.M r.s.sign).chart '' (incident r.M r.s.sign).side.physicalRay =
        r.s.physicalRay := hbase
    rwa [hside] at h
  refine ⟨hentry, ?_⟩
  have hsub : closure r.s.physicalRay ⊆ closure half := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, -, rfl⟩
    exact N7_4.linePiece_trace_sub_closure_half x x (by
      rw [N7_4.linePiece_trace]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)
  have hc : ContinuousOn r.disk.chart (closure half) :=
    N8_2Pocket.continuousOn_incident hM r.s
  exact (hc.mono hsub).image_closure.trans (closure_mono himage.subset)

theorem used_first_done {r : SideRun} {h : HField} {n : ℕ} (hu : r.used h (false, n)) :
    ((r.up h).cursor n).done = false :=
  Bool.eq_false_iff.2 (Nat.notMem_of_lt_sInf (show n < (r.up h).length from hu))

/-- A piece of the first walk which samples no stage lies on the physical ray. -/
theorem nonstochastic_first_piece {r : SideRun} {h : HField} (hM : Middle r.M)
    (hf : WalkFacts r h) {n : ℕ} (hu : r.used h (false, n))
    (hns : ¬ r.stochastic h (false, n)) :
    (r.piece h (false, n)).trace ⊆ closure r.s.physicalRay := by
  have hnr : ¬ ((r.up h).cursor n).w.ready := fun hw => hns ⟨hu, hw⟩
  have hseg : (segment (r.up h) n).trace ⊆ closure r.s.physicalRay :=
    connector_segment_trace (r.up h) (hf.up_geom n) (hf.up_geom (n + 1))
      (used_first_done hu) hnr
  have hsub : closure r.s.physicalRay ⊆ closure half := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, -, rfl⟩
    exact N7_4.linePiece_trace_sub_closure_half x x (by
      rw [N7_4.linePiece_trace]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)
  have hc : ContinuousOn r.disk.chart (closure half) :=
    N8_2Pocket.continuousOn_incident hM r.s
  show ((segment (r.up h) n).map r.disk.chart).trace ⊆ _
  rw [curve_trace_map isClosed_closure.isCompact hc (hseg.trans hsub)]
  exact (image_mono hseg).trans (disk_chart_ray hM).2

/-- Off the physical ray the first walk meets `U` only in stochastic pieces which do. -/
theorem first_trace_of_pieces {r : SideRun} {h : HField} (hM : Middle r.M)
    (hf : WalkFacts r h) (U : Set Sph) (V : Set Sph)
    (hV : ∀ m, r.stochastic h (false, m) →
      (r.piece h (false, m)).trace ∩ U ⊆ V) :
    (r.all h).1.trace ∩ U ⊆ V ∪ closure r.s.physicalRay := by
  rintro z ⟨hz, hzU⟩
  rw [first_walk_trace hM hf, (disk_chart_ray hM).1] at hz
  rcases hz with rfl | hz
  · refine Or.inr ?_
    have := realPt_mem_closure_ray r.s (t := 0) (by simp)
    simpa [realPt, pt] using this
  · obtain ⟨m, hm, hz⟩ := mem_iUnion₂.1 hz
    have hu : r.used h (false, m) := hm
    by_cases hs : r.stochastic h (false, m)
    · exact Or.inl (hV m hs ⟨hz, hzU⟩)
    · exact Or.inr (nonstochastic_first_piece hM hf hu hs hz)

theorem first_trace_of_calm {r : SideRun} {h : HField} (hM : Middle r.M)
    (hf : WalkFacts r h) (U : Set Sph)
    (hcalm : ∀ m, r.stochastic h (false, m) → Disjoint (r.piece h (false, m)).trace U) :
    (r.all h).1.trace ∩ U ⊆ closure r.s.physicalRay := by
  have := first_trace_of_pieces hM hf U ∅ fun m hm z hz =>
    ((disjoint_left.1 (hcalm m hm)) hz.1 hz.2).elim
  rwa [empty_union] at this

theorem first_trace_of_alone {r : SideRun} {h : HField} (hM : Middle r.M)
    (hf : WalkFacts r h) (U : Set Sph) (n : ℕ)
    (halone : ∀ m, r.stochastic h (false, m) → m ≠ n →
      Disjoint (r.piece h (false, m)).trace U) :
    (r.all h).1.trace ∩ U ⊆ (r.piece h (false, n)).trace ∪ closure r.s.physicalRay := by
  refine first_trace_of_pieces hM hf U _ fun m hm z hz => ?_
  by_cases h : m = n
  · exact h ▸ hz.1
  · exact ((disjoint_left.1 (halone m hm h)) hz.1 hz.2).elim

end IGBlueprint.Lib.N10_7
