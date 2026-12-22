import IGBlueprint.Lib.N10_7Segments
import IGBlueprint.Lib.N8_2Pocket

/-!
# The two walk traces as unions of pieces

For almost every field each walk trace is its starting point together with the traces of
the pieces of that walk.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N10_7
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass

/-- The facts about the two passes of one field that the walk traces rest on. -/
structure WalkFacts (r : SideRun) (h : HField) : Prop where
  up_good : (r.up h).good
  down_good : (r.up h).down.good
  up_geom : ∀ n, CursorGeom (r.up h).k (r.up h).side (r.up h).data (r.up h).field
    ((r.up h).cursor n)
  up_gen : ∀ n, ((r.up h).cursor n).done = false → ((r.up h).cursor n).w.ready →
    (sampleStage ((r.up h).k, ((r.up h).cursor n).w, ((r.up h).cursor n).h)).generated
  down_geom : ∀ n, CursorGeom (r.up h).down.k (r.up h).down.side (r.up h).down.data
    (r.up h).down.field ((r.up h).down.cursor n)
  down_gen : ∀ n, ((r.up h).down.cursor n).done = false → ((r.up h).down.cursor n).w.ready →
    (sampleStage ((r.up h).down.k, ((r.up h).down.cursor n).w,
      ((r.up h).down.cursor n).h)).generated

theorem walkFacts_ae (r : SideRun) (hk : ordinary r.k) (hv : (r.u.inSide r.disk).valid) :
    ∀ᵐ h ∂r.law, WalkFacts r h := by
  obtain ⟨_, hP, hgood, hfresh, hfresh2, _⟩ :=
    IGBlueprint.Lib.N7_3.n7_3_strict r.k r.s (r.u.inSide r.disk) hk hv
  have := hP
  have hvalid : ∀ᵐ h ∂(passWord r.k r.s (r.u.inSide r.disk)).field r.k,
      (upPass r.k r.s (r.u.inSide r.disk) h).down.data.valid :=
    hgood.mono fun h hh => N7_2Algebra.Wall.valid_flip hh.1.2.2.2.2.2.2.1.1
  have hup := pass_geom hk r.s (prior := fun _ => ()) (upPass r.k r.s (r.u.inSide r.disk))
    (fun _ => rfl) (fun _ => rfl) hfresh (ae_of_all _ fun _ => hv)
  have hdown := pass_geom hk r.s.opp (fun h => (upPass r.k r.s (r.u.inSide r.disk) h).down)
    (fun _ => rfl) (fun _ => rfl) hfresh2 hvalid
  show ∀ᵐ h ∂(passWord r.k r.s (r.u.inSide r.disk)).field r.k, WalkFacts r h
  filter_upwards [hgood, hup, hdown] with h hg hu hd
  exact ⟨hg.1, hg.2.1, hu.1, hu.2.1, hd.1, hd.2.1⟩

/-- A segment of a finished pass lies on its arc. -/
theorem segment_trace_subset (p : Pass)
    (hg : ∀ n, CursorGeom p.k p.side p.data p.field (p.cursor n))
    (hgen : ∀ n, (p.cursor n).done = false → (p.cursor n).w.ready →
      (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).generated)
    {n : ℕ} (hn : n < p.length) : (segment p n).trace ⊆ p.arc.trace := by
  rw [arc_trace p hg hgen]
  exact (subset_biUnion_of_mem (u := fun m => (segment p m).trace) (mem_Iio.2 hn)).trans
    (subset_insert _ _)

/-- The first walk trace is its starting point and the traces of its pieces. -/
theorem first_walk_trace {r : SideRun} {h : HField} (hM : Middle r.M) (hf : WalkFacts r h) :
    (r.all h).1.trace = insert (r.disk.chart (pt 0))
      (⋃ n ∈ Iio (r.up h).length, (r.piece h (false, n)).trace) := by
  have hc : ContinuousOn r.disk.chart (closure half) :=
    N8_2Pocket.continuousOn_incident hM r.s
  have harc : (r.up h).arc.trace ⊆ closure half := hf.up_good.2.1.2.2
  show ((r.up h).arc.map r.disk.chart).trace = _
  rw [curve_trace_map isClosed_closure.isCompact hc harc,
    arc_trace _ hf.up_geom hf.up_gen, image_insert_eq, image_iUnion₂]
  refine congrArg _ (iUnion₂_congr fun n hn => ?_)
  exact (curve_trace_map isClosed_closure.isCompact hc
    ((segment_trace_subset _ hf.up_geom hf.up_gen hn).trans harc)).symm

/-- The second walk trace is its starting point and the traces of its pieces. -/
theorem second_walk_trace {r : SideRun} {h : HField} (hM : Middle r.M) (hf : WalkFacts r h) :
    (r.all h).2.trace = insert (r.disk.chart ((r.up h).retained.chart (exchange (pt 0))))
      (⋃ n ∈ Iio (r.up h).down.length, (r.piece h (true, n)).trace) := by
  have hc : ContinuousOn r.disk.chart (closure half) :=
    N8_2Pocket.continuousOn_incident hM r.s
  have hre := retained_chart_continuousOn hf.up_good
  have hmaps : MapsTo ((r.up h).retained.chart ∘ exchange) (closure half) (closure half) :=
    fun _ hz => pocket_maps hf.up_good.2.2.2.2.1 (N7_3Pocket.exchange_mem_closure_half hz)
  have harc : (r.up h).down.arc.trace ⊆ closure half := hf.down_good.2.1.2.2
  show ((r.up h).downArc.map r.disk.chart).trace = _
  rw [curve_trace_map isClosed_closure.isCompact hc (downArc_in hf.up_good hf.down_good),
    downArc_trace hf.up_good hf.down_good,
    arc_trace _ hf.down_geom hf.down_gen, image_insert_eq, image_insert_eq, image_iUnion₂,
    image_iUnion₂]
  refine congrArg _ (iUnion₂_congr fun n hn => ?_)
  rw [image_image]
  exact (curve_trace_map isClosed_closure.isCompact (hc.comp hre hmaps)
    ((segment_trace_subset _ hf.down_geom hf.down_gen hn).trans harc)).symm

end IGBlueprint.Lib.N10_7
