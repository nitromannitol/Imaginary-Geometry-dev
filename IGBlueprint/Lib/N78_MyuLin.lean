import IGBlueprint.Lib.N78_MyuJoi
import IGBlueprint.Lib.N78_MyuPth
import IGBlueprint.Lib.N78_MxvSam

/-!
# Node 78.1, `ObsStepJ`: the two observed lines of a trial

`moving_line`: on a field with `Joined` the observed moving line is the seed line with its continuation, read in the plane, and then the path after the lens. `held_line`: the auxiliary of the
held path is the whole seed line from the held seed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myu
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxy (look)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- What is used of a seed line. -/
structure Ln (z : ℂ) (L : Curve) : Prop where
  mem : z ∈ H
  start : L.run 0 = pt z
  inner : L.openTrace ⊆ half
  shut : L.trace ⊆ closure half

theorem Ln.half {z : ℂ} {L : Curve} (h : Ln z L) {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) : L.run v ∈ half := by
  rcases h0.eq_or_lt with rfl | h2
  · rw [h.start]; exact ⟨z, h.mem, rfl⟩
  · exact h.inner ⟨v, ⟨h2, h1⟩, rfl⟩

/-- The seed line up to a time before its end is read by `look`. -/
theorem Ln.head {z : ℂ} {L : Curve} (h : Ln z L) {l : Lens} (hv : l.valid) (hl : ContinuousOn (look l) (closure IGBlueprint.half)) {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) :
    (L.part 0 v).map (atInfinity l.project) = (L.part 0 v).map (look l) ∧ ((L.part 0 v).map (look l)).finish = look l (L.run v) := by
  have hs : (L.part 0 v).trace ⊆ IGBlueprint.half := by
    rw [N47_3Fin.trace_part L le_rfl h0 h1.le]
    rintro _ ⟨u, hu, rfl⟩
    exact h.half hu.1 (hu.2.trans_lt h1)
  refine ⟨N78_Mof.map_congr' fun w hw => (look_plane hv (hs hw)).symm, ?_⟩
  rw [N7_4.finish_map_of_continuousOn shut_compact (hs.trans subset_closure) hl, N47_3Fin.run_part_one]

variable {e : Exp} {x' : DirectedPair} {γ : Ray × Ray}

/-- **The observed moving line.** -/
theorem moving_line (hB : Base e x' γ) (i : Bool) {l : Lens} (hv : l.valid) (hl : ContinuousOn (look l) (closure half)) {z : ℂ} {L X C T : Curve}
    (hL : Ln z L) (hX : X.Simple) (hX1 : X.run 1 = pole) (hXs : X.trace ⊆ closure half) (hJ : Joined X L) (hC : AgreeToBank (afterEnd X L) C L)
    (ha : aux e x' γ i = (L.through X.trace).map (atInfinity l.project)) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ 1)
    (hM : X.map (look l) = (pr x' i).part r s) (hT : (pr x' i).part s 1 = T) : line e x' γ i = ((L.join C).map (look l)).join T := by
  obtain ⟨t, t', h0, h1, h2, h3⟩ := hJ
  have hτ := joined_time hX h0 h1 h2 h3
  have hτI := first_mem L X.trace
  have hC' := joined_rest hX hX1 h0 h1 h2 h3 hC
  obtain ⟨a1, a2⟩ := hL.head hv hl hτI.1 hτ
  have hpr := N78_Mwd.pr_proper hB.1 hB.2.1 i
  have hsf : (pr x' i).start ≠ (pr x' i).finish := by rw [hpr.1, hpr.2.1]; exact OnePoint.coe_ne_infty _
  have hn : ((pr x' i).part r s).Nontrivial := by
    obtain ⟨v, hv1, hv2, hv3⟩ := N38_1Fin.no_pause hsf (s := ⟨r, hr, hrs.le.trans hs⟩) (t := ⟨s, hr.trans hrs.le, hs⟩) hrs
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at hv3
    exact N78_Mwd.nontrivial_part hr hrs.le hs (s := v) (t := r) ⟨hv1, hv2⟩ ⟨le_rfl, hrs.le⟩ hv3
  obtain ⟨u, hu, e1, e2⟩ := line_eq hl hXs hL.shut h0 h1 h2 hτI h3 hC' hrs.le hs hM hn
  have ha' : aux e x' γ i = (L.part 0 (L.firstTime X.trace)).map (look l) := by rw [ha]; exact a1
  have huI : u ∈ I := ⟨hr.trans hu.1, hu.2.trans hs⟩
  have hfin : (pr x' i).run u = (aux e x' γ i).finish := by rw [ha', a2, e1, (ends_joined h3).1]
  have harr : u = arrive e x' γ i := by
    refine N78_Mxv.single hB i ⟨?_, huI.2⟩ hfin
    exact (N78_Mwd.firstTime_spec (M := pr x' i) (p := (aux e x' γ i).finish) ⟨u, huI, hfin⟩).2.2 u huI hfin
  unfold line
  rw [← harr, ha', e2, hT]

/-- **The auxiliary of the held path is the whole seed line.** -/
theorem held_line (hB : Base e x' γ) (i : Bool) {a b : Passage} (ho : orderedLifts a b (pr x' i, pr x' (!i))) {l : Lens} (hl : l.incident a (a.translate 1))
    {z : ℂ} {L X : Curve} (hL : Ln z L) (ha : aux e x' γ i = (L.through X.trace).map (atInfinity l.project)) :
    aux e x' γ i = L.map (atInfinity l.project) := by
  have hlk := N78_Mxy.look_cont ho.1.1 hl
  have hτI := first_mem L X.trace
  have key : L.firstTime X.trace = 1 := by
    by_contra hne
    have hlt := lt_of_le_of_ne hτI.2 hne
    obtain ⟨a1, a2⟩ := hL.head hl.1 hlk hτI.1 hlt
    have hm := hL.half hτI.1 hlt
    have h1 : (aux e x' γ i).finish = atInfinity l.project (L.run (L.firstTime X.trace)) := by
      rw [ha, ← look_plane hl.1 hm, ← a2, ← a1]; rfl
    have h2 : (aux e x' γ i).finish ∈ (pr x' i).trace := ⟨_, (N78_Mxi.arr hB i).1, (N78_Mxi.arr hB i).2.1⟩
    refine disjoint_left.1 (N78_Mxi.phys_off ho hl) ?_ h2
    obtain ⟨w, hw, ew⟩ := hm
    obtain ⟨y, hy, ey⟩ := hl.1.2.1 (show pt w ∈ IGBlueprint.half from ⟨w, hw, rfl⟩)
    rw [h1, ← ew]
    refine ⟨Complex.exp y, ⟨y, hy, rfl⟩, ?_⟩
    show pt (Complex.exp y) = pt (Complex.exp (unpack (l.chart (pt w))))
    rw [← ey, N29_5.unpack_packed]
  rw [ha]
  unfold Curve.through
  rw [key, N60_4Fin.part_all]

end IGBlueprint.Lib.N78_Myu
