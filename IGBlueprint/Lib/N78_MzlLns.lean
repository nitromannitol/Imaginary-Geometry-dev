import IGBlueprint.Lib.N78_MzlDns
import IGBlueprint.Lib.N78_MzlCrv
import IGBlueprint.Lib.N78_MzeWal
import IGBlueprint.Lib.N78_MynArc
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N78_MyuLin

/-!
# Node 78.1, `cx_mass`, `MovingPart`: the observed moving line of a witness

`path_aft`: the moving path has its chord in the lens `l` and is off the open lens afterwards. `lns_of`: the observed moving line is a `Lns`: the curve `L.join C` read by `look l`, and then the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace

namespace IGBlueprint.Lib.N78_Mzl
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Muf (Moves)
open IGBlueprint.Lib.N77_5Second (Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex Clk exists_clk)
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N78_SlnFin (phys)
open IGBlueprint.Lib.N78_Myu (Ln)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- **The chord in the lens, and the path afterwards.** -/
theorem path_aft {A B : Curve} (hB : Moves A B) {l : Lens} (hl : l.incident (heldLift A) ((heldLift A).translate 1)) (hs : l.scaled) :
    ∃ r s : ℝ, 0 ≤ r ∧ r < s ∧ s ≤ 1 ∧ (l.traversal (relativeLift (heldLift A) B).packedLine).map (look l) = B.part r s ∧ Disjoint (B.part s 1).trace (phys l) := by
  obtain ⟨p, q, U⟩ := N77_5Second.exists_span hl.1 (N77_5Second.triple_of hB.lifts).1.hb (hB.cross l ⟨hl, hs⟩).1
  obtain ⟨φ, ψ, hc⟩ := exists_clk hB.lifts.2.1
  have hsI := hc.mφ U.t1
  refine ⟨φ p, φ q, (hc.mφ U.s0).1, hc.mono U.s0 U.t1 U.lt, hsI.2, N78_Myu.chord_plane hB.lifts.2.1 hl.1 (hB.cross l ⟨hl, hs⟩) U hc, ?_⟩
  rw [disjoint_left]
  intro z hz hz'
  rw [N47_3Fin.trace_part B hsI.1 hsI.2 le_rfl] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  have huI : u ∈ I := ⟨hsI.1.trans hu.1, hu.2⟩
  have h1 : ex (relativeLift (heldLift A) B) (ψ u) ∈ phys l := by rw [← hc.run _ (hc.mψ huI), hc.φψ u huI]; exact hz'
  have h2 := (N78_Mze.moving_time hB.lifts hl U (hc.mψ huI) h1).2
  have h3 := hc.mono (hc.mψ huI) U.t1 h2
  rw [hc.φψ u huI] at h3
  exact absurd hu.1 (not_le.2 h3)

/-- The lens with the path: the points of the open half plane go into the open lens, off the held path. -/
theorem dns_held {F M : Curve} {a b : Passage} (h : orderedLifts a b (F, M)) (hp : M ∈ properCurves) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Dns F.traceᶜ (M.part s 1) ∨ ∀ u ∈ Icc (0 : ℝ) 1, (M.part s 1).run u = (M.part s 1).run 0 := by
  have hM : M.start ≠ M.finish := by rw [hp.1, hp.2.1]; exact OnePoint.coe_ne_infty _
  have hd : Dns F.traceᶜ M := fun a b ha hab hb => by
    obtain ⟨c, h1, h2⟩ := exists_between hab
    obtain ⟨d, h3, h4⟩ := exists_between h2
    obtain ⟨r, hr, hr'⟩ := N78_Myn.free_run h c d (ha.trans h1.le) h3 (h4.le.trans hb)
    exact ⟨r, ⟨h1.trans_le hr.1, hr.2.trans_lt h4⟩, hr'⟩
  rcases h1.eq_or_lt with rfl | h1
  · refine Or.inr fun u hu => ?_
    have h2 : ∀ u ∈ Icc (0 : ℝ) 1, (M.part 1 1).run u = M.run 1 := fun u hu => by
      have h3 : (M.part 1 1).run u ∈ (M.part 1 1).trace := ⟨u, hu, rfl⟩
      rw [N47_3Fin.trace_part M zero_le_one le_rfl le_rfl, Icc_self, image_singleton] at h3
      exact h3
    rw [h2 u hu, h2 0 ⟨le_rfl, zero_le_one⟩]
  · refine Or.inl (hd.sub hM h0 h1 le_rfl ?_)
    rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_one, show M.run 1 = pole from hp.2.1]
    rcases h0.eq_or_lt with rfl | h2
    · rw [show M.run 0 = pt 0 from hp.1]; exact OnePoint.coe_ne_infty _
    · exact fun h3 => disjoint_left.1 hp.2.2 (show M.run s ∈ M.openTrace from ⟨s, ⟨h2, h1⟩, rfl⟩) (Or.inr h3)

/-- **The observed moving line.** -/
theorem lns_of {e : Exp} {x x' : DirectedPair} {γ : Ray × Ray} {j : Bool} (hB : Base e x' γ) (hM : Moves (pr x j) (pr x' (!j)))
    {l : Lens} (hl : l.incident (heldLift (pr x j)) ((heldLift (pr x j)).translate 1)) (hs : l.scaled) {z : ℂ} {L X C : Curve}
    (hL : Ln z L) (hX : N78_Mxh.Sees X) (hX1 : X.run 1 = pole) (hJ : N78_Myu.Joined X L) (hC : AgreeToBank (afterEnd X L) C L)
    (ht : l.traversal (relativeLift (heldLift (pr x j)) (pr x' (!j))).packedLine = X)
    (ha : E3.aux e x' γ (!j) = (L.through X.trace).map (atInfinity l.project)) :
    (∃ T : Curve, Lns (look l) (L.join C) T (line e x' γ (!j)) (phys l) (pr x j).trace) ∧ L.finish = C.start ∧ (L.join C).finish = pole ∧ look l L.finish ∈ (pr x' (!j)).trace ∧ look l pole ≠ pt 0 ∧
      ∃ t' : ℝ, 0 < t' ∧ t' ≤ 1 ∧ C = X.part t' 1 := by
  obtain ⟨r, s, hr, hrs, hs1, hch, haf⟩ := path_aft hM hl hs
  rw [ht] at hch
  have hlk : ContinuousOn (look l) (closure half) := N78_Mxy.look_cont hM.lifts.1.1 hl
  have hpr := N78_Mwd.pr_proper hB.1 hB.2.1 (!j)
  have hsf : (pr x' (!j)).start ≠ (pr x' (!j)).finish := by rw [hpr.1, hpr.2.1]; exact OnePoint.coe_ne_infty _
  have eM := N78_Myu.moving_line hB (!j) hl.1 hlk hL hX.1 hX1 hX.2.2.1 hJ hC ha hr hrs hs1 hch rfl
  obtain ⟨t, t', a0, a1, a2, a3⟩ := hJ
  have eC : C = X.part t' 1 := N78_Myu.joined_rest hX.1 hX1 a0 a1 a2 a3 hC
  have ht0 : 0 ≤ t' := (a0.trans a1).le
  have hl1 : L.finish = C.start := by
    refine (N78_Myu.ends_joined a3).2.trans ?_
    rw [eC]; exact (N47_3Fin.run_part_zero _ _ _).symm
  have hsh : (L.join C).trace ⊆ closure half := by
    refine (N7_4.trace_join_subset hl1).trans ?_
    rw [eC]; exact union_subset hL.shut (N78_Myu.part_sub hX.2.2.1 ht0 a2 le_rfl)
  have hAs : (L.join C).start = pt z := (N31_6.start_join hl1).trans hL.start
  have hAf : (L.join C).finish = pole := (N31_6.finish_join hl1).trans (by rw [eC, N47_3Fin.run_part_one]; exact hX1)
  have hmv : (L.join C).start ≠ (L.join C).finish := by rw [hAs, hAf]; exact OnePoint.coe_ne_infty _
  have hdL : Dns half L := fun a b ha hab hb => by
    obtain ⟨c, h1, h2⟩ := exists_between hab
    exact ⟨c, ⟨h1, h2⟩, hL.half (ha.trans h1.le) (h2.trans_le hb)⟩
  have hdC : Dns half C ∨ ∀ u ∈ Icc (0 : ℝ) 1, C.run u = C.run 0 := by
    rcases a2.eq_or_lt with h1 | h1
    · refine Or.inr fun u hu => ?_
      have h2 : ∀ u ∈ Icc (0 : ℝ) 1, C.run u = pole := fun u hu => by
        have h3 : C.run u ∈ C.trace := ⟨u, hu, rfl⟩
        rw [eC, N47_3Fin.trace_part X ht0 a2 le_rfl, h1, Icc_self, image_singleton, hX1] at h3
        rw [eC, h1]; exact h3
      rw [h2 u hu, h2 0 ⟨le_rfl, zero_le_one⟩]
    · left
      rw [eC]
      have h2 : X.run t' ≠ X.run 1 := fun h => h1.ne (hX.1 ⟨ht0, a2⟩ ⟨zero_le_one, le_rfl⟩ h)
      refine Dns.sub hX.2.2.2 ?_ ht0 h1 le_rfl ?_
      · exact fun h => zero_ne_one (hX.1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)
      · rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_one]; exact h2
  have hdA : Dns half (L.join C) := Dns.glue hmv rfl hl1 hdL hdC
  have hop : ∀ w ∈ half, look l w ∈ phys l ∧ look l w ∉ (pr x j).trace := fun w hw => N78_Mze.look_open hM.lifts hl hw
  have hlink : ((L.join C).map (look l)).finish = ((pr x' (!j)).part s 1).start := by
    rw [N7_4.finish_map_of_continuousOn N78_Myu.shut_compact hsh hlk, hAf, N47_3Fin.run_part_zero, ← N47_3Fin.run_part_one _ r s, ← hch,
      N7_4.finish_map_of_continuousOn N78_Myu.shut_compact hX.2.2.1 hlk, show X.finish = pole from hX1]
  have hME : (line e x' γ (!j)).start ≠ (line e x' γ (!j)).finish := by
    rw [eM, N31_6.start_join hlink, N31_6.finish_join hlink, N47_3Fin.run_part_one, show (pr x' (!j)).run 1 = pole from hpr.2.1,
      N7_4.start_map_of_continuousOn N78_Myu.shut_compact hsh hlk, hAs]
    obtain ⟨w, -, hw⟩ := (hop (pt z) ⟨z, hL.mem, rfl⟩).1
    rw [← hw]; exact OnePoint.coe_ne_infty _
  have hlf : look l L.finish ∈ (pr x' (!j)).trace := by
    refine N78_Myu.part_sub (subset_refl _) hr hrs.le hs1 ?_
    rw [← hch]
    obtain ⟨φ, -, f2, -, -, f5, -⟩ := N78_MxpB.ThroughMap.map_clock (hlk.mono hX.2.2.1)
    exact ⟨φ t', f2 ⟨ht0, a2⟩, (f5 t' ⟨ht0, a2⟩).trans (congrArg (look l) (N78_Myu.ends_joined a3).2.symm)⟩
  have hl0 : look l pole ≠ pt 0 := by
    have h1 : look l pole = (pr x' (!j)).run s := by
      rw [← N47_3Fin.run_part_one _ r s, ← hch, N7_4.finish_map_of_continuousOn N78_Myu.shut_compact hX.2.2.1 hlk, show X.finish = pole from hX1]
    rw [h1]
    rcases hs1.eq_or_lt with h2 | h2
    · rw [h2, show (pr x' (!j)).run 1 = pole from hpr.2.1]; exact (OnePoint.coe_ne_infty _).symm
    · exact fun h3 => disjoint_left.1 hpr.2.2 (show (pr x' (!j)).run s ∈ (pr x' (!j)).openTrace from ⟨s, ⟨hr.trans_lt hrs, h2⟩, rfl⟩) (Or.inl h3)
  refine ⟨⟨(pr x' (!j)).part s 1, ?_⟩, hl1, hAf, hlf, hl0, t', a0.trans a1, a2, eC⟩
  refine ⟨hlk, hsh, eM, hlink, fun w hw => (hop w hw).1, fun w hw w' hw' e => N78_Mze.look_inj hM.lifts hl hw (subset_closure hw') e,
    fun w hw hn => N78_Mze.edge_held hM.lifts hl hw hn, N78_Mxi.phys_off hM.lifts hl, haf, hME, ?_, hdA, hmv⟩
  exact Dns.glue hME eM hlink (hdA.map (hlk.mono hsh) fun w hw => (hop w hw).2) (dns_held hM.lifts hpr (hr.trans hrs.le) hs1)

end IGBlueprint.Lib.N78_Mzl
