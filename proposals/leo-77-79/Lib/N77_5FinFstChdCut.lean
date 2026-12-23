import IGBlueprint.Lib.N77_5FinFstCut
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N4_6ClosedHit

/-!
# Node 77.5, `ChordStep`: the cuts at two disks are the two stops of 77.3

For a simple chord, the first visit of the first disk and the last visit of the second one are the two stops of the second clause
of 77.3 for the rules `closedHit` (`cut_iff`, `cut_pieces`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_6ClosedHit (closedHit closedHit_valid first_hits)
open IGBlueprint.Lib.N77_3Fin (cutEvent)
open IGBlueprint.Lib.StrongMarkov (c0)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The two stops. -/
def st (d : Disc) : PrefixStop := closedHit d.set

theorem st_valid (d : Disc) : (st d).Valid := closedHit_valid (disc_compact d).isClosed

variable {X : Curve} {c : Disc × Disc}

theorem zero_off (d : Disc) : pt 0 ∉ d.set := fun h => absurd (N17_2Chart.mem_half.1 (disc_half d h)) (by simp)
theorem pole_off (d : Disc) : pole ∉ d.set := fun h => N17_2Comp.pole_not_mem_half (disc_half d h)

theorem c0_off (d : Disc) : c0 ∉ (st d).hits := by
  intro h
  obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := not_disjoint_iff.1 (show ¬ Disjoint c0.trace d.set from h)
  rw [show c0.run t = pt 0 from N42_1Fin.const_run (pt 0) t ht] at h2
  exact zero_off d h2

/-- The first visit is at an interior time. -/
theorem first_inner (hX : N5_3Fin.Good X) {d : Disc} (h : ¬ Disjoint X.trace d.set) :
    X.firstTime d.set ∈ Ioo (0 : ℝ) 1 ∧ X.run (X.firstTime d.set) ∈ d.set := by
  have h1 := first_hits (disc_compact d).isClosed h
  have h2 := N15_3G1Cut.firstTime_mem X d.set
  refine ⟨⟨lt_of_le_of_ne h2.1 fun e => ?_, lt_of_le_of_ne h2.2 fun e => ?_⟩, h1⟩
  · rw [← e, show X.run 0 = pt 0 from hX.2.1] at h1; exact zero_off d h1
  · rw [e, show X.run 1 = pole from hX.2.2.1] at h1; exact pole_off d h1

/-- The last visit is before the end. -/
theorem last_inner (hX : N5_3Fin.Good X) {d : Disc} (h : (X.trace ∩ d.set).Nonempty) :
    lastT X d.set < 1 ∧ X.run (lastT X d.set) ∈ d.set := by
  have h1 := lastT_mem (disc_compact d).isClosed h
  refine ⟨lt_of_le_of_ne (lastT_le X _) fun e => ?_, h1⟩
  rw [e, show X.run 1 = pole from hX.2.2.1] at h1; exact pole_off d h1

/-- **The pieces of 77.3 are the pieces of the cuts.** -/
theorem cut_pieces (hX : N5_3Fin.Good X) (h : X ∈ cutEvent (st c.1) (st c.2)) :
    ((X.trace ∩ c.1.set).Nonempty ∧ (X.trace ∩ c.2.set).Nonempty ∧ X.firstTime c.1.set ≤ lastT X c.2.set) ∧
      twoStopped X (st c.1) (st c.2) = (X.part 0 (X.firstTime c.1.set), (X.part (lastT X c.2.set) 1).rev) ∧
      middleChord X (st c.1) (st c.2) = X.part (X.firstTime c.1.set) (lastT X c.2.set) := by
  have h1 : ¬ Disjoint X.trace c.1.set := h.1
  obtain ⟨h2, h3⟩ := first_inner hX h1
  have I1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have ecut : (st c.1).cut X = X.part 0 (X.firstTime c.1.set) := rfl
  have hl : X ∈ (st c.1).live := by
    refine ⟨h.1, fun e => ?_⟩
    have h4 := congrArg Curve.finish e
    rw [ecut, N1_1J.part_finish] at h4
    exact h2.2.ne (hX.1 ⟨h2.1.le, h2.2.le⟩ I1 h4)
  have hT : ((st c.1).tail X).rev ∈ (st c.2).hits := h.2.1
  obtain ⟨a, ha, b, hb, e1, e2, e3, -, e5⟩ := N77_3Fin.Sup.pieces (st_valid _) (st_valid _) (c0_off _) hX hl hT
  have ea : X.firstTime c.1.set = a := by
    have h4 := congrArg Curve.finish (ecut.symm.trans e1)
    rw [N1_1J.part_finish, N1_1J.part_finish] at h4
    exact hX.1 ⟨h2.1.le, h2.2.le⟩ ⟨ha.1.le, ha.2.le⟩ h4
  have hbI : b ∈ unitInterval := ⟨ha.1.le.trans hb.1, hb.2⟩
  set R := ((st c.1).tail X).rev with hR
  have hRm := first_hits (disc_compact c.2).isClosed (show ¬ Disjoint R.trace c.2.set from hT)
  have e3' : R.part 0 (R.firstTime c.2.set) = (X.part b 1).rev := e3
  have hfin : R.run (R.firstTime c.2.set) = X.run b := by
    have h4 := congrArg Curve.finish e3'
    rwa [N1_1J.part_finish, N13_1Fin.part_flip, N1_1J.part_finish] at h4
  have hbD : X.run b ∈ c.2.set := hfin ▸ hRm
  have hτ := N15_3G1Cut.firstTime_mem R c.2.set
  have eb : lastT X c.2.set = b := by
    refine le_antisymm ?_ (le_lastT hbI hbD)
    by_contra hn
    have hlt := not_le.1 hn
    have hne : (X.trace ∩ c.2.set).Nonempty := ⟨_, ⟨b, hbI, rfl⟩, hbD⟩
    have h5 := lastT_mem (disc_compact c.2).isClosed hne
    have hLI : lastT X c.2.set ∈ unitInterval := ⟨lastT_nonneg X _, lastT_le X _⟩
    have h6 : X.run (lastT X c.2.set) ∈ (R.part 0 (R.firstTime c.2.set)).trace := by
      rw [e3', N14_1.trace_rev_eq, N15_1.trace_part X hbI.1 hbI.2 le_rfl]
      exact ⟨_, ⟨hlt.le, hLI.2⟩, rfl⟩
    rw [N15_1.trace_part R le_rfl hτ.1 hτ.2] at h6
    obtain ⟨u, hu, e⟩ := h6
    have h7 : u = R.firstTime c.2.set :=
      le_antisymm hu.2 (N15_3G1Cut.firstTime_le ⟨hu.1, hu.2.trans hτ.2⟩ (e ▸ h5))
    rw [h7, hfin] at e
    exact hlt.ne (hX.1 hbI hLI e)
  rw [ea, eb]
  exact ⟨⟨not_disjoint_iff_nonempty_inter.1 h1, ⟨_, ⟨b, hbI, rfl⟩, hbD⟩, hb.1⟩, Prod.ext e1 e3, e5⟩

/-- **The event of 77.3** for a simple chord. -/
theorem cut_iff (hX : N5_3Fin.Good X) : X ∈ cutEvent (st c.1) (st c.2) ↔
    (X.trace ∩ c.1.set).Nonempty ∧ (X.trace ∩ c.2.set).Nonempty ∧ X.firstTime c.1.set ≤ lastT X c.2.set := by
  refine ⟨fun h => (cut_pieces hX h).1, fun ⟨h1, h2, h3⟩ => ?_⟩
  have h1' : ¬ Disjoint X.trace c.1.set := not_disjoint_iff_nonempty_inter.2 h1
  obtain ⟨h4, h5⟩ := first_inner hX h1'
  obtain ⟨h6, h7⟩ := last_inner hX h2
  have e : X.after ((st c.1).cut X) = X.part (X.firstTime c.1.set) 1 := N10_7Fin.after_part hX.1 ⟨h4.1.le, h4.2.le⟩
  have h8 : (X.after ((st c.1).cut X)).rev ∈ (st c.2).hits := by
    refine not_disjoint_iff.2 ⟨_, ?_, h7⟩
    rw [e, N14_1.trace_rev_eq, N15_1.trace_part X h4.1.le h4.2.le le_rfl]
    exact ⟨_, ⟨h3, h6.le⟩, rfl⟩
  refine ⟨h1', h8, disc_half c.1 ?_, disc_half c.2 ?_⟩
  · show (X.part 0 (X.firstTime c.1.set)).finish ∈ _
    rw [N1_1J.part_finish]; exact h5
  · show (((X.after ((st c.1).cut X)).rev).part 0 _).finish ∈ _
    rw [N1_1J.part_finish]
    exact first_hits (disc_compact c.2).isClosed h8

/-- The weak form of the cut event is Borel. -/
theorem weak_meas (c : Disc × Disc) : MeasurableSet {X : Curve | (X.trace ∩ c.1.set).Nonempty ∧ (X.trace ∩ c.2.set).Nonempty ∧
    X.firstTime c.1.set ≤ lastT X c.2.set} := by
  have e : {X : Curve | (X.trace ∩ c.1.set).Nonempty ∧ (X.trace ∩ c.2.set).Nonempty ∧ X.firstTime c.1.set ≤ lastT X c.2.set} =
      {X | Disjoint X.trace c.1.set}ᶜ ∩ ({X | Disjoint X.trace c.2.set}ᶜ ∩ {X | X.firstTime c.1.set ≤ lastT X c.2.set}) := by
    ext X
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_disjoint_iff_nonempty_inter]
  rw [e]
  exact (N4_1.measurableSet_disjoint_trace (disc_compact _)).compl.inter
    ((N4_1.measurableSet_disjoint_trace (disc_compact _)).compl.inter (measurableSet_le
      (N2_9.measurable_firstTime (disc_compact c.1).isClosed) (measurable_lastT (disc_compact c.2) (disc_compact c.2).isClosed)))

end IGBlueprint.Lib.N77_5FinFst
