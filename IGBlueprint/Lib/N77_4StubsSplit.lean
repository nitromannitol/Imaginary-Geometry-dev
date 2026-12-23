import IGBlueprint.Lib.N77_4Stubs

/-!
77.4, first half: the second path is its two pockets and its outer part.

The outer part starts at the last visit of one access point and ends at the first visit of the other. If the first
pocket stays in one set and the other access point lies in a set disjoint from it, the two times are in order, and
the three pieces join to the path.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N77_4StubsSplit

open IGBlueprint IGBlueprint.Lib

local notation "I01" => Icc (0 : ℝ) 1

theorem firstTime_mem (Y : Curve) (S : Set Sph) : Y.firstTime S ∈ I01 := by
  have hb : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | Y.run t ∈ S}) :=
    ⟨0, fun t ht => by
      rcases ht with rfl | ht
      exacts [zero_le_one, ht.1.1]⟩
  refine ⟨le_csInf (insert_nonempty _ _) fun t ht => ?_, csInf_le hb (mem_insert _ _)⟩
  rcases ht with rfl | ht
  exacts [zero_le_one, ht.1.1]

theorem sSup_times_mem (Y : Curve) (e : Sph) : sSup (Y.times e) ∈ I01 :=
  ⟨Real.sSup_nonneg fun _ ht => ht.1.1, Real.sSup_le (fun _ ht => ht.1.2) zero_le_one⟩

/-- A piece of a curve begins and ends where its times say. -/
theorem part_ends (c : Curve) (a b : ℝ) : (c.part a b).start = c.run a ∧ (c.part a b).finish = c.run b := by
  have hF : ContinuousOn (fun s => c.run (a + (b - a) * s)) I01 :=
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  refine ⟨hφ.start.trans ?_, hφ.finish.trans ?_⟩
  · show c.run (a + (b - a) * 0) = c.run a
    rw [mul_zero, add_zero]
  · show c.run (a + (b - a) * 1) = c.run b
    rw [mul_one, add_sub_cancel]

/-- The three pieces of the second path. -/
theorem split_of_pocket {Y : Curve} {e f : Sph} {S T : Set Sph} (hdis : Disjoint S T) (hfT : f ∈ T)
    (hfin : (Y.part (sSup (Y.times e)) (Y.firstTime {f})).finish = f)
    (hpocket : (Y.part 0 (sSup (Y.times e))).trace ⊆ S) :
    ((Y.part 0 (sSup (Y.times e))).join (Y.part (sSup (Y.times e)) (Y.firstTime {f}))).join
      (Y.part (Y.firstTime {f}) 1) = Y := by
  set L := sSup (Y.times e) with hLdef
  set F := Y.firstTime {f} with hFdef
  have hL : L ∈ I01 := sSup_times_mem Y e
  have hF : F ∈ I01 := firstTime_mem Y _
  have hrunF : Y.run F = f := (part_ends Y L F).2.symm.trans hfin
  have hLF : L ≤ F := by
    by_contra h
    push Not at h
    refine disjoint_left.1 hdis (hpocket ?_) hfT
    rw [N15_1.trace_part Y le_rfl hL.1 hL.2]
    exact ⟨F, ⟨hF.1, h.le⟩, hrunF⟩
  rw [N77_4Stubs.join_adj Y hL.1 hLF, N77_4Stubs.join_adj Y (hL.1.trans hLF) hF.2,
    N1_1.part_zero_one]

end IGBlueprint.Lib.N77_4StubsSplit
