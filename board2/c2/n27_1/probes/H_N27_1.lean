import IGBlueprint.S27Arrival

/-! igc-c2 27.1 harness, frozen side: the frozen `n27_1` has exactly the verbatim conclusion
used for `IGBlueprint.Lib.N27_1.Goal` (see drafts/N27_1Harness.lean). -/

open IGBlueprint

example : ∀ (k : ℝ), flowing k →
    (∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧ ShrinkingTrials k :=
  fun k hk => n27_1 k hk
