# Proposed S06 root body for n6_3 (C1, lane 6.3). For lead integration only; C1 does not edit S06.

Additive imports in IGBlueprint/S06.lean:
    import IGBlueprint.Lib.N6_3Root
    import IGBlueprint.Lib.N4_5Completed

Body: the frozen statement is unchanged; only `sorry` is replaced.
    theorem n6_3 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) :
        EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
      Lib.N6_3Root.n6_3_of_completed
        (fun _ _ hk hw => Lib.N4_5Completed.conditional_completed_pocket hk hw)
        (fun q hq => (n6_1 q hq).1) (fun k a b hk ha hb => n3_2 k a b hk ha hb) k w hk hw

Inputs used:
- frozen n6_1, first clause (same file);
- frozen n3_2 (S03, already in S06's import closure through N6_3Hid → N6_3Adj → S03);
- the lead's Q010 lemma conditional_completed_pocket.

Checked off the root by board2/c1/B6Axioms.lean (`n6_3_root_check`, plus `type_of%` equality with the frozen n6_3).
