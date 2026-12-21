import IGBlueprint.S06
import IGBlueprint.S03
import IGBlueprint.Lib.N6_3Root
import IGBlueprint.Lib.N4_5Completed

/-- The completed-pocket premise is exactly the lead's Q010 lemma. -/
example : IGBlueprint.Lib.N6_3PocketRecords.CompletedPocketLaw :=
  fun _ _ hk hw => IGBlueprint.Lib.N4_5Completed.conditional_completed_pocket hk hw

/-- The proposed S06 root body, against the frozen statement of n6_3. -/
theorem n6_3_root_check (k : ℝ) (w : IGBlueprint.Word) (hk : IGBlueprint.flowing k) (hw : w.legal) :
    IGBlueprint.EndTrivial (IGBlueprint.chordal k w) ∧
      IGBlueprint.CommonGerm (IGBlueprint.twoEnds (IGBlueprint.chordal k w))
        (IGBlueprint.endReference k w) :=
  IGBlueprint.Lib.N6_3Root.n6_3_of_completed
    (fun _ _ hk hw => IGBlueprint.Lib.N4_5Completed.conditional_completed_pocket hk hw)
    (fun q hq => (IGBlueprint.n6_1 q hq).1) (fun k a b hk ha hb => IGBlueprint.n3_2 k a b hk ha hb)
    k w hk hw

#print axioms n6_3_root_check

/-- Same type as the frozen n6_3. -/
example : type_of% @IGBlueprint.n6_3 = type_of% @n6_3_root_check := rfl
