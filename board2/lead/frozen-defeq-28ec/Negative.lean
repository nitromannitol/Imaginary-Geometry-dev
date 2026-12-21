import IGBlueprint
set_option maxHeartbeats 0
example : @IGBlueprint.Passage.firstAt =
    (fun (_ _ : IGBlueprint.Passage) (_ _ _ : ℝ) => False) := rfl
