import IGBlueprintAudit.Wrong.Curves

/-! A deliberately wrong copy: in the clock of a curve 1 + v is 2 + v. The comparator must reject it. -/

set_option autoImplicit false

theorem IGBlueprintAudit.trial_rep : ∀ c : IGBlueprint.Curve, ∃! p : IGBlueprint.RawCurve,
    IGBlueprint.Curve.ofRaw p = c ∧ ∀ t : unitInterval, IGBlueprint.Curve.clock p t = (t : ℝ) * IGBlueprint.Curve.clock p 1 := by
  sorry
