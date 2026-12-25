import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Curves

/-! A short trial of the comparator: one small statement about curves. -/

set_option autoImplicit false

theorem IGBlueprintAudit.trial_rep : ∀ c : IGBlueprint.Curve, ∃! p : IGBlueprint.RawCurve,
    IGBlueprint.Curve.ofRaw p = c ∧ ∀ t : unitInterval, IGBlueprint.Curve.clock p t = (t : ℝ) * IGBlueprint.Curve.clock p 1 := by
  sorry
