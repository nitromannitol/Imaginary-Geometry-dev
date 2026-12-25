import IGBlueprint.Lib.CurveRepMeasurable

/-! Proof of the statement of `Challenge.lean` from the library. -/

set_option autoImplicit false

theorem IGBlueprintAudit.trial_rep : ∀ c : IGBlueprint.Curve, ∃! p : IGBlueprint.RawCurve,
    IGBlueprint.Curve.ofRaw p = c ∧ ∀ t : unitInterval, IGBlueprint.Curve.clock p t = (t : ℝ) * IGBlueprint.Curve.clock p 1 := fun c => by
  obtain ⟨p, hp⟩ := IGBlueprint.Lib.N4_3Rep.hasRep c
  exact ⟨p, hp, fun q hq => IGBlueprint.Lib.CurveRepMeasurable.injOn_ofRaw hq.2 hp.2 (hq.1.trans hp.1.symm)⟩
