# n23_1 final proof body (to apply once the 22.1 StoppedPlaneRep witness is integrated)

Only two changes to IGBlueprint/S23.lean, both allowed by check-frozen:

1. Add a leading Lib import after `import IGBlueprint.S22`:

    import IGBlueprint.Lib.N23_1ExitTransfer
    import IGBlueprint.Lib.<W1 witness module>

2. Replace the `sorry` of `n23_1` by

    exact Lib.N23_1.n23_1_of_exitWitness p hp hq (<W1 witness> p hp)

where `<W1 witness> p hp` has exactly the type of the named argument `hW1`:
    ∀ U V m, properData U m → exitWindow V U →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
        (ν : Measure Ω) (_ : SFinite ν) (_ : NeZero ν) (Φ : Ω → ExitPair U) (g : Ω → PlaneRay),
        Measurable Φ ∧ Measurable g ∧ exitJoint p m V U ≪ ν.map Φ ∧ ν.map g ≪ p.rayLaw ∧
        ∀ᵐ ω ∂ν, (Φ ω).1 ∈ N20_0.planeCont ∧ (Φ ω).1.η = ((g ω).exitRay V).η
(If W1 instead delivers the probability form, the literal body of StoppedPlaneRep, use
`Lib.N23_1.n23_1_of_stoppedPlaneRep p hp hq (<W1 witness> p hp)`.)

Statement match: board2/c1/ExitTransferFrozenMatch.lean types the conditional
assembly with the literal frozen conclusion (checked by definitional unfolding of
PlaneRay.ordinaryTo / invisible / Curve.multiple).

No frozen text changes. Import cycle check: N23_1ExitTransfer's IGBlueprint closure
does not contain IGBlueprint.S23 (scratch closure script).
