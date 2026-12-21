# n23_1 root body (C1 lane 23.1). For lead integration only; C1 does not edit S23. Verified off-tree by batch AuditRoot23.lean.
Imports added to IGBlueprint/S23.lean after `import IGBlueprint.S22` (additive, allowed by check-frozen):
    import IGBlueprint.Lib.N23_1ExitTransfer
    import IGBlueprint.Lib.N22_1ProperExitWitness
Body (frozen statement unchanged, only `sorry` replaced):
    exact Lib.N23_1.n23_1_of_exitWitness p hp hq
      (Lib.N22_1.exitWitness_of_unique p hp fun U V m hU hV => ((n22_1 p U m hp hU).1 V hV).1)
The premise is exactly the uniqueness clause `∃! J', ExitPrescription p m V J'` of the original n22_1
(first conjunct of its first clause); n23_1 becomes strict once W1's n22_1 root is strict.
Source of N22_1ProperExitWitness.lean: exact blob of github/team/w1 da7019c0 (W1 actual build 2206 + imported
audit standard-only); its other imports are byte-identical in published main 534eea09.
