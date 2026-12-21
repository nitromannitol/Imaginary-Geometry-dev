# Strict n23_1 root body (C1 lane 23.1). For lead integration only; C1 does not edit S23.
Prerequisites: the exact reviewed W1 closure (team/w1 0a36671f; 7 blobs beyond what main 534eea09 has, plus
N22_1ProperExitWitness; hashes in w1-0a36671f-blobs.sha256), and the verified N23_1ExitTransfer (in main).
Additive imports in IGBlueprint/S23.lean after `import IGBlueprint.S22`:
    import IGBlueprint.Lib.N23_1ExitTransfer
    import IGBlueprint.Lib.N22_1ExitWitnessComplete
Body (frozen statement unchanged, only `sorry` replaced):
    exact Lib.N23_1.n23_1_of_exitWitness p hp hq (Lib.N22_1.exitWitness p hp)
No premise: N22_1.exitWitness = exitWitness_of_unique p hp (local_exit_unique p hp ·), all W1-reviewed standard-only.
Import cycle: N22_1ExitWitnessComplete's IGBlueprint closure (1558 modules) contains S21Entrance, S21Radial, S22Data
only; no S23, no S22. Off-tree check planned: batch AuditRoot23 strict (type_of% vs frozen n23_1 + #print axioms,
expected standard-only).
