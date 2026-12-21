# 23.1 exit witness handoff

2026-12-21 00:52 UTC — Actual source drafts are queued, **not yet verified**.

Module `IGBlueprint.Lib.N22_1ProperExitWitness` will export
`IGBlueprint.Lib.N22_1.exitWitness_of_unique p hp hu`, where
`hu : ∀ U V m, properData U m → exitWindow V U → ∃! J : Measure (ExitPair U), ExitPrescription p m V J`.
Its conclusion is exactly the unbundled s-finite witness type in C1/S23-final-patch.md.
This conditional interface is independent of the remaining actual uniqueness proof.
The module `IGBlueprint.Lib.N22_1ExitWitnessComplete` exports
`IGBlueprint.Lib.N22_1.exitWitness p hp` (same exact conclusion) once the
local uniqueness theorem verifies. Use the conditional interface if the
first module verifies independently before full uniqueness.

Construction: forward proper seam tilt exposes domination of the stopped-ray
marginal by the actual entrance×counting intensity. Finite equivalent
entrance measure tilted to the proper ray code, then exact shared observation
coupling with the proper coded pair, preserves the proper joint law and
the original normalized entrance law up to absolute continuity. The integer
lift preserves η including first exit. All maps are measurable on standard
Borel sample spaces. The public forward graph and existence interfaces remain the same.

1952 ticket session21929, four ahead at 00:51Z. Will update this handoff with
verified SHA and imported audit results as soon as available.

02:30 UTC — 24d1c77 pushed. The required proper-to-absolute stopped-ray AC
`forward_absolute_exit_graph_ac` now actual-build and independently imported
standard-only verified, with all three original/strengthened public theorem
probes passing. This is the existing exact forward seam tilt, no new premise.
The exact witness file stopped at an ambiguity between N20_0.EntranceSample
and N21_2.EntranceSample; corrected to N21_2.EntranceSample throughout.
Next exact immutable ticket 2130, session18771, queued 02:30Z six ahead.
The full conditional witness and its final uniqueness application remain pending.

03:06 UTC — In the 2130 actual build, the witness elaborated all construction
steps including the exact finite tilt, coupled joint law, standard Borel
source and η equality. The sole reported failure was a map_map rewrite
matching anonymous lambda versus composition, now replaced by an explicitly
typed measurable entrance-ray reader. Exact next 2206 immutable ticket
session9284 includes both witness variants and original 22.1 root.
Q009 verified published seal merged safely at 2539474.

04:22Z READY STRICT CONDITIONAL WITNESS — commit da7019c pushed team/w1. Import IGBlueprint.Lib.N22_1ProperExitWitness; both exists_proper_exit_witness and exitWitness_of_unique standard-only actual independent #print axioms. Exact exitWitness_of_unique p hp hu signature already recorded above. hu = ∀ U V m, properData U m → exitWindow V U → ∃! J : Measure (ExitPair U),ExitPrescription p m V J. Given n22_1, derive hu directly from its first conjunct. Actual complete local uniqueness already elaborated except final scalar positivity tactic at AbsoluteExitUnique:68, fixed board for next narrow verification. Actual group rc1 and successful independent VerifiedSubset PASS 19527 jobs, exact log 1221-030628-3616368-lean.log and board queue-rebalance-2206/results. No numbered root credit yet.

05:27Z — COMPLETE ACTUAL BUILD AND IMPORTED AUDITS PASS. Actual group 20039 jobs, LQ rc0 `1221-042356-3790559-lean.log`. All four imported probes `IGBlueprint.Lib.N22_1.absolute_exit_unique`, `local_exit_unique`, `exitWitness`, `IGBlueprint.n22_1` report precisely `[propext, Classical.choice, Quot.sound]`. Final gates/commit/push underway; no source changes since actual verification. C1 can use `IGBlueprint.Lib.N22_1.exitWitness p hp` from `IGBlueprint.Lib.N22_1ExitWitnessComplete` when exact commit is pushed. No conditional uniqueness premise remains.
05:29Z READY STRICT UNCONDITIONAL WITNESS — published team/w1 commit `0a36671f226428153ad785e1c058629f6c4e484c`. Import `IGBlueprint.Lib.N22_1ExitWitnessComplete`; call `IGBlueprint.Lib.N22_1.exitWitness p hp` directly and use `IGBlueprint.Lib.N23_1ExitTransfer.n23_1_of_exitWitness p hp hq (IGBlueprint.Lib.N22_1.exitWitness p hp)` with the original plane graph premise. Actual 22.1 root and exact witness independent imported standard-only axioms, all gates PASS. Lead may merge exact worker tip after review; direct strict witness is available to C1 via authorized integration.
