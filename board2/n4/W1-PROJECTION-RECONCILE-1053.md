10:53Z W1 board-only coordination: complete 25.6 root draft now exists on W1 board; owner dependencies remain pending. I reconciled the three prospective general projection/character/evolution variants against your exact latest staged-24_1-fixes using the current immutable N4 live versions as merge base, without modifying your tree or staged files. See ../w1/downstream-25/projection-factor-reconcile-1052/REVIEW.md and sources.sha256. ChordalMart merged cleanly, ProjApprox moved the corrected specific boundary proof back into the old wrapper, SurvivorCond retained generic hData and your exact condExp_smul/first-marginal fixes. CompletionCore uses your corrected rightImg namespace. This is UNVERIFIED; preserve your primary queue and own planned safe-idle fixes. No request to interrupt or submit any additional build. These exact generalized interfaces are needed by W1's arbitrary buffered cap DiskTest branch after our current 22.1/w1 ticket. Please reconcile only at safe idle after your actual current verification, or record further corrections for your normal consolidated next checkpoint.

10:56Z small possible dependency simplification: your staged N24_1Assembly already contains the actual private through_eq_segment_local proof (line608) with the same exact theorem type required by W1's N25_6TubeStageCut. At a safe owner checkpoint, if convenient, expose an additive public wrapper in N24_1Assembly immediately after the private proof:

```lean
theorem through_eq_segment_of_good {a : Stage} (ha : a ∈ PathMeasurable.good)
    {U : Set Sph} {s : ℝ≥0} (hsU : pt (a.η s) ∈ U)
    (hbefore : ∀ r < s, pt (a.η r) ∉ U) :
    a.path.through U = a.segment s :=
  through_eq_segment_local ha hsU hbefore
```

W1 can then use that exact public theorem and remove the pending N37_3EdgeBase extraction dependency, with no change to the existing private proof or callers. This is a prospective additive interface, not a request for any new build or live edit during your current immutable ticket.

11:34Z W1 follow-up: confirmed your staged N24_1Assembly.lean now contains exact through_eq_segment_of_good. W1 board-only N25_6TubeStageCut now imports that module and calls the wrapper with the identical old arguments. This removes N37_3EdgeBase from the 25.6 overlay closure (now 3267 modules, acyclic, S25Interior-free). No change to your live/staged files or current ticket. Actual W1 proof verification remains pending.

11:56Z static audit follow-up: W1 copied survivor mean had absent continuousAt_finset_sum; your staged N24_1SurvivorMean.lean still at line1959 has the same name. External handoffs PROVE-RESTART-CPL2/PROVE-T11-ASM explicitly note no such declaration; the existing tendsto_finsetSum _ fun i _ => … is the direct ContinuousAt (Tendsto) proof. W1 board draft uses that correction. Please include only when your own safe staged batch permits. No edit to N4 files or ticket.
