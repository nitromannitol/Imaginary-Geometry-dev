# Block Q: the tip of the cut (08:56Z, 23 December 2026, ig-general; found by w2, confirmed for the lines by s4)

By hand, nothing compiled.

## The gap
`marked` (board2/x2/Joint5.lean l.381, a3724ac0f9ae) ties the driver to the stub only by
`I.logPoint (I.driver*Complex.I) = I.stub.finish`. If the stub closes a loop exactly at its last time, its tip is a
double point, and two heights of the inner edge read that point. The clause accepts both.

## Counterexample to 79.1 (Joint5 text)
Stub: the segment from 0 to 1, then the circle with centre 2 and radius 1, once around, back to 1. A generated plane ray
begins like this. The filling is the segment with the closed disc; at 1 the outside has two corners, one on each side of
the segment. The ray goes on from the corner between the arriving arc and the segment. Take `driver` = the height of the
OTHER corner, any `force` with `separated`, an outer disc around it with `matched`. All clauses of `marked` hold.
79.1 asks, for every s in (0, modulus), `grows`, so for almost every field a line A from the driver and a cut J with
`growthCut A s J`; J.marked gives a generated ray with prefix `I.stub.join (image of A)`. A generated ray leaves its tip
through the corner of its driver (`PlaneRay.step`: eta(time+t) = inv(tip t), tip continuous from cis(w time)), but A
leaves through the other corner. So there is no J, and 79.1 is false for this cut.
The paper cuts only where the tip is visited once (lem:singlestub), so it does not have this case.

## The clause (Joint6): only the last existential of `marked` changes
```lean
/-- The driver is the height at which the ray's own driver reads the tip. -/
def readsTip (I : AnnularCut) (e : PlaneRay) :=
  Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] (I.driver*Complex.I))
    (𝓝 (cis (e.w I.time)))
-- in marked:  (∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ I.readsTip e) ∧ I.fits
```
- Tip visited once: the clause follows from the others (one corner only), so nothing is lost for the cuts of the paper.
- Tip a double point: it takes the right corner. It is a deterministic condition, not one that holds almost surely.
- Grown cut: define J.driver as the preimage of cis(e.w J.time); then the clause holds by construction.
- Why not `stubMark` or "tip visited once" in `marked`: a grown cut has these only almost surely.
