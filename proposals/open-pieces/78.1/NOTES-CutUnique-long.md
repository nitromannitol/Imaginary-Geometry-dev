# Are the chosen cut and crossing pair unique? (78.1, `trial_measurable`)

Paper check, 23 December. Not formalised. Words: PiecesE3 (`cutProp`, `crossProp`), `AnnularCut`.

**Answer: yes, on the set where the trial uses them** (`x.1`, `x.2` proper, `CutGood o x s`). For every such `o`, `x`, `s`
there is at most one `I` with `cutProp o x s I`, and at most one `B` with `crossProp I x B`. The words of the choice need
no change.

## What is fixed

`I.outer`, `I.stub`, `I.time` are fixed by `cutProp`. Left: `modulus`, `driver`, `force`, and `B`.

1. `modulus`: `marked` gives `Extended I.map (ring) I.region`; the conformal modulus of the region is an invariant.
2. `I.map`: given outer datum, stub and modulus it is unique. The normalisation `diskLog → 1` at the outer point excludes
   the inversion of the ring and fixes the rotation; outside the closed ring the map is `pole`.
3. `driver` mod one turn: `logPoint(driver·i) = stub.finish` with `readsTip e`, `e` generated with prefix `stub`. The ray's
   map composed with `logPoint` is one to one on the inner edge mod one turn.
4. `force` in `(driver, driver + turn)` (`separated`): suppose `f < f'` both satisfy `stubMark`, with time functions
   `m₂` (for `f`, nondecreasing on `[f, ·]`) and `m₁'` (for `f'`, nonincreasing on `[·, f']`). On `[f, f']`,
   `stub.run (m₁' y) = stub.run (m₂ y)`. Not `m₁' = m₂` everywhere, else both are constant and the boundary values of the
   ring map are constant on an arc. So there is a time interval on which the stub runs through points it visited at
   other times. A generated chain never does: its capacity increases strictly, so no later interval of `η` lies in the
   earlier trace (same trace would give the same complement, with two different capacities).
5. The joint shift of `(driver, force)` by whole turns: all clauses of `marked`, `separated`, `stubMark` are invariant.
   `crossProp` is not: `receive` asks `edgeAngle(Im finish) - 2π·offset` to lie in the receiver. `edgeAngle(y + 2π) =
   edgeAngle y + 2π`, and each receiver is shorter than one turn (the two are nonempty with disjoint images on the
   circle, `outer.good`). So at most one shift has a crossing pair.

## The crossing pair

`B_i` starts at the given point of the inner edge, ends on the outer edge at time 1 only, and `B_i.map (logPoint ∘ value)`
is the piece of `x_i`. Let `B, B'` be two such. A curve has a representative without constant intervals, and
`logPoint ∘ B` has none either, so the two representatives may be taken with `logPoint (b t) = logPoint (b' t)`. In the
open strip `logPoint` is a covering of the region less the hull, so there `b' - b` is a locally constant multiple of one
turn. Let `J` be an interval where `b' - b` is not such a multiple; then both are on the inner edge on `J`, with
`x_i(t) = stub.run (a t) = stub.run (a' t)` for their time functions. If `a ≠ a'` somewhere on `J`, the stub runs twice
through an interval, excluded as in 4. So `a = a'` on `J`: the two points are the two sides of the stub at one time. They
come together only at the tip (`driver`) or at the initial end (`force`, when there is no contact). At the right end `τ`
of `J` (it exists, since near time 1 both are in the open strip) they coincide mod one turn, so `x_i(τ)` is the tip or
`pt 0`, with `τ > 0` on the piece. Excluded: `x.1` visits the tip once, at the start of its piece (`singleTip`); `x.2`
does not visit it (`CutGood`); both visit `pt 0` at time 0 only (proper). So `J` is empty, `b' - b` is constant, and it
is 0 at time 0. Hence `B = B'` as curves.

## What this uses

Conformal rigidity of the ring; strict growth of capacity along a generated chain; boundary values of the ring map not
constant on an arc; the covering property; proper paths; `singleTip` and the tip condition of `CutGood`; `outer.good`.
No almost-sure property of the paths beyond these.
