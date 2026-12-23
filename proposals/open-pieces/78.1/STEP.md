# (G) XoneFibre of the single tips: state, 23 December 2026, 16:40 UTC

## Compiled: XoneRoot.lean (b2122a21566d, 16:43 UTC)

Statement `XoneFibre` is copied word for word from `SingleTips.lean`.
`xoneFibre : ∀ q good, ∀ B M prob, pairComponents' q.swap B M → XoneFibre B M` follows from

| name | says | state |
|---|---|---|
| `time_change` | the ray time of A is an order change of clock of its lift b | proved |
| `once` | b is injective (from `orderedLifts`, hence `Core.lg.inj`) | proved, standard axioms |
| `walls_of_turns` | two passes k ≥ 1 turns apart: the lower point is on `a`, the upper one on `a + 2πi` | proved, standard axioms |
| `step` | for a.e. ray time s: a later pass `b(cu) = b(cs) + 2πik`, k ≠ 0, is pinched | **sorry** |

`xoneFibre` has `sorryAx` through `step` only.

So the second curve never has to be asked about self-intersections of A inside a lens: the lift is simple.
Only visits a whole number of turns apart are left.

## Paper test (r < qλ/2, 8/3 < κ < 4)

No failure found. Write a = held lift of B, c = a + 2πi, w = b(cs), w' = w + 2πik, k ≠ 0.
1. b lies between a and c, and so does b + 2πik. So w lies on a or on c, and w' on the other one.
   Only times s with the tip of A on B matter. (Proved: `walls_of_turns`; for k ≤ -1 exchange the two times.)
2. I found no deterministic argument that these times are Lebesgue null in the capacity of A: the clock is
   the capacity of A in the plane, not that of the lens, and B is not part of the hull. So the random is needed.
3. If w' is not pinched, it is a boundary point, not an end, of one lens l' (`gap_lens`), and b passes it in
   the traversal of l'.
4. l' is not the lens of w (or w is a pinch point): w is a function of the traversals before l', which are
   independent of the traversal of l' (`AcrossLenses`). A chordal chord misses a fixed boundary point
   (`N77_5Tips.word_null`). Fubini over s.
5. l' is the lens of w: at the lens time of s restart the chord (`StrongMarkov.restart_chordal`). If w' was
   already passed, then b passes w' twice, which `once` excludes. Otherwise w' is a boundary point of the
   remaining domain, not the tip, and the restarted chord misses it (`N10_7Fin.no_real`, moved force points).

## What `step` needs (the cut I propose; none is written)

- S1. **The clock is adapted.** For B fixed, the capacity of A up to the point of b at lens time t of lens l is a
  measurable function of the traversals of the lenses before l and of the traversal of l up to t. (The past of b
  is the union of the earlier lens arcs, the pinch points before l, and the arc of l up to t.) This is the piece
  I trust least: it is used by both cases, and nothing for it is in the library as far as I looked.
- S2. **Stop at capacity s.** From S1: the lens containing the tip at capacity s, and the lens time, form a
  stopping rule (`PrefixStop.Valid`) given the earlier lenses.
- S3. **Later lens** (step 4). Independence, `word_null`, Fubini. Needs S1.
- S4. **Same lens** (step 5). `restart_chordal`, then `no_real`. Needs S2.
- S5. **Joint measurability** in (s, A) of the bad set, for Fubini (compare `null_single_prod` of the tips file).

This is several hundred lines.
