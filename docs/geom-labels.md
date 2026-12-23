# `geom_labels`: the paper proof and the module plan (23 Dec, second version)

`BoxData.valid` here has the new clause of 42e52884 (branch leo/box-valid, not on main): a member of the compact
family is simple, starts on `v`, finishes on `w` and has its trace in the strip part `0 ≤ re ≤ 2`. The same
predicate is `Lib.N11_4R.boxValid` (Lib/N11_4Repaired).

## State (23 Dec, 18:17 UTC)
`geom_labels` is not proved, and work on it is stopped: `Admissible` of 11.4 is being strengthened (its clause
`Clear` is too weak), so the words of `geom_labels` will change.
- Lib/N11_4{Rel,ArcSets,Arcs}.lean compile.
- Lib/N11_4SchemeRootStmt.lean: the statement with `sorry` in `geom_labels` only; `apart_of_tight` and
  `SchemeStmt` from `geom_labels` are proved. It imports Lib/N11_4Models and Lib/N11_4Check, which are on
  branch team/c6 (42d590d5) with what they import, not on this branch. It compiled with those files on 23 Dec
  at 12:14 UTC and has not been compiled over the modules of this commit.
- Lib/N11_4SchemeRootDraft.txt: a full proof text of `geom_labels`, never compiled. It changes two statements:
  `gates` has 18 entries (adds -20, 20), and `Data.Tight` asks the longer tube only of the chords which pass the
  longer test (field `long`), not in `mid`.
- Lib/N11_4{Member,Thin,Witness,Family,Cell,Label,Routes,Sep}.lean.txt: never compiled.

Not blocked: crossings in `K` need not be first hits (Lib/N11_4Repaired). All work in turned coordinates
(end `e` at 0); apply `e.turn` at the end.

## Proof
1. Long models. `M(c)` = the sub-arc of a good chord given by `subarcIn` (in `T.middle` / `T.edge s`), outside it
   the chord is beyond level 40L. `m` = a limit of `M(c)`. Closed properties pass: simple (family), noReturn at
   the gates, WallShape, ends beyond ∓40L. Active side: `displacement = ±wallValue ≠ 0`, so the arc is not on a ray.
2. Box of `m`: a point `z` of `m` in `H` at level about `-L/5` (first hit, then nearby point off the wall).
   `exists_straighten_simple_arc` gives `G`; `B.F = turn ∘ pt ∘ G(ε ·)`, `m` is the real line of the frame.
3. Track: for `c` with `M(c)` close to `m`: times `τa < τb` of `c` outside of which `c` misses `B.area`, and on
   `[τa,τb]` frame coordinate within 1/10 of a monotone `x` from -9/2 to 11/2. Gives `passes`, `Straight`,
   crossing in `|im| ≤ 1/2`.
4. Tube: patch 0 = `F''{-2<re<1/2, |im|<2}`; small discs along `m` down to its first hit of -8.5L, then
   `e.near 8L`; `longer`: further discs to -16.5L, then `e.near 16L`. Patches ≥1 miss `Q = F''[-1,2]×[-1,1]`
   and `F''{re ≥ 1/2}`.
5. Central pieces `x(c)` = `fromV c` up to first 20L. Second cover: `μ_j` in the closure of
   `{x(c) : M(c) near m}`, `midK_j = closure ∩ closedBall μ_j δ`. (All members near each other: needed for `Tight`,
   first hits of 20L jump.) `F.K` = initial parts of members of `midK_j` up to a point of `w`, in `[0,2]×[-1/2,1/2]`.
6. Finitely many labels (two finite covers); each with a representative good chord. `Tight ρ` by smallness.
7. `Inner`: fixed stage from `exists_two_ended_jordan_chart` (N25_6JordanEnds) on the image of
   `[-1,r]×[-2,2]`, composed with `turn`.
8. Routes. `Φ_η(w) = |w| e^{i(η + (1-2η/π) arg w)}`: fixes 0, commutes with dilations, injective, pushes off the
   wall. Route off `x` = connector in the box from `x.start` (left of `v`, or along `|im| = 1`) to the first
   entry into `Q` of `Φ_η(exterior arc of a curve using the label)`, then that arc to 0. `midRoute`: the
   representative. `Routed`: the arcs `u`, `w` of the configuration in `Realized` (disjoint by `Setting`), boxes
   and tubes apart by `apart_of_tight` (so `geom_labels` moves below it; statement unchanged). No 10.9, 11.2.

## Modules (Lib)
N11_4Track (3) · N11_4ArcBox (2) · N11_4Route (8) · N11_4Tube (4) · N11_4FixedChart (7) · N11_4SubArcs (1,5) ·
assembly in SchemeRoot (6).
