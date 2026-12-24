# SingleTips P u for a.e. u, without 77.1 (design on paper, nothing in Lean yet; 2026-12-23, igx-w2)
Goal: P-a.s. Leb{s : the point e.eta s (e = coordinateRay x.1) is visited twice by x.1} = 0; Fubini in u gives H(u).
Same for the reversed pair (resampling_rev). Visits of x.1 and x.2 to a point w are read on the log cover, where the
lifts alternate in vertical order (orderedLifts: a <= b <= a+2 pi i), so lifts through one point of w form an
interval in the order, x.1 and x.2 alternating (sandwich). A visit is FORCED if lifts of the other curve pass w
both above and below it; a visit in a lens closure minus entry/exit is the only unforced kind.
(E) earlier visits: Leb{s : eta s in eta(-inf,s)} = 0 for EVERY generated ray (N38_6FinOccB.occStep on inward r, r rational).
(F) x.2 | x.1: w = eta1(s) is x.1-measurable; each lens traversal is chordal in a Jordan lens (Lens.valid: chart is a
    bijection of closures) and avoids the fixed boundary point w (N77_5Tips.word_null). So every visit of x.2 to w is forced.
(G) x.1 | x.2: a traversal after the visit at capacity s (later lens: independence AcrossLenses; same lens after a
    rational lens time tau: chordal Markov) avoids every translate of w. So every visit of x.1 after s is forced. Uses Fubini
    over s against the past, then word_null.
(T) conclusion: let x.1 visit w at s (first visit, by E) and once more. The topmost and bottommost visits of both curves are
    x.1 visits by (F) (an x.2 extreme visit would be unforced). They are different lifts, so one is not the visit at s,
    hence later, hence forced by (G): x.2 lifts above and below it, so it is not extreme. Contradiction. So one visit.
Lean cost: (E) small; (F) medium (chart to H, word_null); (T) medium (topology of lifts: every point of x.2 is in a lens
closure or on a-cap-c; sandwich); (G) largest (capacity of the past measurable in lens traversals; chordal Markov).
