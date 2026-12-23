# Addendum, 23 December 2026, 09:37Z

Row "OuterObservation.height, .matched" of TABLE.md, and the last line of RELEASE.md: the Lean member of `matched` is compiled now.
`Matched.lean` (sha256 c6c86fc95ee0, by x1, receipt 1223-093244-neon3) contains the data files of BlockQ 7f6dd1ec8e95 and proves
`IGBlueprint.matched_cut`: from any marked separated cut one gets a marked separated cut whose outer datum is matched.
Axioms: propext, Classical.choice, Quot.sound. With `N78_Member.exists_marked` (s1, 17b8a03a) the hypotheses of 79.1 on the cut
(`marked`, `separated`, `outer.matched p`) are therefore satisfiable together, for every p. No word of BlockQ.lean changes.
