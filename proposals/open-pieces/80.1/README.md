# 80.1 from three statements of 79.1

Root: `Root80Top.lean`, theorem `IGBlueprint.QSep80.n80_1_lines`. Its conclusion is the text of `n80_1` in `IGBlueprint/S80Clock.lean` on `main` (with `M.matched p`). It depends only on the standard axioms.

Hypotheses which are left, all from 79.1:
1. `gr : Grow p M` — the clause `grows` of 79.1.
2. `nest` — two first lines before levels of the same field are nested (`lines_nested`).
3. `fol : LinesFollow p M` — `ref_follows` for the cuts of 80.1.

Proved here: the asymptotics at the pole (`Asym80`), the energy (`Energy80`), strict monotonicity and the Lipschitz bound of the modulus in capacity time (`Root80C`, `S3Facts`), separation of the levels (`Sep80`, `Sep80Ord`, `Sep80Red`, `Sep80Free`), `Once`, the Gaussian law of a marked cut (`GaussProb`), the coupling with the radial run (`Coupling80`).

Order: S3Facts, RefS4, Sep80, GaussProb, Root80C, Energy80, Asym80, Root80_1, Sep80Red, Sep80Ord, Sep80Free, Coupling80, Once, Root80Top. The files are written as modules `IGBlueprint.QScratch.NAME`; the modules `IGBlueprint.Lib.N79_*`, `N80_1*` and `RingGrowth*` which they import are on this branch. They were compiled over the words of `main` (`import IGBlueprint.S81EndsData`).

`RefS4.lean` still contains three `sorry` (`disk_followed`, `plane_graph`, `follows_edge`). `n80_1_lines` does not use them. `RefS4.lean` is a part of `79.1/SecondLine.lean`: its 87 declarations stand there with the same names and the same statements, so never import both. `79.1/Lines79.lean` has many of these names too. Lemmas that `Coupling80` needs from it: `ref_follows`, `ref_ordered`, `ref_glue`, `ref_chart`, `ref_line_runs`, `collar_equivalent`. For the join, keep one copy of them and import it in `Coupling80` in place of `RefS4`. This exchange has not been compiled.
