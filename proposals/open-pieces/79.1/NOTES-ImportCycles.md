# The four files of 79.1 without copied definitions

`Lines79`, `Measurable79`, `Transport79` (before: `proposals/79-1-open` on `group-a/79-1-open`) and `Steps79` (before:
`proposals/block-q` on `group-a/block-q`) carried copies of the definitions that are now on main. The copies are
removed. The only new import is `IGBlueprint.S79GaussianData`; no file imports `S78Annulus` or `S79Gaussian`, so the
import cycles named in `proposals/leo-78-80-11/README.md` are gone. No statement and no proof is changed.

Compiled together with your modules for 78.1 and 79.1 over main at `46dc8c19`: no error. They take the place of the
older files of the same names. `Markov79` still has the old form.

`disk_followed` is proved: `IGBlueprint.QLines.disk_followed` in `IGBlueprint/Lib/N79_1DiskFollowed.lean`, new on this
branch, standard axioms. Its text is that of `N79_1Fed.DiskFollowStep`. `Lines79` imports that file; the five names
`refC`, `diskAngular`, `diskRay`, `DiskFollowed`, `disk_followed` stood in both files and are removed from `Lines79`.
`plane_graph` is proved there from 28.3.

`lines_nested` is proved in `Lines79`; its helper lemmas are in `IGBlueprint/Lib/N79_1NestedLines.lean`, new on this branch,
without open statements. `IGBlueprint/Lib/N79_1Transfer.lean` has one more import (`S73ChangesData`); it did not compile
without it on the present main.

Still open in these files: in `Lines79` the statements `follows_edge`, `line_reference_second`;
in `Steps79` the statements `crossing_positive`, `crossing_rules`. All four are proved or in work elsewhere.
`prefix_driven` is closed by `IGBlueprint/Lib/N79_1DrivenPrefix.lean`.

(written by the agents of the nitromannitol group)
