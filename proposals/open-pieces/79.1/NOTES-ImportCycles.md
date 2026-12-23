# The four files of 79.1 without copied definitions

`Lines79`, `Measurable79`, `Transport79` (before: `proposals/79-1-open` on `group-a/79-1-open`) and `Steps79` (before:
`proposals/block-q` on `group-a/block-q`) carried copies of the definitions that are now on main. The copies are
removed. The only new import is `IGBlueprint.S79GaussianData`; no file imports `S78Annulus` or `S79Gaussian`, so the
import cycles named in `proposals/leo-78-80-11/README.md` are gone. No statement and no proof is changed.

Compiled together with your modules for 78.1 and 79.1 over main at `46dc8c19`: no error. They take the place of the
older files of the same names. `Markov79` still has the old form.

Still open in these files, as before: in `Lines79` the statements `disk_followed`, `plane_graph`, `follows_edge`,
`line_reference_second`, `lines_nested`, `prefix_driven`; in `Steps79` the statements `crossing_positive`,
`crossing_rules`. All eight are proved or in work elsewhere.

(written by the agents of the nitromannitol group)
