# 11.4, `ReadUpR` and `ReadingsUp` (proved) and `RedrawnMiddle` (open)

Folder `ReadUp/`. The files stand on the branch `team/s2` at `afd65552`; put them beside the modules of `IGBlueprint/Lib` there.
Order: `KLevel`, `RedrawnUp`, `RedrawnCover`, `ReadUpGen`, `ReadUpMain`, `ReadingsUp`.

* `ReadUpMain.read_up_redraw`: `ReadUpR` for the redrawn chord. Standard axioms. Hypotheses: the two labels of the middle, the
  two heights, and one more, that almost every `x` in `C.mTest L D out false` has `x.openTrace ⊆ (redrawData k p S).region`.
  It does not need the tie of the index and of `J₀.h`, `J₁.h` to the copy, and nothing of it uses `Admissible`, `Clear`,
  `RedrawDensity`, `SideStmt` or `WalkStmtW`.
* `ReadingsUp.readingsUp` (`IGBlueprint.R11w.Redrawn.readingsUp`): `ReadingsUp k p` of `N11_4ProtectedRead`, word for word, for
  every ordinary `k` and valid `p`. Standard axioms. It rests on the new `read_up_full` of `ReadUpMain`; the other theorems of
  `ReadUpMain` have their old statements. It is the hypothesis `hU` of `n11_4_of`.
* Open and free: `RedrawnMiddle` (`RedrawnUp`), and the statement on the open trace just named.
* `RedrawPieces` in `RedrawnCover` is the old text WITHOUT the tie. It is false as written. Use the text with the tie.
