# `terminal_limit`, half proved

`TerminalLimit.lean` has the statement of `terminal_limit` (`MeansFlowRoot.lean` on `team/w3`), word for word, with a proof that has three `sorry`s left. It compiles over `QScratch.MeansGiven` of `team/w3`.

Proved: the points `g w` converge in the closed half plane to one boundary point `ξ`; the chart sends `ξ` to the edge point; `ξ` is not the entrance; so `ξ` is the pole or a real point `x ≠ 0`; the end of the proof from the limit at `ξ`; the limit of the mean at a real point off the breaks, with the height of the terminal word there.

Open:
1. at a real point `x ≠ 0` off the breaks: the turning `τ` of the chart tends to `π/2` for `x > 0` and to `-3π/2` for `x < 0`;
2. at a real point which is a break of the word: the height does not jump there, or the edge point is not of the kind allowed by `hy`; this needs that `edgeAngle` is continuous and strictly increasing;
3. at the leave (the pole): the mean turns by the total jump of the word and the turning undoes it.

You have what is missing for the most part: `edgeAngle_mono`, `edgeAngle_continuous`, and the change of the turning along the real line by reflection in `N78_MvpTur` and `N78_MuaTur`. The turning along the outer edge, which is a straight line, is the case to be added; `ChartTurn` fixes it only near one point `x > 0`.
