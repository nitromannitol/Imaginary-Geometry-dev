# 11.4: `trimGate_closed` proved

`N11_4TrimGateStmt.lean` here is `team/c6` `d3ac0efa`'s `IGBlueprint/Lib/N11_4TrimGateStmt.lean` with the one `sorry` filled
(and the helper lemmas above it). No statement is changed. It takes the place of c6's file.

The gates of half the width, `phys k i (z.re/2, z.im)`, are the witness. The new base point is the point `(-1, 1/2)` of the old
first gate, joined to the old one inside that gate, off the other gate and off the hulls, so `firstPart` does not change.
`GateBounds` holds with half the constant, `GateLevels` with the same one.

Compiled with `lean` over a linked copy of `board2/leadq/m_114d/farm` (`team/c6` `d3ac0efa`).
`trimGate_closed` and `trimAltPicturesF_of_parts` depend only on `propext`, `Classical.choice`, `Quot.sound`
(log `board2/w1/logs/N11_4GateAx.log`). The root still takes `TrimGateStmt`, `TrimAltStmt`, `TrimTipStmt` as hypotheses.
sha256 of the file: 2644455fdb77
