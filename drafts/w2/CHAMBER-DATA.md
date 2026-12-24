# 78.2 chamber_data (c5 Root.lean 35673de7faad, l.1034): test of the statement, w2, 23 Dec (paper, not compiled)

Verdict: no counterexample; TRUE on the block Q records.
- It NEEDS the block Q `receive` (edgeAngle). With main's `receive` (|im z - a - 2π off| < π) it is false when
  edgeAngle(y) - y passes π: a part of the receiver then reads the next lift, the data there differ by r, one side's
  sum is below crit, and no word satisfies both Side773 and the kernel read. The seal file has the right form.
- Pockets: none. A chamber needs a common point of the two pieces. A contact of the held path or a lift with the base
  on the other side of the moving path's start would close that start off; then the disjoint ribbons contradict.
- k range: base sums are left, right > -2 (second path) or 0 (first path); receive sums are -2 and k-4. All > crit
  = k/2-4 for every k < 4. `ready` only looks at the marks at 0. So 8/3<k<4 adds nothing here.
- W s Z: marks at 0 (base sum) and one mark at the place where the side leaves the base flanks for the receive
  flanks. Base flanks come before receive flanks on each side of the ribbon (planarity). Depends on (s, Z) only.
- Work in a proof: (i) one chamber with enter = start; (ii) a terminal word for the chamber re-marked at C.exit;
  (iii) C sits in it and its frontier holds the whole receiver (matched); (iv) paths of C are crossing with A
  a.s. (no hit where the sum is 0); (v) kernel restricted to landing in C = C.stopped. Large: (i), (iii) are planar.
