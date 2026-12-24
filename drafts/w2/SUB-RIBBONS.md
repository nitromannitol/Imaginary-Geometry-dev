# 78.2 sub_ribbons (c5 Root.lean 35673de7faad, l.1020): test of the statement, w2, 23 Dec

Verdict: TRUE as stated. `hs` is not used.

- N n := Z with inner := inner ∩ W n, endFlanks := endFlanks ∩ (base ∪ receive s); chart, outer, ends, model unchanged.
- K := closure (oneEdge \ receive s). W n := points of the plane with norm < n+1 and distance > 1/(n+1) from K.
- Far-flank corners: `flankFull` speaks only of `outer`, which does not change. Nothing to check there.
- Entry = pole cannot occur: closure inner ⊆ outer ∪ endFlanks ⊆ strip ∪ base ∪ oneEdge (sectorFull gives
  endFlanks ⊆ base ∪ oneEdge), and none contains pole. So closure inner is a compact set of the plane.
- Entry is off oneEdge (firstTime = 1), exit is in receive (relatively open in oneEdge): both ends are off K.
  So endsFull and sectorFull survive (chart continuous on closure half).
- Exhaustion: a landing curve meets oneEdge only at its finish, so its whole trace is compact and off K and pole.
- valid: a point of closure(inner ∩ W n) on a dropped flank would lie in oneEdge \ receive ⊆ K. Excluded.

Proof: Lib/N78_2Trim (exists_trim) + board2/w2/e5/sub_proof.lean (the body for c5's theorem).
