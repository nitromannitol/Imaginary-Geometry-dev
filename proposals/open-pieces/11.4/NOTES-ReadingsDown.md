# ReadingsDown (11.4): notes

Statement to prove: `IGBlueprint.Lib.N11_4ProtectedStroke.ReadingsDown k p`
(branch `team/s2`, commit fd98e304b54c1d06419d288615cff46052102bfd, IGBlueprint/Lib/N11_4ProtectedRead.lean; the body is `ReadDown`, Lib/N11_4ProtectedStroke.lean l.458).
No proof line written yet.

Already proved (same sha, axioms propext/choice/Quot.sound):
- `protected_stroke` from DepartureStmt, ArrivalLocalStmt, MiddleStmt, `Pieces`, `ReadPieces` (Lib/N11_4ProtectedStroke).
- `pieces_ok : Pieces k p` (Lib/N11_4ProtectedArrPiece): all the chords and wall data.
- `readPieces_of`, `readings_of_up_down` (Lib/N11_4ProtectedRead): ReadPieces from ReadingsUp and ReadingsDown.
ReadingsUp is in work with us.

Data of ReadDown, a.e. x of the reference chord: the first box accepts the zoomed chord with the longer tube X;
m is an `Arc` after the departure, a prefix of mu; after its first top v the chord follows `outer` and Y;
some x' in the broad test E = mTest false has the same record. To show: x in E' = mTest true, and R x = the record.

Proof on paper (read twice; true for every admissible label):
- x' in E with the same middle gives, on the whole middle, `across`, `center` and disjointness from v at both ends.
  Beyond the middle both curves stay far (Through banks of the longer/broad tubes).
- Only `checkArc` is not inherited: splice y = (x up to the bottom v) then (x' after it). y is a simple half chord,
  passes, fromV y = fromV x' lies in checkArc, toV y = toV x; OrderedMatch (near(-40L)) x y; `localTest` of the
  label then gives uses x. Same at the top with y = (x' up to the top v) then (x after it).
- longer.follows is in the hypotheses (narrow start event, Y.follows). R x = crossing.join m since x has no visit of
  v beyond the middle.

Definitions: mTest, middle: IGBlueprint/Labels.lean l.95-110; ArcLabel.uses, localTest, margins: CutRecords.lean l.75-120;
EndBox.passes, toV, fromV: Tubes.lean l.85-100; front, startEvent: BoxData.lean l.60-70; narrowBox: Lib/N11_4Protected l.70.

Coming change: branch `team/c6`, commit 7f11ad88, adds `center0` to MidChord.Arc (not merged here). It only adds a hypothesis
to ReadDown; `arr_of_two`/`arrPiece_of` must then supply it (the clause is measurable like center1).
