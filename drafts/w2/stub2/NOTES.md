# stub_lenses (node 78.1): state at 23 Dec 17:10 UTC

## What compiles (folder `W2S/`, scripts `../check_stub2.sh`, `../check_outer.sh`, `../check_glue.sh`)
* `StubRoot.lean`: `IGBlueprint.E3.stub_lenses_of`, the conclusion of `stub_lenses` word for word.
* `StubFaces.lean`: `facesAreLenses : FacesAreLenses`, proved.
* `StubOuter.lean`: `outerFromChords_of (hS : OuterSuffix) : OuterFromChords`, proved.
* `StubGlue.lean`: `stub_lenses_of_open`, `stub_lenses` from `OuterSuffix`, `SecondFromStub`, `OuterMeasurable`,
  `FirstGeometry`.
* `BlockQ2.lean`: the task's words file with its sections `S77OrderedData` and `S77SupportData` replaced by imports
  of the main tree (needed to use the library). `retainedPair` and `singleEnds` then come from the main tree and differ
  from the task's words; `stub_lenses` does not use them.
`E3Words.lean` and `E5Rules.lean` contain `sorry` for other nodes; the theorems above do not depend on them.

## Open
1. `OuterSuffix` (`StubOuter.lean`).
2. `SecondFromStub` (`StubRoot.lean`).
3. `OuterMeasurable` (`stubOuter_aemeasurable`, res-w16). 4. `FirstGeometry` (`geometry_ae`, 77.5).

## Notes on OuterSuffix (paper only, no Lean)
a = heldLift A, b = relativeLift a B, S = orderedPrefix A s. Spans of the lenses along a and b: `N77_5Second.Span`.
1. In the order along b all spans of enclosed lenses (index in faceIdx S) come before all spans of the others.
   Uses the order clause of `GoodSecond`, `span_disjoint`, `wall_disjoint`: an outer lens before an enclosed one along a
   would have its walls before the cap time, so it would be a face.
2. sigma = the infimum of the starts of the b-spans of the outer lenses (0 if there is no enclosed lens). Points of b
   after sigma lie in the closure of the outer chords (`N77_5Second.exists_param`).
3. accessTime s (A, B) is the time of B that corresponds to sigma (`N67_1Fin.exists_pic`).
4. b.packedLine ends at `pt 1` (not at the pole; `expPacked (pt 1) = pole`).
Step 1 is the one I trust least: it needs the geometry of the filled stub.

## Notes on SecondFromStub (paper only, not analysed far)
The map h may not see A, so the charts of the enclosed faces must be functions of the stub. On paper `Lens.scaled`
fixes the chart on the closed half disc (the point of norm one goes to the first point of `planeList` in the face), and
`exp` is injective on the gap, so this looks right. What is left is that faces and charts depend on the stub in a Borel
way, and that B is put together from the outer part and the enclosed chords by a Borel map.

## Paper test not recorded
The order for this piece asked for a test on paper before Lean: stub simple (`accessTime = 0`), stub touching itself
(`rho < k/2-2`), `8/3 < k < 4`, and an enclosed lens that ends at the access O. No record of that test exists. Do it for
`OuterSuffix` and `SecondFromStub` first: neither is known to be true.
