# mark_access (78.1): what is known

Everything below is on paper.

**What the hypotheses do give.**
- **After the mark (proof sketched below, not written in Lean).** Let t_O be the first time the second path hits the mark. From t_O on, the second path is never in the interior of K. Here is why:
  - Up to the frontier of the region, `logCrossing I true x.2 B.2` gives that piece of the path as `B.2` passed through `logPoint`.
  - `B.2` lies in the closed strip and avoids the pole, so its image lies in the closure of `I.region`. That set does not meet the interior of K, because the interior of K is open and disjoint from `I.region`.
  - After that, the append identity in `crossProp` makes the rest of the path a piece of `o.paths.2`. That trace lies outside `o.region`, which contains K.
- **No contact (`m₁ force = m₂ force = 0`).** The mark is `stub.run 0 = pt 0`, which is where the second path starts (`properCurves`), so t_O = 0. By the point above the path never enters the interior of K, so the access time is `sSup ∅ = 0`. Both sides are 0.

**The missing part.** In the contact case (`m₁ force ≠ m₂ force`), the mark is a self-contact of the stub. It differs from `pt 0`, because x.1 does not return to `pt 0`, so t_O > 0. For the equation to hold, the access time must also equal t_O. That needs two facts:
1. `pt 0` lies in the interior of K (the last loop of the stub encloses the start).
2. Before t_O the second path never leaves K. It must be in the interior of K at times arbitrarily close to t_O.

This is the second item of lem:singlestub (IG.tex 34576–34697: "the q portions inside K are the … chords …, the remaining q starts at the access O"). Its proof also needs planar topology of the Jordan-curve kind.

None of this follows from `cutProp`, `crossProp`, `stubMark` or `marked`: they say nothing about the second path before the mark. It can only come from `OrderedResampling`, and only by proving lem:singlestub from scratch:
- The open piece `geometry_ae`, which is not a hypothesis here anyway, covers only x.1's own `stubGeometry`.
- IGBlueprint/Lib has only that same self-geometry (N77_2Fin*), and it cannot be imported.

**Ranges of κ.**
- **κ ≤ 2 and 2 < κ ≤ 8/3:** the stub is simple, so only the no-contact case occurs, and the statement follows as above.
- **8/3 < κ < 4:** contacts occur with positive probability. The statement is true there almost surely, but this half has no source.


**What would finish it.** A hypothesis giving lem:singlestub's second item for the cut, or a library lemma that proves it. With that, the proof is the after-mark argument above plus this fact.