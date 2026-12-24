# `LabelRoom`: labels that have it (node 11.4), on paper

**The last words of `LabelRoom` are at `46e1f9c6ecb0` of `team/c6` and contain the condition of part 4 and the clause `FarArc`; they are final.** `FarArc` follows from `farArc_of_uses` in `Lib/N11_4FarArc.lean`. Only `.redraw` is needed.

Read, not compiled. It is written for the words of `Lib/N11_4LabelRoom.lean` on branch `team/c6` (commit `7f953af677c3`, called v3 below; v1 is the version for which `roomScheme` is proved), and it proposes one more condition (part 4), which the same labels have. The words of part 4 are being typed; the commit is named in issue 1. Nothing here is asked for any shape but `.redraw`.

The frozen text of 11.4 leaves the labels free: for all large L and all tests there is a scheme. Order of the choices: first the closeness `rho` of `Tight` (at most margin/16; it depends on the test only); then for each single chord of the compact family its chart, its box and the two paths of part 1; then their distance `d > 0` from the chord and from the closed first patch; then the radius of the discs of the tube and the closeness of the other chords, both at most `d/4`; only then compactness. Neither the test nor an estimate changes.

## 1. One label: from the faces of its box to the walls
μ = the chord of the label, run outward from e; depth is measured from its own offset; H = chart of the box; R = H([−2,1/2]×[−2,2]) = the closed first patch (`boxPatch`, N11_4Model l.357). Your boxes lie at own depth 0.1L to 0.4L (GeoFamily l.270). The gates 0, 4L, −7L (`Good`, GeoFamily l.53–60) give: before the box depth > −0.1L, after it < 4.1L. Let a = last time before the box at depth 4.2L, b = first time after it at depth −7.2L. Then μ(a,b) lies in the band Q = {−7.2L < depth < 4.2L} of the half plane, μ[0,a] has depth ≥ 3.9L, μ[b,1] has depth ≤ −6.9L. For a shield, open Q a little through its own wall. G = complement of Q, connected.
Tool (Janiszewski; `jan_join` in N11_4LrsExt): if p, q are joined off A and off B, both closed, and A∩B is connected, then they are joined off A∪B.
1. Take out of μ[a,b] the piece in the chart. The two arcs left are disjoint and meet G in one point each. Two uses of the tool: the strips along the two walls are joined in Q off both arcs. This curve can meet μ[a,b] only in the piece taken out, and it does meet it: otherwise it would miss the connected set made of μ[a,b] and the parts of the closed half plane beyond both ends of the band (`N10_8FinSep.meets_far` l.135). Follow it from the strip of side s to its first point there and turn off, inside the chart, to a face. So each strip is joined in Q, off μ[a,b], with at least one of the faces H(1±2i).
2. Off all of μ: G∪μ[a,b] and G∪μ[0,a] meet in G, and the face and a point of the strip at depth −L are joined off the second set at depth < 3.9L. The same with μ[b,1]. Then once more with R, which meets G∪μ in the segment H([−2,1/2]). For a shield's own wall stop at the first point of the wall. Result: a path **P_s** from a face to wall s, in Q, off μ∪R. For a middle it can end at own depth −L.
3. **One τ.** If both sides used the same face, there would be an arc from the left to the right ray off μ; but μ joins 0 to ∞ (`meets_far` again). So the two sides have different faces, and this defines τ.
4. Let d > 0 be the distance of the two paths from μ∪R. **Only now** choose the radius of the discs and the closeness η of the other chords of this label, both ≤ d/4. Then P_s misses the closed tube and all arcs of the label.

## 2. The curve γ
γ is constant on [0,t₀], at the face point re = 1, |im| = 2.
**(ii) Unlabelled side** (redraw with wall value 0; free): γ = P_s of the middle. **Walk s, side s:** γ = P_s of the shield, to its own wall.
**(i) Labelled side s.** p = face of the middle box towards s; q = face of the shield's box away from wall s. X = closed tube, arcs, F.K of the middle and everything of the other flank; Y = closed tube, arcs, F.K of the flank on s. By `TightOne` (GeoStmt l.129, ρ ≤ margin/16) every set lies close to its own chord, and the chords are ≥ margin apart. So X∩Y = ∅ in the band and each set is on its chord's side.
- Off X: p, P_s of the middle to wall s, along the wall, back along the shield's path to its own wall, through its box on re = 1 to q.
- Off Y: p, through the middle box on re = 1, the middle's path to the other wall, along it, back along the shield's path to that wall, to q.

One use of the tool gives γ from p to q off X∪Y. **Walk s, other side:** the same γ backwards. J₀ and J₁ are treated separately, each with its own τ.

## 3. The conjuncts one by one
- Half plane on [0,1), start, face, end: by construction.
- Closed patches of `F.outer`: `F.outer = broad` (LabelBox l.35), then 1.4. Arcs `K`: 1.4.
- **F.K:** `cell_box` (GeoOne l.32–36) has `G.K = crossings …`, which are parts of arcs in K. So a curve off the arcs is off F.K. `LabelOK` (GeoCut l.74) does not record this; add `∀ x ∈ F.K, ∃ m ∈ P, x.trace ⊆ m.trace`.
- Other flank: part 2.
- **Window:** γ stays at depth −7.2L to 5.2L in the frame of D (offsets are 0 or L), inside −14L to 8L.
- **(c):** the middle's path ends at (a−1)L < max(a,b)L = `deep 0`; a middle never touches a wall, so one can go along the wall to that point.
- **(d):** `vMid` lies in R, which is blocked already.

**(c) fails for walk s, side s.** Let the test accept one triple: vertical middle, left shield a ray, right shield a ray which dips once and touches its wall in one point at own depth 0, levels monotone. `WallShape` allows this; `covers` with a = b = 0 forces a label. Your box lies at depth > 0.1L, so its wall side is in the pocket which ends at the touching point, and all wall points of this pocket have depth ≥ 0. From the inner face no point of this wall is reached at all. So there is no γ for either τ. The frozen words (`|own level| ≤ L/2`, CutRecords l.117) would also allow boxes at negative depth; I did not examine such labels, since nobody needs this shape. With v2 the member exists, but `TrimGateStmt (.walk s)` then looks false for this shield: its future closes the way to the wall short of the cut.

## 4. One more condition, for the gates
The warning in `N11_4TrimGateStmt` is right: with v3, γ may cross the tube of its own flank. The γ of part 2 does not. So block that too, and end on the face of the flank's box:
```lean
def strand (P : Piece) : Set Sph := closedPatches J.e P.off P.X.broad ∪
  dilation (Real.exp (J.e.sign * P.off)) '' vMid P.X.B ∪ movedArcs J.e P.off P.K ∪ movedArcs J.e P.off P.F.K
def roomBlock (κ : Shape) (s : Side) : Set Sph :=
  J.strand (J.box κ) ∪ (⋃ t : Side, ⋃ Q ∈ J.flank κ t, J.strand Q) ∪
    ⋃ t ∈ {t : Side | t ≠ s}, ⋃ Q ∈ J.flank κ t, boxAt J.e Q.off Q.X.B
def roomGoal (κ : Shape) (s : Side) : Set Sph := match J.flank κ s with
  | some P => dilation (Real.exp (J.e.sign * P.off)) '' (P.X.B.F '' {z | z ∈ roomStart ∧ |z.im| = 2})
  | none => s.physicalRay \ closure (J.e.near (J.deep 0))
```
Then the gate is: from the crossing along re = 1 to the face, γ, and along re = 1 of the flank's box to the first point of the actual flank. The early part of the flank avoids {re ≥ 1/2, |im| ≤ 2}, so this point is on the trimmed flank. `behind` of both flanks lies in the blocked sets. The two gates are disjoint: both miss one chord and start on its two sides; let them leave the crossing on different lines, re = 1 and re = 5/4.

## 5. What to change in your proof, for redraw
Keep `Thin`, `exists_pieces`, `path_of_conn`, `beside_of`. In `exists_way` (LrsExt) replace the target "beyond 35L" by the strip of wall s inside the band, and add steps 1 and 3 of part 1. Prove the same for shields; `FamilyRoom` has it only for families in the open half plane. Replace `side_room` and `along` by the one join of part 2(i). **First in Lean:** step 1 of part 1, the only new topology.
