# WallChange and the middle after the redrawn crossing (11.4): paper check, 23 December 2026

T = `fixed/IG.tex`, our corrected text of the paper. Part 1 is about `WallChange`, `past_ok`, `crossing_lift`; Part 2 about the two clauses `center₀`, `center₁` of `MidChord.Arc`.

## Part 1. The middle after the redrawn crossing

**Verdict: (a) TRUE AFTER CORRECTION; (b) the change of the walls is node 11.1 with ONE gate. For all 0 < kappa <= 4.**

**The common object.** Not the domain slit only by the crossing (it is doubly connected, and it hides the two different `alt`), but the PROTECTED chord whose past is the redrawn departure u' itself: y = (walls c, past u'). `MiddleStmt` speaks of every admissible chord, not only of sampled ones, so it may be used for y although u' has probability 0 under the protected law. Then `SupportBefore`, `ArcsClear`, `AvoidAC` and the countable cover by u_i all drop out.

**Chain.**
0. `protected_null` up to the record `f0` (11.3, 11.1). Stop there.
1. The law of the crossing of the redrawn departure is << `F.base k` (11.3 `restores`; `DepartureStmt` at `.redraw`).
2. `MiddleStmt` `.free` at y, with `cmp_ac`: a null set Q of middles for the reference record is null for y.
3. **WallChange**, y -> x' (same past u', walls of the redrawn chord): 11.1 on countably many tubes. An arc of x' is an arc of y.
4. `redrawn_null`.

**WallChange, exact statement.** Let a (walls with the shields added, S = the added shields) and b (walls without them) be chord data with the same region off S, P a simple path in the open half plane with launch P.finish, all sums 0 on P off S, V closed. Let A = {m : m runs through V, ends in V, stays in the region of a, and its part through V is in W}. If b.law k A = 0 then a.law k A = 0.
*Proof.* Chart phi with the tip -> 0 and a small interval I' round 0 without marks; psi = cup∘Moebius; tubes {|w| < rho_n}, rho_n -> 1; as gates half annuli of small width in the wide form (`N11_1W`); at the gate the readings are 0 = 0; the targets lie in the outer cap. 11.1 gives << on every tube with its own constant; a countable union gives <<.
*Lean models:* `N11_2FinBox.lean` (`cmp`, `cmp_valid`, `box`: a complete use of 11.1 with one gate); `N11_4CupPart.lean` (`Frame`, `partK`, `isComp_K`, `clearW_K`, `validW_K`; but its marks sit only at 0, +1, -1).

**y is admissible, but not by `sd k J0 (base k p) D0 u'`** (its `gateBack` is an epsilon). Take the past chord with the two domains D0, D1, the word `segWord (p.protectedWord k) P`, the chart `segChart P`, walls c and past P, where P = the redrawn departure zoomed to its end.

**Tests.** 8/3 < kappa < 4: the density is finite on each tube, but there is no single constant; only << holds, and that is enough for `Copy.compare` (12.2). kappa = 4: the same. A free side with weight near -2 does not occur in the redrawn part (`hw : p.one = none`).

**Where the text says it** (T = fixed/IG.tex, sha ea18c373059e): the completion before v is a fixed path chosen from [v,w] alone (T 5829-5834, "Do likewise before v"); the change of the walls is T 6000-6013: slit chart, "a relative tube with a common initial cap and a buffered crosscut", countable exhaustion, lem:separatingGaussian. That is WallChange with its one gate (the crosscut; the tip lies in the common cap, so no gate is needed there).

**Why no path before the crossing has to be compared.** `MidChord.record` = (heights, walls, crossing). The protected chord x (walls c, past u) and y (walls c, past u') have the SAME record, so `MiddleStmt` gives law x ~ R(record) ~ law y on recorded arcs in one step. This needs `MiddleStmt` to be true for two chords with one record and different pasts; that is exactly the objection of the second question.

## Part 2. The repair of MiddleStmt

**Verdict: the objection is right, and with the two clauses the statement passes it. TRUE (paper check). No further clause is needed.** Text checked: IGBlueprint/Lib/N11_4Frames.lean (509 lines), `Arc.center₀`, `Arc.center₁`; N11_4Models.lean.

**(1) Every arc misses every admissible path before v with the same record.** Let x, y be OK with one record, m an Arc of y, mu = m in the coordinates of box 0, T_x = the past of x before v (`toV`). By `front`, T_x reversed follows F.outer = the broad tube (`LabelBox.outer`), patches 0, ..., n-1, and misses F{re >= 1/2, |im| <= 2}. By `central₀`, crossing + mu up to a time t is a member of K, and mu stays out of near(-15L) after t.
- Patches 1, ..., n-2: `OffTube ... broad 1`, with closures, asked of every member of K.
- Patch n-1 lies in near(7L) (edge labels: near(11L)); members of K miss the closure of near(5L) (`Staged`).
- After t: all patches lie in near(-4L) (`Through.banks`), inside near(-15L).
- Patch 0: its closure lies in F{|im| <= 2} (`Inner.start`), so T_x is there in F{re < 1/2, |im| <= 2}. Patch 0 is open and F is a homeomorphism of the frame onto its image, so these points are interior to F{re <= 3/2, |im| <= 2}, and `center₀` excludes them.

So mu misses T_x; the crossing is common; hence m lies in the component of the complement of (flanks and P_x) at the tip, which is the region of x. **The Arcs of x and of y are the same curves.** The same proof holds for the edge shapes (`edgeCompact`, `edgeInner`; the wall is active by `allows`).

**(2) The closed form is enough, and the margin is uniform.** This is needed because N, B, delta in MiddleStmt do not depend on x. For a member of K:
- *Before its first hit of the line re = 9/4:* by the first half of `Straight` it is in |im| < 1. There "misses the interior" gives re >= 3/2 after w. (F{-1 < re < r, |im| < 2} is open: it is `fixed.region` of a good chord, `Inner.fixed` with `boxValid`. So no invariance of domain is needed here either.) T_x is at re < 1/2: distance at least that between these two compact sets.
- *After that hit:* by the second half of `Straight` it misses the CLOSED set F{re <= 2, |im| <= 2}. The triples (c, u, v), c in K, u <= v, c(u) on the line 9/4, form a compact set, so the distance is bounded below.
- Closed patches 1, ..., n-2 and the closure of near(5L): compactness of K.

So limits of arcs do no harm: both halves of `Straight`, `OffTube` and `Staged` are asked of all members of K, limits included, and the only thing that was missing was the beginning between w and the line 9/4. That is what `center₀` supplies, and "interior" keeps it closed.

**(3) The gates exist with these margins.** One rail on the crossing at re near 1, from there out of the box and along the tube, between the tube and the arcs, then at a level between 5L and 7L to the flank (`Clear` keeps the tubes of middle and shield apart there). They see only the crossing and the near flanks, that is `key`. At the other end one crosscut from flank to flank at a level between 5L and 7L. For `alt` take the chord whose past is a fixed completion chosen from `key` (T 5829-5842): by (1) it has the same Arcs.

**(4) The second clause (`center₁`)** is not needed against the objection: at the other end no path is drawn yet, and by `first` an arc cannot come back through v. It is needed to hand the arc on as the past of an arrival (`ArrChord.OK.center`). There the closed set without "interior" is right, because it is the same set in Arc, in Kp and in `ArrChord.OK`. Rule for both clauses: **the same form in Arc and in Kp**; otherwise "almost every tested chord gives an Arc" would need that a chord never touches a line of the box without crossing it, which can fail for a wild F.

**Where the clauses on K come from, and what is asked of Kp.** `Junction.OK.central` (N11_4Frames l.127) is `Central` for `midK`, `edgeK`; `Junction.box` takes its K from `midPiece`, `edgePiece` (l.132-135). So `OffTube`, `Staged` and `Straight` hold for every member of the K in `central₀` (for the edge shapes when the wall is active, which `allows` gives). `MiddleStmt` asks only `MeasurableSet Kp`, not that Kp is closed; so `center₁` without "interior" does no harm.

**Used chords satisfy both clauses:** `EndBox.passes` gives `center (fromW c)` and that fromW c misses v, so m, or m reversed, is the crossing followed by a part of `fromW c`.

**First in Lean** (each without 11.1): (i) `arc_iff`: x, y OK, same record: Arc x m <-> Arc y m, by (1). If this compiles, the objection is gone. (ii) The margin lemma (2): there is eps > 0 such that all Arcs of all OK chords stay eps away from all T_x. (iii) Only then the gates. For Part 1: (iv) `OK` of the past chord y; (v) WallChange from the model N11_2FinBox.

**Not checked.** No Lean run. That a gate of (3) can be chosen measurably in `key` with one N, B, delta (compactness of the flanks and crossings; the paper's common Lebesgue number). The slit half-plane chart for WallChange on main. Measurability of `startIn` for Kp.
