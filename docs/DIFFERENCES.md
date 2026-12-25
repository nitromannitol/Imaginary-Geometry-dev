# Where the Lean form differs from the print

This file belongs to the [README](../README.md) and gives every difference in full. "Row 1.7" and the like mean the
sections of [PART-IV.md](PART-IV.md), which also lists what is not proved.

## Where the print seems to need a correction

- **1.7 (i), the field with a singularity, α < 0, both lines started away from the singular point.** The print says that
  the lines do not cross back. Three readings by AI
  agents, the last one made without knowledge of the others, come to the same result: for every α in (−χ, 0), when neither line
  starts at the singular point, this seems to need a restriction, since a later crossing back is possible. Example: κ = 2, α = −χ/2, and the lines cross with height difference −πχ/2. If η₁ then
  goes once clockwise round the singular point and meets η₂ again, now from the other side, the difference is +πχ/2, and by
  the rule of the theorem itself η₁ crosses back. Such a return needs a difference 𝒟 at the first crossing in the interval
  (max(−πχ, 2πα), min(0, πχ + 2πα)), which is not empty exactly for −χ < α < 0. One step of this argument is not in the
  print: the conditional law of the rest of a line of h_αβ at a time after it has met the other line. *By reading only*;
  there is no Lean proof that the clause needs this restriction, and no person has checked it.
  Proved instead:
  all crossings with the same number of turns have one direction
  ([`PrintedIV.conic_off_one_side`](../IGBlueprint/Lib/PrintedP8bOff.lean)). For α ≥ 0 all crossings have one direction
  ([`PrintedIV.conic_off_one_side_of_nonneg`](../IGBlueprint/Lib/PrintedP8bTwo.lean)), and for every α this holds when one of the lines
  starts at the singular point ([`Lib.N29_12Fin.conic_one_side`](../IGBlueprint/Lib/PrintedP8bBack.lean)).
- **Slips, without a change of content.** 1.7, last sentence: η₁ ends at the boundary segment, not η₂ (proved:
  `wall_rule_boundary`, `wall_range_interior`, `wall_rule_interior` in [`PrintedWall`](../IGBlueprint/Lib/PrintedWall.lean)).
  Remark after 1.7: "bounce off" and "cross" are exchanged. 1.8: the indices ξ_j are in {1,…,n}, not {1,…,N}. Also 1.7
  writes the law on ℂ ∖ (…) where the setup has a domain D.

## What the print does not define

- **1.7 and 1.8, a line started on the boundary.** The print lets the lines start anywhere in the closure of a domain
  D ⊆ ℂ. We found no definition of a line from the boundary when D is not simply connected: Part I (Section 1, after
  Theorem 1.1) defines it in ℍ and, by a conformal map, for "a simply connected domain homeomorphic to the disk", with
  piecewise constant boundary data. For other data Part I (Section 3, after Proposition 3.4) says only this: the data must
  be piecewise constant near the start, and the line "will only be defined up until it hits a
  boundary segment which does not have piecewise constant boundary data". Our theorems have boundary starts in ℍ and in
  simply connected domains, with piecewise constant data, and in ℍ also with data piecewise constant only near the
  start, up to the exit from that region. Still open there: other domains, a line after the exit, contacts on the
  boundary, and the continuation after a stop. *By reading only.*

## Theorem by theorem

**Imaginary Geometry II**

- **1.4.** The conclusion is SLE_κ(ρ) with κ ≥ 0; κ = 0 is the hyperbolic geodesic (`n1_2`).
- **1.5.** "Conditioned not to hit the boundary" is given a precise meaning.

**Imaginary Geometry III**

- **1.2.** Stated for ρ₁, ρ₂ ≥ κ′/2 − 4, the bound given in the sentence before the theorem (see `n16_2`).

**Imaginary Geometry IV**

- **1.6 to 1.8, the law of the field given lines**
  - **1.6, 1.8.** We read "a GFF with flow line boundary conditions" as Theorem 1.1 of the print does: the multiple of
    2πχ (in 1.6 of 2π(χ+α)) on a line which is stopped inside a proper domain can be random given the lines. Read as one
    Gaussian law given the lines alone, the sentence would say more than holds. *Proved in Lean, in the disk:* for one flow line
    stopped inside, the mixture is a real one (`n26_4` in [`S26Counterexample`](../IGBlueprint/S26Counterexample.lean));
    for κ′ = 6, α = −2χ, β = 0, a pairing of the field is not normal given the counterflow line of 1.6 (`n26_5`, same
    file). Our theorems state the mixture (`counterProper_of`, `commutationInterior`), in 1.8 also for lines drawn
    completely in a proper domain; whether one Gaussian law holds for these is open. In the whole plane the field is
    known only up to that multiple, and there the printed law given the lines is proved: for 1.6 `counter_END`, with
    uniqueness narrowed as for 1.1 and 1.4; for 1.8 with lines drawn completely `complete_lines_paths`, for the plain
    field (α = β = 0) and on the event that some line is not empty.
  - **1.7.** All of η₂ is given and η₁ has met it. For κ ≤ 2 the allowed heights at the meeting leave one multiple. For
    2 < κ < 4 they can leave two; the way in which η₁ comes to the meeting point then decides. So read, the printed
    sentence is right for the field without a singularity, in a simply connected proper domain, and in the plane up to a
    multiple of 2πχ. This is *on paper only* (two AI readers); it is not proved in Lean yet. For other domains we claim
    nothing.
- **Several theorems**
  - *Starts on the boundary.* Stated in ℍ and, through a conformal map, in simply connected domains with piecewise
    constant boundary data. Two lines from the boundary have an angle gap below π. The case of 1.9 with a singularity
    inside and a line started on the boundary is stated in ℍ only.
  - *Stopping times in a proper domain.* The paths are described up to their exits from compact sets. A limit point on the
    boundary is not part of the statement.
- **1.1, 1.4.** Uniqueness is among couplings in which the path is a capacity-parametrized trace with coherent marks, and
  stopping and conditioning are with respect to the path together with its side mark. In a proper domain it is uniqueness
  up to the exit from one window, and if the weight ρ of the mark is 0, the mark is also asked to move with the flow; the
  couplings of different windows are not said to fit together. The start is the point 0; other starts follow by
  translation, which is not part of the statement.
  - *The mean given the whole line*, in a proper domain
    ([`PrintedIV.Tail.printedWholeValuesClosureExists_holds`](../IGBlueprint/Lib/PrintedP1TailHolds.lean)). κ in (0,4), ρ > −2, any β; a proper domain with a
    Green function containing the start 0; a harmonic datum; a fixed exhaustion by windows. For every coupling of the
    path up to the boundary with the field: given the lifted path, the field is a limit mean plus a zero boundary field
    off the closure of the path. The limit mean is harmonic there, and away from the closure of the part of the path
    after the exit from a window it has, in the Sobolev sense, the boundary values of the mean given the path up to that
    exit. For the same lifted path, two limit means as in this theorem agree on every test function, almost surely for
    each ([`PrintedIV.lawUpToClosure_mean_unique`](../IGBlueprint/Lib/PrintedP1TailUnique.lean); this uses the
    conditional law only, not the boundary values). Not said: anything at infinity or at limit points of the later part
    of the path. This theorem treats only the end time and only the start 0. The law of the coupling does not depend on
    the exhaustion (`printed_exhaustion`); the lifts and means here are for the fixed one.
  - *Stopping times of the whole path*, the end time allowed
    ([`PrintedIV.Tail.printedStopValues_holds`](../IGBlueprint/Lib/PrintedP1TailHolds.lean)). Same setting. There are lifted stopped paths, means `Mi i` on the
    windows (`Mi i` is the mean given the path stopped at min(σ, exit of `W i`)) and a limit mean such that, given the
    lifted stopped path, the field is the limit mean plus a zero boundary field off the closure of that path; on the
    event that the stopping time is at or past the exit time of every window, the limit mean is harmonic there and has,
    in the Sobolev sense and away from the closure of the later part of the path, the boundary values of the means of
    the windows. Not said: harmonicity or boundary values outside that event (there the mean is described only as the
    limit of the means of the windows), anything at infinity or at limit points of the later part of the path. Only the
    start 0.
- **1.6**
  - The angles are read in the chart of the exterior of the curve, not at points of the curve.
  - *Uniqueness* is among couplings in which the path is a Loewner trace with a continuous driver and coherent marks, as
    for 1.1 and 1.4. The print says a random path; for arbitrary random curves the curve which stops on leaving a disc
    has the same conditional laws. In a proper domain, if the weight ρ of the mark is 0, the mark is also asked to move
    with the flow. That a curve alone determines its driver and its marks is not proved.
  - *In the whole plane*, with the field known up to its multiple, all clauses of the print are proved in this sense
    ([`PrintedIV.counter_END`](../IGBlueprint/Lib/PrintedP16RootEnd.lean)). The stopping times are those of the path, they
    may be infinite, and the conditioning is on the stopped path alone. The boundary conditions at infinity are read so:
    far from the start the field given the path stopped at a finite time is close in total variation to the field itself
    ([`PrintedIV.counter_sameAtInfinity_field`](../IGBlueprint/Lib/PrintedP16RootFrame.lean)). On each component which the
    path has cut off the mean, read in the disk, is bounded and harmonic, with the values of the left and the right side
    of the path up to one constant in the lattice of the period.
  - *In a proper domain* the line is followed up to its exit from every compact window, and one coupling serves all
    windows of an exhaustion ([`PrintedIV.counterProper_of`](../IGBlueprint/Lib/PrintedP16RootProper.lean)). The law of the
    line itself is not part of the statement there. At every
    stopping time before the line first hits the boundary the field is Gaussian given the line together with the multiple
    which it carries, not given the line alone. On the line the mean has the values of the mean of the plane; in a cut
    off component which contains a hole of the domain these values are described on the line only.
    At the hit ([`PrintedIV.Limit.counter_hit`](../IGBlueprint/Lib/PrintedP16HitTime.lean)): given the whole line before the
    hit together with its multiple, the field is a free field with zero boundary values on the domain without the closure
    of the line, plus a mean which is harmonic there; on each bounded component which the line has cut off before the hit
    and which lies in the domain it is the mean which the field has in the whole plane given the same stopped line with
    the same multiple. Not proved: the values of this mean at the line and at the boundary of the domain on the other
    components, the law of the field given the line without its multiple, and a limit of the path at the hit.
- **1.7**
  - For one flow line stopped at a positive stopping time, and for a stopped line given the whole of a second line (κ
    < 4, α > −χ), the law of the field given the lines is proved in a weaker form than the print: as a mixture, over one
    constant for each line (in a proper domain a multiple of 2πχ), of Gaussian free fields with the flow line boundary
    values, and not as one Gaussian free field. In the whole plane the field is known modulo 2π(χ+α) and has an
    independent random phase, drawn from the closed group which 2π(χ+α) generates modulo 2πχ, in place of the printed
    recipe (see [`n29_16`](../IGBlueprint/S29Phase.lean)). The boundary values are stated on each simple arc with its own
    multiple of 2πχ, with no separate condition at ends of lines or meeting points. The domain contains 0 even when α =
    β = 0, and the lines start at interior points other than 0. The stopping time is taken at a size which the stopped
    line attains ([`printed_flowLine_stop`](../IGBlueprint/Lib/PrintedP5Law.lean),
    [`printed_flowLines_pair`](../IGBlueprint/Lib/PrintedP5Law.lean)).
    In the whole plane, for the field known modulo 2πχ, the field given one line stopped at a positive time is one
    Gaussian free field ([`printed_flowLine_planeModP`](../IGBlueprint/Lib/PrintedP5PlaneModP.lean)).
  - The height difference is defined from the windings of the two lines, not as the jump of the conditional field. That
    the two agree is proved in the plane, in a proper domain and for the field with a singularity
    ([`PrintedHeightJump.gapIsJumpPlane`](../IGBlueprint/Lib/PrintedHeightJumpSolve.lean), [`PrintedHeightJump.gapIsJumpDomain`](../IGBlueprint/Lib/PrintedHeightJumpSolve.lean),
    [`PrintedHeightJump.gapIsJumpConic`](../IGBlueprint/Lib/PrintedHeightJumpSolve.lean)), with three limits. The contact is isolated: no other stretch of the
    receiving line and no earlier stretch of the incoming line comes back to it. The print does not assume this, and
    whether its contacts are almost surely isolated is open. Hits of a line on a segment of the boundary (the last
    sentence of the caption) are not covered. That the mean carries the flow line values on both lines near the contact,
    with heights equal to the offsets of the lines (`HeightOn`), is a premise; that the mean gives these heights is open.
    So the rules above are not yet stated with the jump of the print.
  - **(iii).** We read "bounces off η₂ at time τ₁ but does not cross η₂" as a statement about the meeting at time τ₁.
    So read it is right, and it is proved (`interaction_interior`, `two_ray_rule`). It does not say that η₁ never crosses
    η₂ later: for κ > 2 the heights allow a crossing at a later meeting. The print uses the clause only in this sense: (i)
    and (ii) say "subsequently", (iii) does not.
  - The rule is stated for each pair of times at which the two lines are at the same point inside the domain. Where a
    line touches itself (possible for κ > 8/3), each of its passages through the point is treated on its own.
  - "Do not separate" is stated as long as the line stays inside the domain.
  - In ℍ the line from the real line stops before the continuation threshold, and the contacts are in ℍ, not on its
    boundary.
  - For two lines from the real line with an angle gap of exactly π, a contact on the real line can have height difference
    −πχ, the excluded end of the printed range: with zero boundary data and angles π/2 and −π/2 the right line first meets
    the left one at a real point, from its right side. *By reading only.* The print makes this exception itself (Part IV,
    Section 2.3): the one line "cannot hit the right side of" the other "except in ∂ℍ".
  - *Data piecewise constant only near the start*, in ℍ: for bounded data, continuous off a countable closed set and
    piecewise constant near the closure of a bounded open set V which contains both starting points, each line from the
    boundary (when it can start) is defined up to its exit from V as the same function of the field in V as the line
    for piecewise constant data which agree with these there; it exists and does not depend on which such data are
    taken, and the two lines obey the rule of 1.7 at
    their first and fresh contacts in ℍ ∩ V
    ([`PrintedIV.General.Root.lineUpTo_exists_unique`](../IGBlueprint/Lib/PrintedP4GeneralRoot.lean),
    [`PrintedIV.General.Root.interaction_general`](../IGBlueprint/Lib/PrintedP4GeneralRoot.lean)). Not covered for such data: a line after it has left V,
    contacts on the boundary itself, lines started inside the domain, domains other than ℍ.
- **1.8.** Lean has one theorem, [`PrintedIV.P18.theorem18Narrow`](../IGBlueprint/Lib/PrintedP18NarrowB.lean),
  with the condition on the angles of the boundary lines given below. Its parts for the different domains, most of them
  also stated on their own, do not all say the same.
  - *Starts inside only*, in the plane and in a proper domain with a Green function, with any harmonic boundary data
    ([`PrintedIV.commutationInterior`](../IGBlueprint/Lib/PrintedP4Theorem18.lean); the plane case, with the field known
    modulo 2πχ, is also stated on its own: [`PrintedIV.commutationPlane`](../IGBlueprint/Lib/PrintedP18Plane.lean)). The
    stops of one line may come in any order. The boundary values are stated as odd reflection across the sides of the
    lines in charts at rational times. For lines without a singularity, none of them drawn completely: the continuation
    is the germ at the current tip with local agreement with flow lines, and the last sentence holds
    ([`PrintedIV.lastSentenceInterior`](../IGBlueprint/Lib/PrintedP4DiskExist.lean)): at the current tip of a line, off the
    other lines, the line is a flow line of the conditional field from the tip, and every such flow line is the same
    curve while the tip stays off the other lines. Here "flow line of the conditional field" is read as: a regular curve
    with the same past, which meets no other line, starts at the tip as the germ of a flow line of that field and is
    followed locally by flow lines from a dense set of points. The same holds when other lines are drawn completely
    and, from every rational time, when nothing of the line is drawn; and a flow line of the conditional field from the
    tip which is followed up to its first contact makes that contact at the same point as the line, after the same
    curve ([`PrintedIV.P18.lastSentenceInteriorWhole`](../IGBlueprint/Lib/PrintedP18Whole.lean)). All lines start inside, and the tip is off the other
    lines; tips on another line are treated at the end.
  - *Starts inside and on the boundary in ℍ*, with piecewise constant data
    ([`PrintedIV.commutationHalfPlaneAnyStopsNarrow_holds`](../IGBlueprint/Lib/PrintedP4AnyRoot.lean), stops in any order;
    [`PrintedIV.commutationHalfPlaneFull2Narrow_holds`](../IGBlueprint/Lib/PrintedP4Full3Root.lean) is the form with the
    stops of one line in time order). For a line from inside a stop may also be the whole line or nothing; a line from
    the boundary may be stopped at the end of its lifetime.
  - *The same in a simply connected domain*, read through a conformal map from ℍ
    ([`PrintedIV.Domain.commutationDomainFull2Narrow_holds`](../IGBlueprint/Lib/PrintedP18Domain.lean)) with the stops of
    one line in time order; in `theorem18Narrow` in any order.
  - With starts on the boundary these theorems differ from the print as follows.
    - Two lines from different points of ℝ: the angle of the right one minus the angle of the left one is below π. There
      is no condition for two lines from one point, or for lines from inside. No line starts at ∞.
    - The law of the field is one Gaussian given the paths together with the whole numbers which count their windings.
      Given the positions alone it is a mixture over these numbers. Its means have the heights of the drawn pieces up
      to a multiple of 2πχ, one multiple for each line from inside.
    - "Flow line of the conditional field from the tip" is read as above, for both kinds of lines: a regular curve with
      the same past, which starts at the tip as the germ of a flow line of that field and is followed locally by flow
      lines from a dense set of points.
    - The last sentence for a line from the boundary, at a tip off the rest of the boundary: it goes on as a flow line
      of the conditional field ([`PrintedIV.P18.lineGoesOn_narrow`](../IGBlueprint/Lib/PrintedP4LineGoesOn.lean)), every
      such flow line is the same curve up to the first contact of either with the rest of the boundary
      ([`PrintedIV.P18.lineOnly_narrow`](../IGBlueprint/Lib/PrintedP4LineOnly.lean)), and one which is followed up to its
      first contact makes it at the same point as the line, after the same curve
      ([`PrintedIV.lineToContact`](../IGBlueprint/Lib/PrintedP4LineContact.lean)).
    - The last sentence for a line from inside, at a tip off the other lines: the same, among curves which never return
      to the starting point of the line. The line itself is such a curve. The print does not have this condition on the
      second curve. If nothing of the line is drawn, this is said from every rational time before its first contact, not
      from the starting point itself.
    - The boundary values are stated on the sides of the lines and on ℝ away from them; nothing is said about the mean
      at tips and at contact points.
  - *The last sentence at a tip on another line, at a point of the line's own past* (lines from inside, without a
    singularity). The continuation, up to its first point on another line outside its past, is a flow line from the tip
    in this sense: a regular curve with the same past, followed locally by flow lines from a dense set of points. Up
    to there it is the only one among those with three further properties: one of these flow lines links the curve to it
    arbitrarily close to the tip; the curve turns to its side at the tip and at every later time up to which the two
    agree; and in every time interval the curve has a point off the drawn pieces. In the plane and in proper domains
    with all lines started inside there is no condition on the angles; in ℍ and in simply connected domains, with
    lines from the boundary, the condition on their angles above applies, and the curves compared never return to the
    starting point of the line. The print says more: the continuation is the flow line of the conditional field from
    the tip, with none of these conditions on the second curve. That it is a function of the pieces and the field in
    the rest is not stated in Lean.
  - For lines drawn completely in the plane, for the plain field (α = β = 0) and on the event that some line is not
    empty, the field given the paths alone is one Gaussian field
    ([`PrintedIV.complete_lines_paths`](../IGBlueprint/Lib/PrintedP7Paths.lean)).
  - *Data piecewise constant only near the start*, in ℍ: a transfer only
    ([`PrintedIV.General.Root.conditional_law_general`](../IGBlueprint/Lib/PrintedP4GeneralRoot.lean)). A Gaussian conditional law off the lines stopped in V,
    for piecewise constant data, gives one for these data, with the mean corrected by a bounded harmonic function. The
    law for piecewise constant data is a premise there, in the form of a kernel on what the lines show in V, and nothing
    supplies it yet: the theorems above for piecewise constant data have another form and are not joined to it. The last
    sentence of 1.8 is not in this theorem.
- **1.9.** A crossing is a change of side at one time; passing through a shared stretch is not counted. With the
  singularity on the real line β is 0. The life of a line started on the real line, with a singularity inside, lasts
  while the singularity is not cut off from infinity and the weights allow the line to go on; at a finite positive
  end, either the line reaches the singularity or cuts it off, or the driving data have no limit at which the weights
  would allow it to go on. It is 0 exactly when the weights do not allow the line to start.
- **1.10, κ = 2.** In a proper domain the statement is proved when every component of the complement in the sphere has
  more than one point (any harmonic mean), and when the component of ∞ has more than one point, or the complement is not
  thin at ∞, and the mean is bounded near the one-point components. When the complement is a compact subset of the plane
  whose components all have more than one point, also with one isolated point added, and the mean is bounded near that
  point and near ∞, it is proved that the lines determine the field; the other direction is not part of that theorem.
- **1.11.** The force points are at the access where a component is opened and closed (`n29_10`).
- **1.13 to 1.15.** The ranges and the two walls are given by the angles stated in `n71_1`; `n71_3` and `n71_4` show
  the role of these choices at κ′ = 6 and κ′ = 8.
- **4.1, 4.6.** Stated in the unit disk with z at the centre, and carried to Jordan domains by a conformal map. After the
  first hit of the boundary the sides are walks of the given angle near each time at which they are inside. The law
  between the sides is given the sides as curves, and for the chambers whose boundary does not run along the boundary of
  the domain. The range for α ≠ 0 in `p10e_cone` is ours; the print gives none (after its proof).
- **5.1.** The conditions (i) to (iii) on a pair of paths are written for their lifts to logarithmic coordinates
  (`OrderedResampling` in [`S77OrderedData`](../IGBlueprint/S77OrderedData.lean)). The lifts are simple, each lift of the
  second path lies between two successive lifts of the first one, and they share no stretch. The Lean conditions also say
  that each component between two successive lifts of the first path is bounded by one arc of each of them, with common
  ends, and that the second path passes these components in the order in which the first one does. The print does not
  mention this. It is no further restriction: it follows from the order of the lifts
  ([`Lib.N29_5Fin.logPartition_of`](../IGBlueprint/Lib/N29_5FinPart.lean)). The same is asked with the two paths exchanged.
