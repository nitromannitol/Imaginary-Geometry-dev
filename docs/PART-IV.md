# Part IV in detail: what is proved, and what is open

This file belongs to the [README](../README.md). It has two parts: for each theorem of *Imaginary Geometry IV* which
is proved only in part, everything that is proved, with the Lean names; and then [what is not
proved](#what-is-not-proved). How the Lean statements differ from the printed ones is in
[DIFFERENCES.md](DIFFERENCES.md).

Every name is a declaration in the namespace `IGBlueprint`. Its proof uses no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`.

## What is proved

### 1.1

- The flow line from an interior point exists, and it is unique in law together with the field, in the plane and in a
  proper domain; in the domain it is simple or touches itself according to κ.
- In a proper domain the line is followed up to its exit from a compact window.
- In a proper domain, for every coupling of the line up to the boundary with the field, the mean of the field given
  the whole line, and at stopping times, from the start 0

**In Lean**

- [`PrintedIV.flowLine_plane`](../IGBlueprint/Lib/PrintedIVPlane.lean),
  [`PrintedIV.flowLine_domain`](../IGBlueprint/Lib/PrintedIV1_1Domain.lean),
  [`PrintedIV.printed_domain`](../IGBlueprint/Lib/PrintedP1Closed.lean)
- nodes [`n21_2`](../IGBlueprint/S21Entrance.lean), [`n21_3`](../IGBlueprint/S21Entrance.lean),
  [`n22_1`](../IGBlueprint/S22.lean), [`n23_1`](../IGBlueprint/S23.lean)
- tail [`PrintedIV.Tail.printedWholeValuesClosureExists_holds`](../IGBlueprint/Lib/PrintedP1TailHolds.lean),
  [`PrintedIV.Tail.printedStopValues_holds`](../IGBlueprint/Lib/PrintedP1TailHolds.lean)

### 1.4

- the same as 1.1 for a field with an argument singularity, with the same limit

**In Lean**

- the first three theorems named under 1.1

### 1.6

- The counterflow line, κ′ > 4.
- *In the whole plane:* the coupling exists; the law of the field given the line at every stopping time, also an
  infinite one; the angles ±π/2 on the two sides, and the values on each component which the line has cut off; the law
  of the line is that of the print; uniqueness among Loewner traces with a continuous driver; for α ≤ −3χ/2 the field
  determines the line.
- *In a proper domain:* the same before the line first hits the boundary, for the field given the line together with
  its multiple of 2π(χ+α), with two exceptions: the law of the line is not described there, and in a cut off component
  which contains a hole of the domain the values are described on the line only.
- One coupling serves all windows of an exhaustion.
- Given the whole line before the hit together with its multiple, the field is a free field with zero boundary values
  off the closure of the line plus a harmonic mean.
- On each bounded component which the line has cut off before the hit and which lies in the domain this mean is the
  one of the whole plane; elsewhere its values at the line and at the boundary of the domain are open.
- The exact form is [here](DIFFERENCES.md#theorem-by-theorem)

**In Lean**

- plane [`PrintedIV.counter_END`](../IGBlueprint/Lib/PrintedP16RootEnd.lean), at infinity
  [`PrintedIV.counter_sameAtInfinity_field`](../IGBlueprint/Lib/PrintedP16RootFrame.lean), domain
  [`PrintedIV.counterProper_of`](../IGBlueprint/Lib/PrintedP16RootProper.lean), at the hit
  [`PrintedIV.Limit.counter_hit`](../IGBlueprint/Lib/PrintedP16HitTime.lean)
- [`PrintedIV.counter_plane`](../IGBlueprint/Lib/PrintedIVPlane.lean),
  [`PrintedIV.counter_domain`](../IGBlueprint/Lib/PrintedP11.lean),
  [`PrintedIV.counter_plane_angles`](../IGBlueprint/Lib/PrintedP2b.lean),
  [`PrintedIV.counter_domain_angles`](../IGBlueprint/Lib/PrintedP2b.lean),
  [`PrintedIV.counter_outer`](../IGBlueprint/Lib/PrintedP2cLink.lean),
  [`PrintedIV.curve_values_of_grounded`](../IGBlueprint/Lib/PrintedP2dCurve.lean)
- cut off [`PrintedIV.Cutoff.exists_cutoffLaw`](../IGBlueprint/Lib/PrintedP16Cutoff.lean)

### 1.7

- How two flow lines meet (cross, merge or bounce, by the height difference): for starts inside the domain; for starts
  on the real line or inside, in ℍ; the same in a simply connected domain.
- For the field with a singularity in the domain, the same rule at every contact of two lines started away from it,
  from different points or from the same one, and of two lines both started at it (where they meet, for the turn of
  the first line which meets the second one there); these two do not cross.
- For one line started at the singularity and one started away from it, the rule at every contact at which both lines
  are simple arcs near their times.
- Lines which have merged stay together as long as they stay inside the domain, for the field with a singularity too
  (for two lines both started at it see 1.9).
- Which segments of the boundary stop a line.
- For the field without a singularity one theorem without a premise joins this, for two starts inside or on the real
  line in ℍ, the same in a simply connected domain, read in ℍ through a conformal map, and for two starts inside any
  domain with a Green function or in the plane: at every common point inside the domain the rule holds, also where a
  line touches itself; the lines cross at most once, which for two starts on the real line is said only when the angle
  of the line from the right start exceeds the angle of the line from the left start by less than π; and a line which
  has shared a stretch with the other one follows it as long as it stays inside the domain.
- It also contains the statement on boundary segments in ℍ and in simply connected domains, with a local statement on
  the law of the field where a line from inside lands.
- Otherwise it contains neither the law of the field given the lines nor common points of two lines on the boundary;
  what else is missing is listed under [What is not proved](#what-is-not-proved).
- The field given complete lines has the flow line values on both sides.
- The law of the field given one line stopped at a positive time, and given a stopped line and a whole second line,
  for starts inside (in the form described [here](DIFFERENCES.md#theorem-by-theorem)).
- In ℍ, for the field with a singularity z in the domain, 0 < κ < 4, α > −χ and piecewise constant boundary data b:
  the law of the field given a stopping time, at which the line started at z has not yet left some compact subset of ℍ
  (so before its first landing), and given that line with its lift and its side mark up to this time. The field
  without its two singular terms is then a zero boundary free field in ℍ off the closure of this part of the line plus
  a mean. This mean is harmonic off this part of the line. On the real line, off the jumps of b, it has the values b +
  α arg(· − z) + β log |· − z| with arg between −π and 0. Along every simple arc of this part it has the flow line
  values for the angle of the line plus α arg(· − z) + β log |· − z|, with the branch of arg which the line carries,
  up to an additive multiple of 2πχ, one for each arc.
- The meeting rule for two lines from the boundary in ℍ also holds for boundary data which are piecewise constant only
  near the start, up to the exit from that region.
- The height difference is read from the windings of the two lines; that it is the jump of the mean in the caption is
  proved only at isolated contacts of a line with a line, with the heights of the mean on the lines as a premise

**In Lean**

- interior [`PrintedIV.interaction_interior`](../IGBlueprint/Lib/PrintedP11.lean),
  [`PrintedIV.two_ray_rule`](../IGBlueprint/Lib/PrintedP4K5Rule.lean)
- singularity [`PrintedIV.conic_off_rule_every_any`](../IGBlueprint/Lib/PrintedP8bRule.lean),
  [`PrintedIV.conic_zeros_rule_every`](../IGBlueprint/Lib/PrintedP11SamePoint.lean),
  [`PrintedIV.P8d.conic_zero_off_rule_every`](../IGBlueprint/Lib/PrintedP8dEvery.lean)
- in ℍ [`PrintedIV.Assembly.flow_line_interaction_halfPlane`](../IGBlueprint/Lib/PrintedIV17Holds.lean)
- domain [`PrintedIV.Domain.flow_line_interaction_domain`](../IGBlueprint/Lib/PrintedP4Domain.lean), which takes the
  theorem in ℍ as its argument
- joined, without a singularity
  [`PrintedIV.Domain.flow_line_interaction_holds`](../IGBlueprint/Lib/PrintedP17EndHolds.lean)
- staying together [`PrintedIV.merged_stay_plane`](../IGBlueprint/Lib/PrintedP11Stay.lean),
  [`PrintedIV.merged_stay_conic_off_off_any`](../IGBlueprint/Lib/PrintedP11StayDisk.lean),
  [`PrintedIV.merged_stay_conic_zero_off`](../IGBlueprint/Lib/PrintedP11StayConic.lean),
  [`PrintedIV.Assembly.boundary_lines_no_separate_every`](../IGBlueprint/Lib/PrintedIV17Holds.lean)
- boundary segments [`PrintedIV.wall_rule_interior`](../IGBlueprint/Lib/PrintedWall.lean),
  [`PrintedIV.wall_rule_boundary`](../IGBlueprint/Lib/PrintedWall.lean), [`n27_6`](../IGBlueprint/WallArrival.lean),
  for the line started at the singularity in ℍ
  [`PrintedIV.AfterLanding.wall_rule_interior_ab`](../IGBlueprint/Lib/PrintedRayLawStopped.lean)
- law given the stopped line from the singularity
  [`PrintedIV.AfterLanding.ray_law_stopped`](../IGBlueprint/Lib/PrintedRayLawStopped.lean)
- law [`printed_flowLine_stop`](../IGBlueprint/Lib/PrintedP5Law.lean),
  [`printed_flowLines_pair`](../IGBlueprint/Lib/PrintedP5Law.lean), for two interior lines of the field without a
  singularity in a proper domain [`PrintedIV.interior_law_domain`](../IGBlueprint/Lib/PrintedP8fLaw.lean) with
  [`PrintedIV.pairLawStmt_holds`](../IGBlueprint/Lib/PrintedP5LawWords.lean)
- general data [`PrintedIV.General.Root.lineUpTo_exists_unique`](../IGBlueprint/Lib/PrintedP4GeneralRoot.lean),
  [`PrintedIV.General.Root.interaction_general`](../IGBlueprint/Lib/PrintedP4GeneralRoot.lean)
- jump [`PrintedHeightJump.gapIsJumpPlane`](../IGBlueprint/Lib/PrintedHeightJumpSolve.lean)

### 1.8

- Several flow lines, stopped one after another, with starts inside the domain (in the plane and in a proper domain),
  or inside and on the boundary (ℍ and, through a conformal map, simply connected domains; piecewise constant data; a
  condition on the angles of the boundary lines): the field off them, the boundary values, going on after a stop for
  starts inside, and the continuation of each line near its tip.
- The last sentence as equality of curves: at the current tip of a line, when all lines start inside, none has a
  singularity and none is drawn completely, while the tip stays off the other lines.
- Complete lines: the values on both sides; in the plane, for α = β = 0, the field given the paths alone is one
  Gaussian field.
- For boundary data which are piecewise constant only near the start, in ℍ, a transfer only.
- The last sentence: from its tip each line goes on as a flow line of the conditional field and is the only one, up to
  its first contact, for lines from inside without a singularity and, in ℍ and simply connected domains, also with
  lines from the boundary; in some cases only among curves with the conditions listed
  [here](DIFFERENCES.md#theorem-by-theorem)

**In Lean**

- [`PrintedIV.P18.theorem18Narrow`](../IGBlueprint/Lib/PrintedP18NarrowB.lean),
  [`PrintedIV.commutationInterior`](../IGBlueprint/Lib/PrintedP4Theorem18.lean),
  [`PrintedIV.commutationHalfPlaneAnyStopsNarrow_holds`](../IGBlueprint/Lib/PrintedP4AnyRoot.lean),
  [`PrintedIV.commutationHalfPlaneFull2Narrow_holds`](../IGBlueprint/Lib/PrintedP4Full3Root.lean),
  [`PrintedIV.Domain.commutationDomainFull2Narrow_holds`](../IGBlueprint/Lib/PrintedP18Domain.lean),
  [`PrintedIV.commutationPlane`](../IGBlueprint/Lib/PrintedP18Plane.lean),
  [`PrintedIV.lastSentenceInterior`](../IGBlueprint/Lib/PrintedP4DiskExist.lean),
  [`PrintedIV.commutation_interior`](../IGBlueprint/Lib/PrintedP11.lean),
  [`PrintedIV.free_tip_print`](../IGBlueprint/Lib/PrintedIV1_8Tip.lean),
  [`PrintedIV.complete_lines`](../IGBlueprint/Lib/PrintedP7.lean),
  [`PrintedIV.complete_lines_outer`](../IGBlueprint/Lib/PrintedP7Outer.lean),
  [`PrintedIV.complete_lines_paths`](../IGBlueprint/Lib/PrintedP7Paths.lean), [`n31_2`](../IGBlueprint/S31Nets.lean)
- transfer [`PrintedIV.General.Root.conditional_law_general`](../IGBlueprint/Lib/PrintedP4GeneralRoot.lean)
- last sentence [`PrintedIV.P18.lastSentenceInteriorWhole`](../IGBlueprint/Lib/PrintedP18Whole.lean),
  [`PrintedIV.P18.lineGoesOn_narrow`](../IGBlueprint/Lib/PrintedP4LineGoesOn.lean)

### 1.9

- Two flow lines cross at most once: starts inside, or on the real line with an angle gap below π, in ℍ and in a
  simply connected domain.
- For the field with a singularity: the bound on the number of crossings for starts inside; two lines both started at
  the singularity do not cross; at most one crossing when the singularity is on the boundary, in ℍ and in a simply
  connected domain (there the singular term is α arg of the chart variable).
- Shared stretches: once one of two lines runs along the other, both run forward together until one of them ends, and
  no stretch of either line lies in its own past; for two lines of the field without a singularity, both started
  inside, and for a line started at a singularity inside the domain (α > −χ) with any second line started inside or at
  it.
- In the whole plane, for κ < 4 and α > −χ, a line started away from the singularity finally leaves every compact set
  which does not contain the singularity.
- For the field in ℍ with a singularity inside and a line started on the real line (α > −χ, piecewise constant data):
  the line exists; if its life is finite it has a limit at the end, and if it is infinite it tends to infinity; in one
  coupling, every stretch of it off the real line before the end of its life runs along one of countably many lines
  started inside, away from the singularity.
- The rest of 1.9 is [open](#what-is-not-proved)

**In Lean**

- [`PrintedIV.crossing_interior`](../IGBlueprint/Lib/PrintedP11.lean),
  [`PrintedIV.theorem_1_9`](../IGBlueprint/Lib/PrintedIV19.lean),
  [`PrintedIV.Domain.theorem_1_9_domain`](../IGBlueprint/Lib/PrintedIV19Domain.lean) (takes the statement in ℍ as its
  argument)
- singularity [`PrintedIV.crossing_cone`](../IGBlueprint/Lib/PrintedP11.lean),
  [`PrintedIV.crossing_cone_apex`](../IGBlueprint/Lib/PrintedP11Apex.lean),
  [`PrintedIV.cone_apex_no_crossing`](../IGBlueprint/Lib/PrintedP11Apex.lean),
  [`PrintedIV.theorem_1_9_apex_boundary`](../IGBlueprint/Lib/PrintedIV19ConeApexClosed.lean),
  [`PrintedIV.Domain.theorem_1_9_apex_boundary_domain`](../IGBlueprint/Lib/PrintedIV19ConeApexDomain.lean),
  [`PrintedIV.conic_no_cross_back`](../IGBlueprint/Lib/PrintedP8bBack.lean)
- shared stretches [`PrintedIV.theorem_1_9_ordinary_stretches`](../IGBlueprint/Lib/PrintedP4CleanOrdinary.lean),
  [`PrintedIV.theorem_1_9_cone_stretches`](../IGBlueprint/Lib/PrintedP4OffNoRetraceHolds.lean)
- whole plane [`Lib.PrintedEscape.planeLineEscapeAll`](../IGBlueprint/Lib/PrintedEscapeAll.lean)
- line from the real line with a singularity inside
  [`PrintedIV.R4A.singular_line_exists_proved`](../IGBlueprint/Lib/PrintedR4ALineExists.lean),
  [`PrintedIV.EndFinal.singularLineEndLimit_holds`](../IGBlueprint/Lib/PrintedR4AEndFinal.lean),
  [`PrintedIV.EndFinal.singularLineToInfinity_holds`](../IGBlueprint/Lib/PrintedR4AEndFinal.lean),
  [`PrintedIV.R4A.singular_line_exists_covered`](../IGBlueprint/Lib/PrintedR4ACoveredExists.lean)

### 1.10

- The flow lines form a tree; lines and field determine each other.
- At κ = 2 for the domains listed [here](DIFFERENCES.md#theorem-by-theorem)

**In Lean**

- [`PrintedIV.tree_determines_plane`](../IGBlueprint/Lib/PrintedP11.lean),
  [`PrintedIV.tree_determines_domain`](../IGBlueprint/Lib/PrintedP11.lean)
- κ = 2 [`p6a`](../IGBlueprint/Lib/PrintedIV1_10Punct.lean), [`p6a_thick`](../IGBlueprint/Lib/PrintedIV1_10.lean),
  [`p6a_lines`](../IGBlueprint/Lib/PrintedIV1_10Lines.lean), [`Lib.P6b.p6b`](../IGBlueprint/Lib/P6bTheorem.lean),
  [`Lib.P6b.p6b_point`](../IGBlueprint/Lib/P6bPoint.lean), [`PrintedIV.p6c_notThin`](../IGBlueprint/Lib/PrintedP6c.lean)

### 4.1, 4.6

- The two sides of the counterflow line are flow lines, of angles π/2 and −π/2, up to the first hit of the circle; in
  a Jordan domain, up to the exit from a compact window.
- The law of the counterflow line between its two sides

**In Lean**

- [`PrintedIV.p10a`](../IGBlueprint/Lib/PrintedP10a.lean),
  [`PrintedIV.p10b_jordan`](../IGBlueprint/Lib/PrintedP10bClosed.lean),
  [`PrintedIV.p10b_determined`](../IGBlueprint/Lib/PrintedP10b.lean),
  [`PrintedIV.p10c`](../IGBlueprint/Lib/PrintedP10c.lean), [`PrintedIV.p10d_given`](../IGBlueprint/Lib/PrintedP10d.lean),
  [`n72_1`](../IGBlueprint/S72Cone.lean)

## What is not proved

The points below have no complete proof here.

- **1.1, 1.4.** The line in a proper domain up to the first hit of the boundary. Proved for every coupling of such a
  line with the field: the mean given the whole line and at stopping times, from the start 0 (see
  [here](DIFFERENCES.md#theorem-by-theorem)).
- **1.6.** The law of the line in a proper domain.
  Also there, at the time at which the line first hits the boundary: the values which the mean of the
  field given the line has at the line and at the boundary of the domain. They are proved at every stopping time before
  the hit. At the hit only the mean inside each bounded component is proved which the line has cut off before and which
  lies in the domain. That the line has a limit at the hit is not proved either.
- **1.7**
  - Contacts of two lines on the boundary itself; a line from the boundary up to the continuation threshold itself.
  - Two lines from the real line where the angle of the right one exceeds the angle of the left one by π or more: that
    they cross at most once, and that lines which have merged stay together also where they return to the real line. The
    rule at each common point in ℍ, and that merged lines stay together as long as they stay in ℍ, are proved for all
    angles.
  - A line started inside the domain, after its first landing on the boundary.
  - A segment of the boundary in place of the second line: a hit at a jump of the boundary data, and, for a line from
    the real line, the height difference on the side of the hit which faces its start.
  - The law of the field given a line up to a stopping time and a second line. It is proved for starts inside, in the form
    described [here](DIFFERENCES.md#theorem-by-theorem), when the second line is given completely.
    For two interior lines of the field without a
    singularity in the whole plane, the form with one Gaussian is the third part of the statement `PlaneModPLawStmt`
    ([`PrintedP8fLaw`](../IGBlueprint/Lib/PrintedP8fLaw.lean)), which assumes that almost surely the stopped line has met the
    second one (or the time is zero); that part is open. The other two parts of the statement, which are for the field
    h_αβ with κ < 4 and α > −χ known modulo 2πχ, are proved: one line stopped at a positive time, with one Gaussian free
    field ([`printed_flowLine_planeModP`](../IGBlueprint/Lib/PrintedP5PlaneModP.lean)), and a stopped line with a whole
    second line, as a mixture ([`printed_flowLines_planeModP_mixture`](../IGBlueprint/Lib/PrintedP5PlaneModP.lean)). For a
    boundary segment in place of the second line the law is open.
  - Two lines of the field with a singularity, both started away from it, from different points or from the same one: the
    rule is proved at every single contact
    ([`PrintedIV.conic_off_rule_every_any`](../IGBlueprint/Lib/PrintedP8bRule.lean)).
    Open is what follows later: that lines which have
    met with a height difference in (0, πχ] do not cross afterwards (`OffContactStays` and `OffContactStaysNonneg` in
    [`PrintedP8bStay`](../IGBlueprint/Lib/PrintedP8bStay.lean)). The topological step is proved for two whole paths around
    the origin which go to infinity ([`NoCross.noCrossLifts`](../IGBlueprint/Lib/NoCrossRoot.lean)). That the lines of the
    field have the properties which it asks for, among them the rule at every meeting of a line with its own turns, is not
    joined to it here.
  - A line of the field with a singularity in the domain, started on the boundary.
- **1.8.** Two lines from different points of ℝ where the angle of the right one exceeds the angle of the left one by π
  or more: the law of the field and the last sentence. The last sentence at a tip which lies on another line, at a point
  of the line's own past: that every flow line of the conditional field from the tip is the line (proved only with
  conditions on the second curve, listed [here](DIFFERENCES.md#theorem-by-theorem)), and that the continuation is a function of the pieces and the field
  in the rest. In ℍ and in simply connected domains, for a line from inside: that no flow line of the conditional
  field from the tip returns to the starting point of the line (a condition on the second curve now). If nothing of a
  line from inside is drawn: the last sentence from the starting point itself. With starts on the boundary: data which
  are not piecewise constant. In a proper domain, when all lines start inside: that the means in the mixture given the
  paths alone differ by multiples of 2πχ, and one Gaussian field for complete lines given the paths alone (proved is a
  mixture). That the mean of the field given the lines has no harmonic part beyond its boundary values. One statement
  for all domains: the parts of the theorem do not all say the same.
- **1.9.** Two lines from the boundary with an angle gap of π or more. The field with a singularity inside the domain
  and a line started on the boundary: the number of its crossings with another line, and that it is a function of the
  field. Two statements on this line are used as hypotheses in the library and are not proved: that in every coupling,
  not only in one, near each of its stretches off the real line it is a line of a field without the singularity, from
  which the covering by lines started inside follows; and that a line started inside, away from the singularity, ends
  at the singularity, at a point of the real line or at infinity, from which it follows, in one coupling, how the line
  from the boundary goes on after it has cut the singularity off from infinity. The second one follows from one fact
  about the line started at the singularity, that away from the singularity its winding around it stays bounded
  ([`R4AOff.offLineEnds_of`](../IGBlueprint/Lib/PrintedR4AOffLines.lean)); the library does not prove this fact yet. The
  planned proof of the number of crossings uses that the line started at the singularity has a limit other than the
  singularity, possibly infinity, which is not proved yet either; other steps of that proof are open too.
- **1.10, κ = 2.** The domains and boundary values which are not in the [list](DIFFERENCES.md#theorem-by-theorem).
- **4.1, 4.6.** That the two sides are flow lines after the first hit of the boundary.
- **Domains.** Nothing is stated for starts on the boundary of a domain which is not simply connected. For starts on the
  boundary with data which are not piecewise constant, only ℍ is treated, with data piecewise constant near the start and up to the exit from that
  region (see 1.7); for 1.8 there only a transfer whose premise is not supplied.
