# Imaginary Geometry II–IV in Lean 4

[![source check: no unlisted sorry or axiom](https://github.com/nitromannitol/Imaginary-Geometry-dev/actions/workflows/source-check.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Imaginary-Geometry-dev/actions/workflows/source-check.yml)

Take a Gaussian free field `h` on a planar domain: a random "height", too rough to have values at points. Read it as a
field of compass needles, where the needle at a point has the direction `e^{i(h/χ + θ)}`. A *flow line* of `h` is a path
which follows the needles. Although `h` is not a function, these paths can be constructed, and they are the random
curves called SLE. Jason Miller and Scott Sheffield developed this in four papers. This repository checks the results of
the last three in the proof assistant Lean 4:

- *Imaginary geometry II: reversibility of SLE_κ(ρ₁;ρ₂) for κ ∈ (0,4)* ([arXiv:1201.1497](https://arxiv.org/abs/1201.1497)).
  An SLE curve for κ below 4, run backwards, is again a curve of the same family.
- *Imaginary geometry III: reversibility of SLE_κ for κ ∈ (4,8)* ([arXiv:1201.1498](https://arxiv.org/abs/1201.1498)).
  The same for κ′ between 4 and 8.
- *Imaginary geometry IV: interior rays, whole-plane reversibility, and space-filling trees*
  ([arXiv:1302.4738](https://arxiv.org/abs/1302.4738)). Flow lines started inside the domain: they exist, the field
  determines them, they meet by simple rules, and together they form a tree whose contour is a space-filling curve.
  From this follow the reversibility of whole-plane SLE and the local finiteness of the conformal loop ensembles.

**Where it stands.** This is work in progress, finished in public. The proofs follow a written proof of the three papers,
divided into 367 pieces. **367 of the 367 are proved.** Two of them, 76.2 and 76.3, are proved by
theorems on the mating of trees which the leobon12 group wrote; they are in [`companion/`](companion/README.md), published
here with its permission.
This counts steps of the written proof, not printed theorems. How many printed theorems are done is a different
question, and this is the answer to it:

All numbered theorems of Parts II and III are proved. Of Part IV, Theorems 1.2, 1.11 to 1.20, 4.12
and 5.1 are proved. Theorems 1.1, 1.4, 1.6 to 1.10, 4.1 and 4.6 are still proved only in part, 1.6 to 1.8 in their
corrected form ([*Where the Lean form differs from the print*](#where-the-lean-form-differs-from-the-print); the
correction of 1.7 (i) is under [*Where the print seems to need a correction*](#where-the-print-seems-to-need-a-correction));
each row below says which part, and
[*What is not proved*](#what-is-not-proved) says what is missing. Where a Lean statement is not word for word the printed
one, the row says "stated in this form", and
[*Where the Lean form differs from the print*](#where-the-lean-form-differs-from-the-print) gives the difference.

## The theorems

Every name is a declaration in the namespace `IGBlueprint` (`n3_2` stands for `IGBlueprint.n3_2`). Its proof uses no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`.

### Imaginary Geometry II

| Theorem | What it says | Lean |
|---|---|---|
| 1.1 | SLE_κ(ρ₁;ρ₂), ρ₁, ρ₂ > −2, is reversible | [`n3_2`](IGBlueprint/S03.lean) (0 < κ < 4); [`n7_1`](IGBlueprint/S07.lean) (κ = 4) |
| 1.4 | a conformally invariant family with one mark, the domain Markov property and a trace of no boundary length is SLE_κ(ρ) (stated in this form) | [`n1_1`](IGBlueprint/S01.lean), [`n1_2`](IGBlueprint/S01.lean), [`n1_3`](IGBlueprint/S01.lean) |
| 1.5 | SLE_κ(ρ_L;ρ_R) with many force points is reversible | [`n9_4`](IGBlueprint/S09.lean); uniqueness [`n13_5`](IGBlueprint/S13.lean) |
| 4.1 | a unique pair of paths with the two conditional laws | [`n14_1`](IGBlueprint/S14.lean) |
| 6.1, 6.2, 7.2 | reversibility of SLE_κ and of SLE_κ(ρ); the whole-plane pair | [`n14_2`](IGBlueprint/S14.lean) |

### Imaginary Geometry III

| Theorem | What it says | Lean |
|---|---|---|
| 1.1 | SLE_κ′, κ′ ∈ (4,8), is reversible | [`n17_3`](IGBlueprint/S17Reversal.lean) |
| 1.2 | SLE_κ′(ρ₁;ρ₂) is reversible (stated in this form) | [`n17_3`](IGBlueprint/S17Reversal.lean); [`n16_2`](IGBlueprint/S16.lean) |
| 1.3 | below the threshold the reversal is no SLE_κ′(ρ) | [`n16_1`](IGBlueprint/S16.lean) |

### Imaginary Geometry IV

"In part" means: what the row says is proved, and the printed theorem says more.

| Theorem | What is proved | Lean |
|---|---|---|
| 1.1 *in part* | The flow line from an interior point exists, and it is unique in law together with the field, in the plane and in a proper domain; in the domain it is simple or touches itself according to κ. In a proper domain the line is followed up to its exit from a compact window. In a proper domain, for every coupling of the line up to the boundary with the field, the mean of the field given the whole line, and at stopping times, from the start 0 | [`PrintedIV.flowLine_plane`](IGBlueprint/Lib/PrintedIVPlane.lean), [`PrintedIV.flowLine_domain`](IGBlueprint/Lib/PrintedIV1_1Domain.lean), [`PrintedIV.printed_domain`](IGBlueprint/Lib/PrintedP1Closed.lean); nodes [`n21_2`](IGBlueprint/S21Entrance.lean), [`n21_3`](IGBlueprint/S21Entrance.lean), [`n22_1`](IGBlueprint/S22.lean), [`n23_1`](IGBlueprint/S23.lean); tail [`PrintedIV.Tail.printedWholeValuesClosureExists_holds`](IGBlueprint/Lib/PrintedP1TailHolds.lean), [`PrintedIV.Tail.printedStopValues_holds`](IGBlueprint/Lib/PrintedP1TailHolds.lean) |
| 1.2 | the path is a function of the field | [`n28_3`](IGBlueprint/S28Graph.lean) |
| 1.4 *in part* | the same as 1.1 for a field with an argument singularity, with the same limit | the three theorems of row 1.1 |
| 1.6 *in part* | The counterflow line, κ′ > 4. *In the whole plane:* the coupling exists; the law of the field given the line at every stopping time, also an infinite one; the angles ±π/2 on the two sides, and the values on each component which the line has cut off; the law of the line is that of the print; uniqueness among Loewner traces with a continuous driver; for α ≤ −3χ/2 the field determines the line. *In a proper domain:* the same before the line first hits the boundary, for the field given the line together with its multiple of 2π(χ+α), with two exceptions: the law of the line is not described there, and in a cut off component which contains a hole of the domain the values are described on the line only. One coupling serves all windows of an exhaustion. Given the whole line before the hit together with its multiple, the field is a free field with zero boundary values off the closure of the line plus a harmonic mean. On each bounded component which the line has cut off before the hit and which lies in the domain this mean is the one of the whole plane; elsewhere its values at the line and at the boundary of the domain are open. The exact form is [below](#theorem-by-theorem) | plane [`PrintedIV.counter_END`](IGBlueprint/Lib/PrintedP16RootEnd.lean), at infinity [`PrintedIV.counter_sameAtInfinity_field`](IGBlueprint/Lib/PrintedP16RootFrame.lean), domain [`PrintedIV.counterProper_of`](IGBlueprint/Lib/PrintedP16RootProper.lean), at the hit [`PrintedIV.Limit.counter_hit`](IGBlueprint/Lib/PrintedP16HitTime.lean); [`PrintedIV.counter_plane`](IGBlueprint/Lib/PrintedIVPlane.lean), [`PrintedIV.counter_domain`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.counter_plane_angles`](IGBlueprint/Lib/PrintedP2b.lean), [`PrintedIV.counter_domain_angles`](IGBlueprint/Lib/PrintedP2b.lean), [`PrintedIV.counter_outer`](IGBlueprint/Lib/PrintedP2cLink.lean), [`PrintedIV.curve_values_of_grounded`](IGBlueprint/Lib/PrintedP2dCurve.lean); cut off [`PrintedIV.Cutoff.exists_cutoffLaw`](IGBlueprint/Lib/PrintedP16Cutoff.lean) |
| 1.7 *in part* | How two flow lines meet (cross, merge or bounce, by the height difference): for starts inside the domain; for starts on the real line or inside, in ℍ; the same in a simply connected domain. For the field with a singularity in the domain, the same rule at every contact of two lines started away from it, from different points or from the same one, and of two lines both started at it (where they meet, for the turn of the first line which meets the second one there); these two do not cross. For one line started at the singularity and one started away from it, the rule at every contact at which both lines are simple arcs near their times. Lines which have merged stay together, for the field with a singularity too (for two lines both started at it see 1.9). Which segments of the boundary stop a line. For the field without a singularity one theorem without a premise joins this, for two starts inside or on the real line in ℍ, the same in a simply connected domain, read in ℍ through a conformal map, and for two starts inside any domain with a Green function or in the plane: at every common point inside the domain the rule holds, also where a line touches itself; the lines cross at most once, which for two starts on the real line is said only when the angle of the line from the right start exceeds the angle of the line from the left start by less than π; and a line which has shared a stretch with the other one follows it as long as it stays inside the domain. It also contains the statement on boundary segments in ℍ and in simply connected domains, with a local statement on the law of the field where a line from inside lands. Otherwise it contains neither the law of the field given the lines nor common points of two lines on the boundary; what else is missing is listed under [What is not proved](#what-is-not-proved). The field given complete lines has the flow line values on both sides. The law of the field given one line stopped at a positive time, and given a stopped line and a whole second line, for starts inside (in the form described [below](#theorem-by-theorem)). The meeting rule for two lines from the boundary in ℍ also holds for boundary data which are piecewise constant only near the start, up to the exit from that region. The height difference is read from the windings of the two lines; that it is the jump of the mean in the caption is proved only at isolated contacts of a line with a line, with the heights of the mean on the lines as a premise | interior [`PrintedIV.interaction_interior`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.two_ray_rule`](IGBlueprint/Lib/PrintedP4K5Rule.lean); singularity [`PrintedIV.conic_off_rule_every_any`](IGBlueprint/Lib/PrintedP8bRule.lean), [`PrintedIV.conic_zeros_rule_every`](IGBlueprint/Lib/PrintedP11SamePoint.lean), [`PrintedIV.P8d.conic_zero_off_rule_every`](IGBlueprint/Lib/PrintedP8dEvery.lean); in ℍ [`PrintedIV.Assembly.flow_line_interaction_halfPlane`](IGBlueprint/Lib/PrintedIV17Holds.lean); domain [`PrintedIV.Domain.flow_line_interaction_domain`](IGBlueprint/Lib/PrintedP4Domain.lean), which takes the theorem in ℍ as its argument; joined, without a singularity [`PrintedIV.Domain.flow_line_interaction_holds`](IGBlueprint/Lib/PrintedP17EndHolds.lean); staying together [`PrintedIV.merged_stay_plane`](IGBlueprint/Lib/PrintedP11Stay.lean), [`PrintedIV.merged_stay_conic_off_off_any`](IGBlueprint/Lib/PrintedP11StayDisk.lean), [`PrintedIV.merged_stay_conic_zero_off`](IGBlueprint/Lib/PrintedP11StayConic.lean), [`PrintedIV.Assembly.boundary_lines_no_separate_every`](IGBlueprint/Lib/PrintedIV17Holds.lean); boundary segments [`PrintedIV.wall_rule_interior`](IGBlueprint/Lib/PrintedWall.lean), [`PrintedIV.wall_rule_boundary`](IGBlueprint/Lib/PrintedWall.lean), [`n27_6`](IGBlueprint/WallArrival.lean); law [`printed_flowLine_stop`](IGBlueprint/Lib/PrintedP5Law.lean), [`printed_flowLines_pair`](IGBlueprint/Lib/PrintedP5Law.lean), for two interior lines of the field without a singularity in a proper domain [`PrintedIV.interior_law_domain`](IGBlueprint/Lib/PrintedP8fLaw.lean) with [`PrintedIV.pairLawStmt_holds`](IGBlueprint/Lib/PrintedP5LawWords.lean); general data [`PrintedIV.General.Root.lineUpTo_exists_unique`](IGBlueprint/Lib/PrintedP4GeneralRoot.lean), [`PrintedIV.General.Root.interaction_general`](IGBlueprint/Lib/PrintedP4GeneralRoot.lean); jump [`PrintedHeightJump.gapIsJumpPlane`](IGBlueprint/Lib/PrintedHeightJumpSolve.lean) |
| 1.8 *in part* | Several flow lines, stopped one after another, with starts inside the domain (in the plane and in a proper domain), or inside and on the boundary (ℍ and, through a conformal map, simply connected domains; piecewise constant data; a condition on the angles of the boundary lines): the field off them, the boundary values, going on after a stop for starts inside, and the continuation of each line near its tip. The last sentence as equality of curves: at the current tip of a line, when all lines start inside, none has a singularity and none is drawn completely, while the tip stays off the other lines. Complete lines: the values on both sides; in the plane, for α = β = 0, the field given the paths alone is one Gaussian field. For boundary data which are piecewise constant only near the start, in ℍ, a transfer only. The last sentence: from its tip each line goes on as a flow line of the conditional field and is the only one, up to its first contact, for lines from inside without a singularity and, in ℍ and simply connected domains, also with lines from the boundary; in some cases only among curves with the conditions listed [below](#where-the-lean-form-differs-from-the-print) | [`PrintedIV.P18.theorem18Narrow`](IGBlueprint/Lib/PrintedP18NarrowB.lean), [`PrintedIV.commutationInterior`](IGBlueprint/Lib/PrintedP4Theorem18.lean), [`PrintedIV.commutationHalfPlaneAnyStopsNarrow_holds`](IGBlueprint/Lib/PrintedP4AnyRoot.lean), [`PrintedIV.commutationHalfPlaneFull2Narrow_holds`](IGBlueprint/Lib/PrintedP4Full3Root.lean), [`PrintedIV.Domain.commutationDomainFull2Narrow_holds`](IGBlueprint/Lib/PrintedP18Domain.lean), [`PrintedIV.commutationPlane`](IGBlueprint/Lib/PrintedP18Plane.lean), [`PrintedIV.lastSentenceInterior`](IGBlueprint/Lib/PrintedP4DiskExist.lean), [`PrintedIV.commutation_interior`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.free_tip_print`](IGBlueprint/Lib/PrintedIV1_8Tip.lean), [`PrintedIV.complete_lines`](IGBlueprint/Lib/PrintedP7.lean), [`PrintedIV.complete_lines_outer`](IGBlueprint/Lib/PrintedP7Outer.lean), [`PrintedIV.complete_lines_paths`](IGBlueprint/Lib/PrintedP7Paths.lean), [`n31_2`](IGBlueprint/S31Nets.lean); transfer [`PrintedIV.General.Root.conditional_law_general`](IGBlueprint/Lib/PrintedP4GeneralRoot.lean); last sentence [`PrintedIV.P18.lastSentenceInteriorWhole`](IGBlueprint/Lib/PrintedP18Whole.lean), [`PrintedIV.P18.lineGoesOn_narrow`](IGBlueprint/Lib/PrintedP4LineGoesOn.lean) |
| 1.9 *in part* | Two flow lines cross at most once: starts inside, or on the real line with an angle gap below π, in ℍ and in a simply connected domain. For the field with a singularity: the bound on the number of crossings for starts inside; two lines both started at the singularity do not cross; at most one crossing when the singularity is on the boundary, in ℍ and in a simply connected domain (there the singular term is α arg of the chart variable). Shared stretches: once one of two lines runs along the other, both run forward together until one of them ends, and no stretch of either line lies in its own past; for two lines of the field without a singularity, both started inside, and for a line started at a singularity inside the domain (α > −χ) with any second line started inside or at it. In the whole plane, for κ < 4 and α > −χ, a line started away from the singularity finally leaves every compact set which does not contain the singularity. For the field in ℍ with a singularity inside and a line started on the real line (α > −χ, piecewise constant data): the line exists; if its life is finite it has a limit at the end, and if it is infinite it tends to infinity; in one coupling, every stretch of it off the real line before the end of its life runs along one of countably many lines started inside, away from the singularity. The rest of 1.9 is [open](#parts-of-printed-theorems-of-part-iv) | [`PrintedIV.crossing_interior`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.theorem_1_9`](IGBlueprint/Lib/PrintedIV19.lean), [`PrintedIV.Domain.theorem_1_9_domain`](IGBlueprint/Lib/PrintedIV19Domain.lean) (takes the statement in ℍ as its argument); singularity [`PrintedIV.crossing_cone`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.crossing_cone_apex`](IGBlueprint/Lib/PrintedP11Apex.lean), [`PrintedIV.cone_apex_no_crossing`](IGBlueprint/Lib/PrintedP11Apex.lean), [`PrintedIV.theorem_1_9_apex_boundary`](IGBlueprint/Lib/PrintedIV19ConeApexClosed.lean), [`PrintedIV.Domain.theorem_1_9_apex_boundary_domain`](IGBlueprint/Lib/PrintedIV19ConeApexDomain.lean), [`PrintedIV.conic_no_cross_back`](IGBlueprint/Lib/PrintedP8bBack.lean); shared stretches [`PrintedIV.theorem_1_9_ordinary_stretches`](IGBlueprint/Lib/PrintedP4CleanOrdinary.lean), [`PrintedIV.theorem_1_9_cone_stretches`](IGBlueprint/Lib/PrintedP4OffNoRetraceHolds.lean); whole plane [`Lib.PrintedEscape.planeLineEscapeAll`](IGBlueprint/Lib/PrintedEscapeAll.lean); line from the real line with a singularity inside [`PrintedIV.R4A.singular_line_exists_proved`](IGBlueprint/Lib/PrintedR4ALineExists.lean), [`PrintedIV.EndFinal.singularLineEndLimit_holds`](IGBlueprint/Lib/PrintedR4AEndFinal.lean), [`PrintedIV.EndFinal.singularLineToInfinity_holds`](IGBlueprint/Lib/PrintedR4AEndFinal.lean), [`PrintedIV.R4A.singular_line_exists_covered`](IGBlueprint/Lib/PrintedR4ACoveredExists.lean) |
| 1.10 *in part* | The flow lines form a tree; lines and field determine each other. At κ = 2 for the domains listed [below](#where-the-lean-form-differs-from-the-print) | [`PrintedIV.tree_determines_plane`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.tree_determines_domain`](IGBlueprint/Lib/PrintedP11.lean); κ = 2 [`p6a`](IGBlueprint/Lib/PrintedIV1_10Punct.lean), [`p6a_thick`](IGBlueprint/Lib/PrintedIV1_10.lean), [`p6a_lines`](IGBlueprint/Lib/PrintedIV1_10Lines.lean), [`Lib.P6b.p6b`](IGBlueprint/Lib/P6bTheorem.lean), [`Lib.P6b.p6b_point`](IGBlueprint/Lib/P6bPoint.lean), [`PrintedIV.p6c_notThin`](IGBlueprint/Lib/PrintedP6c.lean) |
| 1.11 | one flow line given another from the same point (stated in this form) | [`n29_5`](IGBlueprint/S29Banks.lean), [`n29_8`](IGBlueprint/S29Cones.lean), [`n29_10`](IGBlueprint/S29Three.lean) |
| 1.12 | whole-plane and radial SLE(ρ) reach their target | [`n20_1`](IGBlueprint/S20.lean) |
| 1.13, 1.14, 1.15 | boundaries and range of the counterflow line at a point; its law given the boundaries, also in the plane (stated in this form) | [`n71_1`](IGBlueprint/S71Summary.lean), [`n71_3`](IGBlueprint/S71Summary.lean), [`n71_4`](IGBlueprint/S71Summary.lean) |
| 1.16, 1.19 | space-filling SLE exists, it and the field determine each other; time reversal | [`n71_1`](IGBlueprint/S71Summary.lean), [`n68_3`](IGBlueprint/S68Order.lean), [`n36_2`](IGBlueprint/S36Jordan.lean) |
| 1.17 | CLE is locally finite | [`n36_3`](IGBlueprint/S36CLE.lean) |
| 1.18 | reversibility above 8 | [`n19_4`](IGBlueprint/S19.lean) |
| 1.20 | whole-plane reversibility | [`n76_6`](IGBlueprint/S76Limit.lean) |
| 4.1, 4.6 *in part* | The two sides of the counterflow line are flow lines, of angles π/2 and −π/2, up to the first hit of the circle; in a Jordan domain, up to the exit from a compact window. The law of the counterflow line between its two sides | [`PrintedIV.p10a`](IGBlueprint/Lib/PrintedP10a.lean), [`PrintedIV.p10b_jordan`](IGBlueprint/Lib/PrintedP10bClosed.lean), [`PrintedIV.p10b_determined`](IGBlueprint/Lib/PrintedP10b.lean), [`PrintedIV.p10c`](IGBlueprint/Lib/PrintedP10c.lean), [`PrintedIV.p10d_given`](IGBlueprint/Lib/PrintedP10d.lean), [`n72_1`](IGBlueprint/S72Cone.lean) |
| 4.12 | space-filling SLE with two weights | [`n71_1`](IGBlueprint/S71Summary.lean) |
| 5.1 | the whole-plane pairs with the two conditional laws (stated in this form) | [`n77_1`](IGBlueprint/S77Ordered.lean) |

## What is not proved

### Parts of printed theorems of Part IV

The points below have no complete proof here.

- **1.1, 1.4.** The line in a proper domain up to the first hit of the boundary. Proved for every coupling of such a
  line with the field: the mean given the whole line and at stopping times, from the start 0 (see
  [below](#theorem-by-theorem)).
- **1.6.** In a proper domain, at the time at which the line first hits the boundary: the values which the mean of the
  field given the line has at the line and at the boundary of the domain. They are proved at every stopping time before
  the hit. At the hit only the mean inside each bounded component is proved which the line has cut off before and which
  lies in the domain. That the line has a limit at the hit is not proved either.
- **1.7**
  - Contacts of two lines on the boundary itself; a line from the boundary up to the continuation threshold itself.
  - Two lines from the real line where the angle of the right one exceeds the angle of the left one by π or more: that
    they cross at most once. The rule at each common point in ℍ, and that lines which have merged stay together, are
    proved for all angles.
  - A line started inside the domain, after its first landing on the boundary.
  - A segment of the boundary in place of the second line: a hit at a jump of the boundary data, and, for a line from
    the real line, the height difference on the side of the hit which faces its start.
  - The law of the field given a line up to a stopping time and a second line. It is proved for starts inside, in the form
    described [below](#theorem-by-theorem), when the second line is given completely.
    For two interior lines of the field without a
    singularity in the whole plane, the form with one Gaussian is the third part of the statement `PlaneModPLawStmt`
    ([`PrintedP8fLaw`](IGBlueprint/Lib/PrintedP8fLaw.lean)), which assumes that almost surely the stopped line has met the
    second one (or the time is zero); that part is open. The other two parts of the statement, which are for the field
    h_αβ with κ < 4 and α > −χ known modulo 2πχ, are proved: one line stopped at a positive time, with one Gaussian free
    field ([`printed_flowLine_planeModP`](IGBlueprint/Lib/PrintedP5PlaneModP.lean)), and a stopped line with a whole
    second line, as a mixture ([`printed_flowLines_planeModP_mixture`](IGBlueprint/Lib/PrintedP5PlaneModP.lean)). For a
    boundary segment in place of the second line the law is open.
  - Two lines of the field with a singularity, both started away from it, from different points or from the same one: the
    rule is proved at every single contact
    ([`PrintedIV.conic_off_rule_every_any`](IGBlueprint/Lib/PrintedP8bRule.lean)).
    Open is what follows later: that lines which have
    met with a height difference in (0, πχ] do not cross afterwards (`OffContactStays` and `OffContactStaysNonneg` in
    [`PrintedP8bStay`](IGBlueprint/Lib/PrintedP8bStay.lean)). The topological step is proved for two whole paths around
    the origin which go to infinity ([`NoCross.noCrossLifts`](IGBlueprint/Lib/NoCrossRoot.lean)). That the lines of the
    field have the properties which it asks for, among them the rule at every meeting of a line with its own turns, is not
    joined to it here.
  - A line of the field with a singularity in the domain, started on the boundary.
- **1.8.** Two lines from different points of ℝ where the angle of the right one exceeds the angle of the left one by π
  or more: the law of the field and the last sentence. The last sentence at a tip which lies on another line, at a point
  of the line's own past: that every flow line of the conditional field from the tip is the line (proved only with
  conditions on the second curve, listed below), and that the continuation is a function of the pieces and the field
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
  ([`R4AOff.offLineEnds_of`](IGBlueprint/Lib/PrintedR4AOffLines.lean)); the library does not prove this fact yet. The
  planned proof of the number of crossings uses that the line started at the singularity has a limit other than the
  singularity, possibly infinity, which is not proved yet either; other steps of that proof are open too.
- **1.10, κ = 2.** The domains and boundary values which are not in the list below.
- **4.1, 4.6.** That the two sides are flow lines after the first hit of the boundary.
- **Domains.** Nothing is stated for starts on the boundary of a domain which is not simply connected. For starts on the
  boundary with data which are not piecewise constant, only ℍ is treated, with data piecewise constant near the start and up to the exit from that
  region (row 1.7); for 1.8 there only a transfer whose premise is not supplied.

### Nodes 76.2 to 76.5

The work is divided into 367 statements, called *nodes* (see [*The 367 nodes*](#the-367-nodes)). All have proofs. The
last four to be proved use the mating of trees:

| Node | Title | Where | State |
|---|---|---|---|
| 76.2 | Equal lengths at repeated visits | [`n76_2`](IGBlueprint/S76QuantumWeld.lean) | proved, by the theorem in `companion/` |
| 76.3 | Cutting a thin cone | [`n76_3`](IGBlueprint/S76Welding.lean) | proved, by the theorem in `companion/` |
| 76.4 | Welding a diagonal bridge | [`n76_4`](IGBlueprint/S76WeldingRoot.lean) | proved, from 76.3 |
| 76.5 | Conditioning on a small bead | [`n76_5`](IGBlueprint/S76LimitRoot.lean) | proved, from 76.3 and 76.4 |

The theorems behind 76.2 and 76.3 are those of the leobon12 group in [`companion/`](companion/README.md), published here
with its permission. Node 76.5 belongs to a second proof of Theorem 1.20, and it is not a numbered theorem of the
papers. Its Lean statement has been corrected. The last correction: it asked for an analytic function with compact
support where a smooth one is meant ([`docs/WHO-DOES-WHAT.md`](docs/WHO-DOES-WHAT.md)).

Of the nodes proved, 69.2, 69.3, 69.4 and 70.1 are statements on an event (`lowerFirstGenuine`). The event has positive probability for every
parameter, word and starting point which these nodes allow (`pos` in [`N69Pos`](IGBlueprint/Lib/N69Pos.lean)), also
together with a regular landing in any given interval of the line (`pos_in`).

## Where the Lean form differs from the print

### Where the print seems to need a correction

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
  ([`PrintedIV.conic_off_one_side`](IGBlueprint/Lib/PrintedP8bOff.lean)). For α ≥ 0 all crossings have one direction
  ([`PrintedIV.conic_off_one_side_of_nonneg`](IGBlueprint/Lib/PrintedP8bTwo.lean)), and for every α this holds when one of the lines
  starts at the singular point ([`Lib.N29_12Fin.conic_one_side`](IGBlueprint/Lib/PrintedP8bBack.lean)).
- **Slips, without a change of content.** 1.7, last sentence: η₁ ends at the boundary segment, not η₂ (proved:
  `wall_rule_boundary`, `wall_range_interior`, `wall_rule_interior` in [`PrintedWall`](IGBlueprint/Lib/PrintedWall.lean)).
  Remark after 1.7: "bounce off" and "cross" are exchanged. 1.8: the indices ξ_j are in {1,…,n}, not {1,…,N}. Also 1.7
  writes the law on ℂ ∖ (…) where the setup has a domain D.

### What the print does not define

- **1.7 and 1.8, a line started on the boundary.** The print lets the lines start anywhere in the closure of a domain
  D ⊆ ℂ. We found no definition of a line from the boundary when D is not simply connected: Part I (Section 1, after
  Theorem 1.1) defines it in ℍ and, by a conformal map, for "a simply connected domain homeomorphic to the disk", with
  piecewise constant boundary data. For other data Part I (Section 3, after Proposition 3.4) says only this: the data must
  be piecewise constant near the start, and the line "will only be defined up until it hits a
  boundary segment which does not have piecewise constant boundary data". Our theorems have boundary starts in ℍ and in
  simply connected domains, with piecewise constant data, and in ℍ also with data piecewise constant only near the
  start, up to the exit from that region. Still open there: other domains, a line after the exit, contacts on the
  boundary, and the continuation after a stop. *By reading only.*

### Theorem by theorem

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
    stopped inside, the mixture is a real one (`n26_4` in [`S26Counterexample`](IGBlueprint/S26Counterexample.lean));
    for κ′ = 6, α = −2χ, β = 0, a pairing of the field is not normal given the counterflow line of 1.6 (`n26_5`, same
    file). Our theorems state the mixture (`counterProper_of`, `commutationInterior`). In the whole plane the field is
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
    ([`PrintedIV.Tail.printedWholeValuesClosureExists_holds`](IGBlueprint/Lib/PrintedP1TailHolds.lean)). κ in (0,4), ρ > −2, any β; a proper domain with a
    Green function containing the start 0; a harmonic datum; a fixed exhaustion by windows. For every coupling of the
    path up to the boundary with the field: given the lifted path, the field is a limit mean plus a zero boundary field
    off the closure of the path. The limit mean is harmonic there, and away from the closure of the part of the path
    after the exit from a window it has, in the Sobolev sense, the boundary values of the mean given the path up to that
    exit. For the same lifted path, two limit means as in this theorem agree on every test function, almost surely for
    each ([`PrintedIV.lawUpToClosure_mean_unique`](IGBlueprint/Lib/PrintedP1TailUnique.lean); this uses the
    conditional law only, not the boundary values). Not said: anything at infinity or at limit points of the later part
    of the path. This theorem treats only the end time and only the start 0. The law of the coupling does not depend on
    the exhaustion (`printed_exhaustion`); the lifts and means here are for the fixed one.
  - *Stopping times of the whole path*, the end time allowed
    ([`PrintedIV.Tail.printedStopValues_holds`](IGBlueprint/Lib/PrintedP1TailHolds.lean)). Same setting. There are lifted stopped paths, means `Mi i` on the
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
    ([`PrintedIV.counter_END`](IGBlueprint/Lib/PrintedP16RootEnd.lean)). The stopping times are those of the path, they
    may be infinite, and the conditioning is on the stopped path alone. The boundary conditions at infinity are read so:
    far from the start the field given the path stopped at a finite time is close in total variation to the field itself
    ([`PrintedIV.counter_sameAtInfinity_field`](IGBlueprint/Lib/PrintedP16RootFrame.lean)). On each component which the
    path has cut off the mean, read in the disk, is bounded and harmonic, with the values of the left and the right side
    of the path up to one constant in the lattice of the period.
  - *In a proper domain* the line is followed up to its exit from every compact window, and one coupling serves all
    windows of an exhaustion ([`PrintedIV.counterProper_of`](IGBlueprint/Lib/PrintedP16RootProper.lean)). The law of the
    line itself is not part of the statement there. At every
    stopping time before the line first hits the boundary the field is Gaussian given the line together with the multiple
    which it carries, not given the line alone. On the line the mean has the values of the mean of the plane; in a cut
    off component which contains a hole of the domain these values are described on the line only.
    At the hit ([`PrintedIV.Limit.counter_hit`](IGBlueprint/Lib/PrintedP16HitTime.lean)): given the whole line before the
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
    recipe (see [`n29_16`](IGBlueprint/S29Phase.lean)). The boundary values are stated on each simple arc with its own
    multiple of 2πχ, with no separate condition at ends of lines or meeting points. The domain contains 0 even when α =
    β = 0, and the lines start at interior points other than 0. The stopping time is taken at a size which the stopped
    line attains ([`printed_flowLine_stop`](IGBlueprint/Lib/PrintedP5Law.lean),
    [`printed_flowLines_pair`](IGBlueprint/Lib/PrintedP5Law.lean)).
    In the whole plane, for the field known modulo 2πχ, the field given one line stopped at a positive time is one
    Gaussian free field ([`printed_flowLine_planeModP`](IGBlueprint/Lib/PrintedP5PlaneModP.lean)).
  - The height difference is defined from the windings of the two lines, not as the jump of the conditional field. That
    the two agree is proved in the plane, in a proper domain and for the field with a singularity
    ([`PrintedHeightJump.gapIsJumpPlane`](IGBlueprint/Lib/PrintedHeightJumpSolve.lean), [`PrintedHeightJump.gapIsJumpDomain`](IGBlueprint/Lib/PrintedHeightJumpSolve.lean),
    [`PrintedHeightJump.gapIsJumpConic`](IGBlueprint/Lib/PrintedHeightJumpSolve.lean)), with three limits. The contact is isolated: no other stretch of the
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
    ([`PrintedIV.General.Root.lineUpTo_exists_unique`](IGBlueprint/Lib/PrintedP4GeneralRoot.lean),
    [`PrintedIV.General.Root.interaction_general`](IGBlueprint/Lib/PrintedP4GeneralRoot.lean)). Not covered for such data: a line after it has left V,
    contacts on the boundary itself, lines started inside the domain, domains other than ℍ.
- **1.8.** Lean has one theorem, [`PrintedIV.P18.theorem18Narrow`](IGBlueprint/Lib/PrintedP18NarrowB.lean),
  with the condition on the angles of the boundary lines given below. Its parts for the different domains, most of them
  also stated on their own, do not all say the same.
  - *Starts inside only*, in the plane and in a proper domain with a Green function, with any harmonic boundary data
    ([`PrintedIV.commutationInterior`](IGBlueprint/Lib/PrintedP4Theorem18.lean); the plane case, with the field known
    modulo 2πχ, is also stated on its own: [`PrintedIV.commutationPlane`](IGBlueprint/Lib/PrintedP18Plane.lean)). The
    stops of one line may come in any order. The boundary values are stated as odd reflection across the sides of the
    lines in charts at rational times. For lines without a singularity, none of them drawn completely: the continuation
    is the germ at the current tip with local agreement with flow lines, and the last sentence holds
    ([`PrintedIV.lastSentenceInterior`](IGBlueprint/Lib/PrintedP4DiskExist.lean)): at the current tip of a line, off the
    other lines, the line is a flow line of the conditional field from the tip, and every such flow line is the same
    curve while the tip stays off the other lines. Here "flow line of the conditional field" is read as: a regular curve
    with the same past, which meets no other line, starts at the tip as the germ of a flow line of that field and is
    followed locally by flow lines from a dense set of points. The same holds when other lines are drawn completely
    and, from every rational time, when nothing of the line is drawn; and a flow line of the conditional field from the
    tip which is followed up to its first contact makes that contact at the same point as the line, after the same
    curve ([`PrintedIV.P18.lastSentenceInteriorWhole`](IGBlueprint/Lib/PrintedP18Whole.lean)). All lines start inside, and the tip is off the other
    lines; tips on another line are treated at the end.
  - *Starts inside and on the boundary in ℍ*, with piecewise constant data
    ([`PrintedIV.commutationHalfPlaneAnyStopsNarrow_holds`](IGBlueprint/Lib/PrintedP4AnyRoot.lean), stops in any order;
    [`PrintedIV.commutationHalfPlaneFull2Narrow_holds`](IGBlueprint/Lib/PrintedP4Full3Root.lean) is the form with the
    stops of one line in time order). For a line from inside a stop may also be the whole line or nothing; a line from
    the boundary may be stopped at the end of its lifetime.
  - *The same in a simply connected domain*, read through a conformal map from ℍ
    ([`PrintedIV.Domain.commutationDomainFull2Narrow_holds`](IGBlueprint/Lib/PrintedP18Domain.lean)) with the stops of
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
      of the conditional field ([`PrintedIV.P18.lineGoesOn_narrow`](IGBlueprint/Lib/PrintedP4LineGoesOn.lean)), every
      such flow line is the same curve up to the first contact of either with the rest of the boundary
      ([`PrintedIV.P18.lineOnly_narrow`](IGBlueprint/Lib/PrintedP4LineOnly.lean)), and one which is followed up to its
      first contact makes it at the same point as the line, after the same curve
      ([`PrintedIV.lineToContact`](IGBlueprint/Lib/PrintedP4LineContact.lean)).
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
    ([`PrintedIV.complete_lines_paths`](IGBlueprint/Lib/PrintedP7Paths.lean)).
  - *Data piecewise constant only near the start*, in ℍ: a transfer only
    ([`PrintedIV.General.Root.conditional_law_general`](IGBlueprint/Lib/PrintedP4GeneralRoot.lean)). A Gaussian conditional law off the lines stopped in V,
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

## The 367 nodes

The proofs follow a written proof of the three papers, divided into 367 statements, numbered like `71.1`: node 71.1 is
the declaration `IGBlueprint.n71_1`. **The nodes are not theorems of the papers.** Most of them are lemmas and
intermediate steps; one node can carry several printed theorems (71.1 is used for 1.13, 1.16, 1.19 and 4.12), and one
printed theorem can need several nodes. So "367 of 367" counts steps of this proof, and says nothing about how many
printed theorems are done; that is what the tables above are for. Several theorems of Part IV are stated as printed only
in the files `IGBlueprint/Lib/Printed*.lean`, which are joined from the nodes and are not counted in the 367.

A node is **proved strictly** when `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. An open
node has the body `by sorry`; there is none now.

<!-- counts:start -->
| State | Nodes |
|---|---|
| Proved, strictly | 367 |
| Proved modulo the named theorems | 0 |
| Without a proof | 0 |
| Total | 367 |
<!-- counts:end -->

The table counts the nodes of this library; the proofs of 76.2 to 76.5 use the files in `companion/`.

[`docs/nodes.tsv`](docs/nodes.tsv) lists for every node its declaration, title, file and its state in this repository
(`strict` or `open`).
[`docs/WHO-DOES-WHAT.md`](docs/WHO-DOES-WHAT.md) says which group works on what, and which statements were changed from
their first form and why.

## What is assumed

- The Lean kernel and the three standard axioms `propext`, `Classical.choice`, `Quot.sound`. There is no other axiom.
- Mathlib, and the library named under [*Building*](#building), which contains the Lean form of *Imaginary Geometry* I and
  of Sheffield's quantum zipper. Their definitions, and those of this repository, are part of what a reader has to check.
- No theorem of the tables rests on a theorem from the literature without a Lean proof.

Five theorems of other authors were at first quoted without a proof. Four are proved here in the quoted form:

| Declaration | Source |
|---|---|
| `IGBlueprint.Lib.ExtYu.prop_2_1` | P. Yu, *Time-reversal of multiple-force-point chordal SLE_κ(ρ)*, arXiv 2211.04581v2, Proposition 2.1 |
| `IGBlueprint.Lib.ExtWangWuLevel.two_level_lines` | M. Wang and H. Wu, *Level lines of Gaussian free field I*, arXiv 1412.3839v3, Proposition 2.4.5 |
| `IGBlueprint.Lib.ExtWangWuLevel.level_line_reversal` | M. Wang and H. Wu, arXiv 1412.3839v3, Theorem 1.1.6 |
| `IGBlueprint.Lib.ExtZhan.reversal_one_force` | D. Zhan, *Reversibility of some chordal SLE(κ; ρ) traces*, arXiv 0807.3265v2, Theorem 1.1 |

The fifth (P. Yu, Theorem B, case κ ∈ (0, 4]) is not proved in general. Only node 6.5 used it, for words with one mark,
and that case is proved as `IGBlueprint.Lib.ExtYuOne.wY_rev_one`.

## Building

The project uses Lean 4.34.0-rc2 (see `lean-toolchain`), Mathlib, and the Lean library
[`leobon12/lean-formalizations`](https://github.com/leobon12/lean-formalizations) (*Imaginary Geometry* I, the quantum
zipper and others), both at the commits named in `lakefile.lean`. Lake fetches them:

```sh
lake exe cache get
lake build
```

`lake exe cache get` downloads compiled files for Mathlib only; the library and this project are compiled on your
machine. The build is large and takes a long time.

`lake build` also compiles the folder [`companion/`](companion/README.md), as the libraries `MoT` and `MoTWeld` of
`lakefile.lean`. Nodes 76.2 to 76.5 need it, and there is no further step. To compile only these four nodes and what
they need: `lake build IGBlueprint.S76QuantumWeld IGBlueprint.S76LimitRoot`.

**Checks so far.** The proofs were compiled on the machines of the two groups. The badge at the top belongs
to a check of the source text on GitHub's machines: every Lean file is read, and the check fails if one contains an
axiom or a `sorry`. The one exception is the statements which the comparator is to compare:
each pair in [`IGBlueprintAudit/`](IGBlueprintAudit/) states them with `sorry` in its `Challenge.lean`, and proves them
from the library in its `Solution.lean`. One folder, `Wrong/`, is a deliberately false copy of the statement of `Trial/`,
which the comparator must reject; it has no proof. Nothing imports a `Challenge.lean`, and `lake build` does not compile
`IGBlueprintAudit/`.
The check compiles nothing. A build of the library from source on GitHub's
machines, in several jobs one after another because one job may run six hours only, is under way; it gets its badge when it
has passed. No comparator run has been made for this repository yet.

325 files in `IGBlueprint/Lib` are imported by nothing that `IGBlueprint.lean` imports, so `lake build` does not compile
them. No node and no theorem named in this README is in one of them or uses one. The last job of the build on GitHub's
machines compiles them, by the list [`scripts/ci/outside.txt`](scripts/ci/outside.txt), and fails if a Lean file of the
library or of `companion/` is then left without a compiled file.

## How to check a theorem

After building, put the following in a file `Check.lean` at the root of the repository:

```lean
import IGBlueprint
#check @IGBlueprint.n17_3
#print axioms IGBlueprint.n17_3
```

and run `lake env lean Check.lean`. The answer names only `propext`, `Classical.choice` and `Quot.sound`, and `#check`
shows whether the theorem has a named hypothesis. This shows that the proof is complete. That the statement says what the
paper says has to be checked by reading the statement and the definitions it uses.

## Where things are

- `IGBlueprint.lean` imports all 367 nodes and the theorems of Part IV as printed.
- The nodes are in the files `IGBlueprint/SxxName.lean`. The definitions they use are in `IGBlueprint/SxxNameData.lean`
  and in the other files directly under `IGBlueprint/`.
- The proofs are in `IGBlueprint/Lib/`. The theorems of Part IV as printed are in `IGBlueprint/Lib/Printed*.lean` and
  `IGBlueprint/Lib/P6b*.lean`; the theorems of other authors in `IGBlueprint/Lib/Ext*.lean`.
- [`companion/`](companion/README.md) holds the files on the mating of trees which prove 76.2 and 76.3.

## How this was made

The Lean code was written by AI agents, using models from Anthropic (Claude) and OpenAI (GPT), in two groups directed by
the people who run the project. Every proof counted as proved is checked by the Lean kernel. The kernel does not check
that a Lean statement says what the paper says; that was compared by reading, by AI agents too.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE). Code by others and its licences are listed in [`NOTICE`](NOTICE).
