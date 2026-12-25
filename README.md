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
corrected form ([*Where the print seems to need a correction*](#where-the-print-seems-to-need-a-correction)); each row
below says which part, and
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
| 1.1 *in part* | The flow line from an interior point exists, and it is unique in law together with the field, in the plane and in a proper domain; in the domain it is simple or touches itself according to κ. In a proper domain the line is followed up to its exit from a compact window | [`PrintedIV.flowLine_plane`](IGBlueprint/Lib/PrintedIVPlane.lean), [`PrintedIV.flowLine_domain`](IGBlueprint/Lib/PrintedIV1_1Domain.lean), [`PrintedIV.printed_domain`](IGBlueprint/Lib/PrintedP1Closed.lean); nodes [`n21_2`](IGBlueprint/S21Entrance.lean), [`n21_3`](IGBlueprint/S21Entrance.lean), [`n22_1`](IGBlueprint/S22.lean), [`n23_1`](IGBlueprint/S23.lean) |
| 1.2 | the path is a function of the field | [`n28_3`](IGBlueprint/S28Graph.lean) |
| 1.4 *in part* | the same as 1.1 for a field with an argument singularity, with the same limit | the three theorems of row 1.1 |
| 1.6 *in part* | The counterflow line, κ′ > 4, in the plane and in a proper domain. The two angles ±π/2: beside the tip, and in the plane along the whole outer boundary. In a proper domain the mean differs from the plane mean by a function which vanishes on the curve | [`PrintedIV.counter_plane`](IGBlueprint/Lib/PrintedIVPlane.lean), [`PrintedIV.counter_domain`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.counter_plane_angles`](IGBlueprint/Lib/PrintedP2b.lean), [`PrintedIV.counter_domain_angles`](IGBlueprint/Lib/PrintedP2b.lean), [`PrintedIV.counter_outer`](IGBlueprint/Lib/PrintedP2cLink.lean), [`PrintedIV.curve_values_of_grounded`](IGBlueprint/Lib/PrintedP2dCurve.lean) |
| 1.7 *in part* | How two flow lines meet (cross, merge or bounce, by the height difference): for starts inside the domain; for starts on the real line or inside, in ℍ; the same in a simply connected domain. For the field with a singularity in the domain, the same rule at every contact of two lines started away from it. Lines which have merged stay together. Which segments of the boundary stop a line. The field given complete lines has the flow line values on both sides. The law of the field given one stopped line, and given a stopped line and a whole second line, for starts inside (in the form described [below](#theorem-by-theorem)) | interior [`PrintedIV.interaction_interior`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.two_ray_rule`](IGBlueprint/Lib/PrintedP4K5Rule.lean); singularity [`PrintedIV.conic_off_rule_every`](IGBlueprint/Lib/PrintedP8bRule.lean); in ℍ [`PrintedIV.Assembly.flow_line_interaction_halfPlane`](IGBlueprint/Lib/PrintedIV17Holds.lean); domain [`PrintedIV.Domain.flow_line_interaction_domain`](IGBlueprint/Lib/PrintedP4Domain.lean), which takes the theorem in ℍ as its argument; staying together [`PrintedIV.merged_stay_plane`](IGBlueprint/Lib/PrintedP11Stay.lean), [`PrintedIV.Assembly.boundary_lines_no_separate_every`](IGBlueprint/Lib/PrintedIV17Holds.lean); boundary segments [`PrintedIV.wall_rule_interior`](IGBlueprint/Lib/PrintedWall.lean), [`PrintedIV.wall_rule_boundary`](IGBlueprint/Lib/PrintedWall.lean), [`n27_6`](IGBlueprint/WallArrival.lean); law [`printed_flowLine_stop`](IGBlueprint/Lib/PrintedP5Law.lean), [`printed_flowLines_pair`](IGBlueprint/Lib/PrintedP5Law.lean), for two interior lines of the field without a singularity in a proper domain [`PrintedIV.interior_law_domain`](IGBlueprint/Lib/PrintedP8fLaw.lean) with [`PrintedIV.pairLawStmt_holds`](IGBlueprint/Lib/PrintedP5LawWords.lean) |
| 1.8 *in part* | Several flow lines from interior points, stopped one after another: the field off them, the boundary values, going on after a stop, and the continuation from a free tip. Complete lines: the values on both sides; in the plane, for α = β = 0, the field given the paths alone is one Gaussian field. Starts on the boundary: **reduced to** one named statement | [`PrintedIV.commutationInterior`](IGBlueprint/Lib/PrintedP4Theorem18.lean), [`PrintedIV.commutation_interior`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.free_tip_print`](IGBlueprint/Lib/PrintedIV1_8Tip.lean), [`PrintedIV.complete_lines`](IGBlueprint/Lib/PrintedP7.lean), [`PrintedIV.complete_lines_outer`](IGBlueprint/Lib/PrintedP7Outer.lean), [`PrintedIV.complete_lines_paths`](IGBlueprint/Lib/PrintedP7Paths.lean), [`n31_2`](IGBlueprint/S31Nets.lean); reduced [`PrintedIV.theorem_1_8_of`](IGBlueprint/Lib/PrintedP4Theorem18.lean) |
| 1.9 *in part* | Two flow lines cross at most once: starts inside, or on the real line with an angle gap below π, in ℍ and in a simply connected domain. For the field with a singularity: the bound on the number of crossings for starts inside; at most one crossing when the singularity is on the real line, in ℍ only | [`PrintedIV.crossing_interior`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.theorem_1_9`](IGBlueprint/Lib/PrintedIV19.lean), [`PrintedIV.Domain.theorem_1_9_domain`](IGBlueprint/Lib/PrintedIV19Domain.lean) (takes the statement in ℍ as its argument); singularity [`PrintedIV.crossing_cone`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.crossing_cone_apex`](IGBlueprint/Lib/PrintedP11Apex.lean), [`PrintedIV.theorem_1_9_apex_boundary`](IGBlueprint/Lib/PrintedIV19ConeApexClosed.lean), [`PrintedIV.conic_no_cross_back`](IGBlueprint/Lib/PrintedP8bBack.lean) |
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

"Reduced to" means: there is a complete Lean proof from a named statement, and that statement is not proved here. Such a row is open work, not an end state: the goal is that nothing is assumed beyond Mathlib. All
other points have no complete proof here.

- **1.1, 1.4.** The line in a proper domain up to the first hit of the boundary.
- **1.6.** In a proper domain, the law of the field given the line after its exit from a compact window. The values on
  the boundaries of the components which the line has cut off. One coupling which serves all windows of a domain at once.
- **1.7**
  - Contacts on the boundary itself; two lines from the boundary with an angle gap of π or more; a line from the
    boundary up to the continuation threshold itself.
  - Contacts at a point where one of the lines touches itself at that time (possible for κ > 8/3).
  - The law of the field given a line up to a stopping time and a second line. It is proved, in the form described
    [below](#theorem-by-theorem), when the second line is given completely. For two interior lines of the field without a
    singularity in the whole plane, the form with one Gaussian once the lines have met is reduced to the statement
    `PlaneModPLawStmt` ([`PrintedP8fLaw`](IGBlueprint/Lib/PrintedP8fLaw.lean)), which is open. For a boundary segment in
    place of the second line the law is open.
  - Two lines of the field with a singularity, both started away from it: the rule is proved at every single contact
    ([`PrintedIV.conic_off_rule_every`](IGBlueprint/Lib/PrintedP8bRule.lean)). Open is what follows later: that lines which have
    met with a height difference in (0, πχ] do not cross afterwards (`OffContactStays` and `OffContactStaysNonneg` in
    [`PrintedP8bStay`](IGBlueprint/Lib/PrintedP8bStay.lean)).
  - Two lines started at the same interior point.
  - A line of the field with a singularity in the domain, started on the boundary.
- **1.8.** That the continuation of a stopped line is, as one curve up to its next hit, the flow line of the
  conditional field; proved is this near the tip, and piece by piece along flow lines from a dense set of points. Not
  covered near the tip: a tip which lies on another line and also on the past of its own line. Lines started on the
  boundary: reduced to `UnionMeanKnown` ([`PrintedP4Parts`](IGBlueprint/Lib/PrintedP4Parts.lean)), which says that the
  stopped lines determine the mean of the field given them. (The theorem `PrintedIV.theorem_1_8_of` has three more
  premises; they are proved, as `union_values_many`, `union_follows_ray_many` and `union_follows_line_many_of`.)
  Several lines with starts on the boundary, stopped on their whole length. In a proper domain, complete lines given
  the paths alone. Stops in any order: proved is the case of lines stopped one after another. That the mean of the
  field given the lines has no harmonic part beyond its boundary values.
- **1.9.** Two lines from the boundary with an angle gap of π or more. The field with a singularity inside the domain and
  a line started on the boundary.
- **1.10, κ = 2.** The domains and boundary values which are not in the list below.
- **4.1, 4.6.** That the two sides are flow lines after the first hit of the boundary.
- **Domains.** Nothing is stated for starts on the boundary of a domain which is not simply connected, or for boundary
  data which are not piecewise constant there.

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

Of the nodes proved, 69.2, 69.3, 69.4 and 70.1 are statements on an event (`lowerFirstGenuine`). That it has positive
probability is not proved here yet.

## Where the Lean form differs from the print

### Where the print seems to need a correction

- **1.6 and 1.8, the law of the field given lines stopped inside a proper domain.** The print says that it is a Gaussian
  free field. But a stopped line does not tell which multiple of 2πχ its boundary values carry. The field is Gaussian
  given the lines and whole numbers (numbers of windings), and a mixture over these numbers given the lines alone, as
  the print itself says in Theorem 1.1 with its random harmonic function. *Proved in Lean, in the disk:* for one flow
  line stopped inside, the mixture is a real one (`n26_4` in [`S26Counterexample`](IGBlueprint/S26Counterexample.lean));
  for κ′ = 6, α = −2χ, β = 0, a pairing of the field is not normal given the counterflow line of 1.6 (`n26_5`, same
  file). Our theorems state the mixture (`counter_domain`, `commutationInterior`). In the whole plane the field is known
  only up to that multiple, and there the printed law given the lines is proved: for 1.6 `counter_plane`, with
  uniqueness narrowed as for 1.1 and 1.4; for 1.8 with lines drawn completely `complete_lines_paths`, for the plain
  field (α = β = 0) and on the event that some line is not empty.
  - *In 1.7 the printed sentence is right* for the field without a singularity, in a simply connected proper domain, and in
    the plane up to a multiple of 2πχ. There the second line is given completely and the first line has met it, and the two
    lines determine both numbers. This is *on paper only* (two AI readers); it is not proved in Lean yet. For other domains
    we claim nothing.
- **1.7 (i), the field with a singularity, α < 0, both lines started away from the singular point.** The print says that
  the lines do not cross back. Each turn of one line around that point, relative to the other line, changes the height
  difference by 2πα, so meetings with different numbers of turns can allow crossings in both directions. *By reading only:*
  two AI readers agree; there is no Lean proof that the printed clause fails, and no person has checked it. Proved instead:
  all crossings with the same number of turns have one direction
  ([`PrintedIV.conic_off_one_side`](IGBlueprint/Lib/PrintedP8bOff.lean)). For α ≥ 0 all crossings have one direction
  ([`PrintedIV.conic_off_one_side_of_nonneg`](IGBlueprint/Lib/PrintedP8bTwo.lean)), and for every α this holds when one of the lines
  starts at the singular point ([`Lib.N29_12Fin.conic_one_side`](IGBlueprint/Lib/PrintedP8bBack.lean)).
- **1.7, last sentence.** There η₂ is replaced by a boundary segment, and the print says that η₂ ends on hitting the
  boundary. It is η₁ that ends; this is proved (`wall_rule_boundary`, `wall_range_interior`, `wall_rule_interior` in
  [`PrintedWall`](IGBlueprint/Lib/PrintedWall.lean)). That the print means η₁ is *by reading only.*
- **Slips, without a change of content.** 1.7 writes the law on ℂ ∖ (…) where the setup has a domain D. The remark after 1.7
  exchanges two words: by the theorem, angle gaps in (−π, 0) mean crossing and gaps in (0, θ_c) mean bouncing. In 1.8 the
  numbers ξ_j are taken from {1, …, N}; they number the lines, so we read {1, …, n}.

### What the print does not define

- **1.7 and 1.8, a line started on the boundary.** The print lets the lines start anywhere in the closure of a domain
  D ⊆ ℂ. We found no definition of a line from the boundary when D is not simply connected: Part I (Section 1, after
  Theorem 1.1) defines it in ℍ and, by a conformal map, for "a simply connected domain homeomorphic to the disk", with
  piecewise constant boundary data. For other data Part I (Section 3, after Proposition 3.4) says only this: the data must
  be piecewise constant near the start, and the line "will only be defined up until it hits a
  boundary segment which does not have piecewise constant boundary data". Our theorems have boundary starts in ℍ and in
  simply connected domains, with piecewise constant data. This last case is open work. *By reading only.*

### Theorem by theorem

**Imaginary Geometry II**

- **1.4.** The conclusion is SLE_κ(ρ) with κ ≥ 0; κ = 0 is the hyperbolic geodesic (`n1_2`).
- **1.5.** "Conditioned not to hit the boundary" is given a precise meaning.

**Imaginary Geometry III**

- **1.2.** Stated for ρ₁, ρ₂ ≥ κ′/2 − 4, the bound given in the sentence before the theorem (see `n16_2`).

**Imaginary Geometry IV**

- **Several theorems**
  - *Starts on the boundary.* Stated in ℍ and, through a conformal map, in simply connected domains with piecewise constant
    boundary data. Two lines from the boundary have an angle gap below π. The case of 1.9 with
    the singularity on the boundary is stated in ℍ only.
  - *Stopping times in a proper domain.* The paths are described up to their exits from compact sets. A limit point on the
    boundary is not part of the statement.
- **1.1, 1.4.** Uniqueness is among couplings in which the path is a capacity-parametrized trace with coherent marks, and
  stopping and conditioning are with respect to the path together with its side mark. In a proper domain it is uniqueness
  up to the exit from one window; the couplings of different windows are not said to fit together. The start is the
  point 0; other starts follow by translation, which is not part of the statement.
- **1.6**
  - The angles are read in the chart of the exterior of the curve, not at points of the curve. The conditioning is on the
    stopped path together with its mark.
  - In the whole plane, with the field known up to its multiple, the printed law holds
    ([`PrintedIV.counter_plane`](IGBlueprint/Lib/PrintedIVPlane.lean)), with uniqueness narrowed as for 1.1 and 1.4; in
    a proper domain the law of the field given the line is proved only up to the exit of the line from a compact window,
    and there the field is Gaussian given the line together with the multiple which it carries, not given the line alone
    ([`PrintedIV.counter_domain`](IGBlueprint/Lib/PrintedP11.lean)).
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
  - The height difference is defined from the windings of the two lines, not as the jump of the conditional field.
  - (iii), "bounces off at time τ₁ but does not cross", is read at the time of the hit. This is a reading, not a correction.
    For all later times it is in doubt for κ > 2: after a height difference between πχ and 2πχ, a meeting with one winding less has a
    difference below 0, which is a crossing. *By reading only.*
  - The rule holds at common points at which each line is a simple arc for a short time. Points at which a line touches
    itself at that time (possible for κ > 8/3) are left out.
  - In ℍ the line from the real line stops before the continuation threshold, and the contacts are in ℍ, not on its
    boundary.
  - For two lines from the real line with an angle gap of exactly π, a contact on the real line can have height difference
    −πχ, the excluded end of the printed range: with zero boundary data and angles π/2 and −π/2 the right line first meets
    the left one at a real point, from its right side. *By reading only.* The print makes this exception itself (Part IV,
    Section 2.3): the one line "cannot hit the right side of" the other "except in ∂ℍ".
- **1.8.** The continuation of a line is stated as a germ at its tip together with local agreement with flow lines from
  rational points, not as one identity of curves up to the next hit. For lines from interior points stopped one after
  another, the law of the field given the lines is a mixture over numbers of windings and not one Gaussian field
  ([`PrintedIV.commutationInterior`](IGBlueprint/Lib/PrintedP4Theorem18.lean)); for lines drawn completely in the plane,
  for the plain field (α = β = 0) and on the event that some line is not empty, the field given the paths alone is one
  Gaussian field ([`PrintedIV.complete_lines_paths`](IGBlueprint/Lib/PrintedP7Paths.lean)); and starts on the boundary
  are still reduced to one named statement.
- **1.9.** A crossing is a change of side at one time; passing through a shared stretch is not counted. With the
  singularity on the real line β is 0.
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
  the domain.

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
- No theorem of the tables rests on a theorem from the literature without a Lean proof. The exception is what is marked
  **reduced to**: there the open statement is a visible hypothesis of the Lean theorem, so
  `#print axioms` does not show it.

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
axiom or a `sorry`. It compiles nothing. A build of the library from source on GitHub's
machines, in several jobs one after another because one job may run six hours only, is under way; it gets its badge when it
has passed. No comparator run has been made for this repository yet.

343 files in `IGBlueprint/Lib` are imported by nothing that `IGBlueprint.lean` imports, so `lake build` does not compile
them. No node and no theorem named in this README is in one of them or uses one.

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
