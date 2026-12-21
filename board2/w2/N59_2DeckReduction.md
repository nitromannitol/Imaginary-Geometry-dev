# 59.2 exact-root reduction

Current proved increments 5e9c1c5 through 09d127d; no frozen edits. The actual
root remains unfilled. This note records the intended remaining proof
identities using the actual RealReadings and S59Deck definitions.

## Deck clause before the first landing

Write (T_n=mathrm{coverShift}(n)), (A_n=A.map(T_n)), (P=mathrm{coverOut}(u)).
For an original simple stem whose open trace is in H, the simple arc
filling result YuanCharacterisation.fillH_image_eq identifies the
exterior as H minus its finite initial slit. Since T_n fixes pt 0 and
preserves H bijectively, the corresponding exteriors are related by T_n.
Use the finite-history hydro selection and normalized derivative
argument as opposed to HalfPath.valid (the latter requires an infinite
future continuation, not available for a stopped stem).

Let f and f_n be the selected inverse hydro charts and g,g_n their
mapping-out inverses. On H the transition M=g_n ∘ T_n ∘ f is a holomorphic
bijection H→H, hence exactly CA.realMobius a b c d with positive
determinant. Its sphere extension is built from translations, dilation
and exchange. Interior equality f_n ∘ M = T_n ∘ f extends to the closed
half-plane by continuous boundary extensions. The original fresh
driver x is the unique preimage of A.finish. Since M is a homeomorphism
of the compactified boundary, the selected fresh driver of A_n is
M(x), finite because T_n(A.finish) is interior and f_n(pole)=pole.
This transfers the freshChart witness, including the uniqueness
condition.

The coordinate equality on H is P ∘ T_n = P. If a_f and a_fn are the
normalized real inverse hydro arguments, the exact logarithmic identity
is

  a_fn(M(z)) + arg-lift(M'(z)) = a_f(z) + arg-lift(T_n'(f(z))),
  coverArgument(T_n(v)) + arg-lift(T_n'(v)) = coverArgument(v) + 2πn.

The second is already strict in N59_2DeckArgument. Determine the
branch of the first by the untouched real interval from 0 toward
the real pole q=1/(2πn) (if n=0 use the identity); T_n maps that
interval to the untouched real ray on the same side. The inverse
hydro arguments there tend to zero by the mapping-out reflection and
normalization at infinity. The derivative lift of T_n there is zero
because its real denominator is positive. Consequently M's derivative
argument has literal limit 0 on that interval. Its real pole lies on
that untouched ray, outside the two adjacent bank intervals at the
fresh driver. The same real lift has limit 0 on both banks by
connectedness of the real interval avoiding the pole.

Transport the literal read by the analytic transition M in a small
half-disk and its inverse. The new cover-field correction changes by
−χ(k)2πn = −n period k. The arbitrary-test transport must control
the frozen H³ norm, not only smooth fixed profiles. Existing
N28_3MobiusRescaled gives smooth extension through scale zero away
from poles; W2's N59_2SobolevFourier and CompositionBound provide
the third-order estimates. The inverse-chart rescaled test is
rescaleTest of the actual pullAdd Jacobian push; its support lies
in a single compact subset of H, its normalization and mass are
exact, and the phase correction with continuous zero real limit
vanishes under the uniformly bounded L¹ test family.

The same deck theorem applied to A_n and T_(m−n), with the actual
curve-map composition, yields the shifted read at A_m. Two calibrated
indices then give identical literal heights on both banks. Reading
uniqueness on nested half-disks forces (m−n) period k = 0; flowing
k makes χ(k)>0 and hence m=n.

The firstLandingDirection branch reduces to crosscut_direction_actual
for each crosscut prefix with the same start 0; the exact proof segment
is on N59_2FirstLandingProof.lean and the chart theorem is strict.

## Joined-word clause

For the common incoming passage at the fresh joint, A and B have simple
isolated terminal tails in the physical local neighborhoods, and
continuations Y and T respectively reach pole without intersecting
their histories except at the tip. Use compact arc straightening
N30_1ArcSphereChart and the vertically perturbed compact continuation
argument: every sufficiently short interior subarc of the incoming
collar incident to the outgoing continuation lies in the unbounded
component. Near the endpoint of an isolated simple slit the local
complement is connected. Compactification fiber connectedness plus
analytic non-collapse of real intervals gives a unique tip preimage
for the selected inverse hydro chart. At interior points of the
terminal tail, the two straightened incident sides give at most two
boundary accesses; on each restricted side use the same compact
fiber argument. This supplies finite fibers and the local
chart-extension argument (N30_1HalfDiskLift is relevant).
The comparison g_B ∘ P ∘ f_A then extends across the real tip
driver as a nonvanishing holomorphic real chart; its real derivative
is positive.

Use a thin conformally parametrized corridor along the continuation
from the tip to the positive opening near pole. Injectivity of P in a
neighborhood of each compact part follows from its local conformality
and injectivity on the continuation (T.Simple); the compact-neighborhood
injectivity argument is in N59_2CompactInjection. The continuation
avoids the seed pt(-u^-1) and the tip preimages of pole except its final
endpoint. Interior detours around real contacts are taken in the
outgoing component; the same side in physical space is preserved
because P has positive real derivative at each real contact away
from the poles. With the lift normalized at the positive opening,
the conformal corridor comparison must establish a literal zero
argument at the fresh tip, by n4_2 and the correct outgoing-side
identification (not merely equality modulo 2π). The global outward
coverArgument tends to zero at its positive end; narrow analytic
proof drafted N59_2CoverInfinity. Then the actual coordinate field
composition and the arbitrary-test chart transfer give exactly
B.trueRead's flank heights on A's two banks, as required.

The joined-word corridor construction and its real-lift calibration
are the remaining geometric proof obligations; they have not yet been
formally verified. The current queue congestion is technical and no
counterexample or mathematical inconsistency has been found.

13:55 EST continuation plan (pending actual source checks). With the genuine common incoming suffixes matched by the canonical clocks (IncomingClock), local_trace_agreement_of_suffix eliminates compact old prefix pieces on both sides. ExposedSlit gives an ambient terminal flat slit; joint continuation approach then selects both unbounded exteriors by CommonSlitExterior. LocalComparison constructs the actual reflected comparison G = g_B ∘ coverOut ∘ f_A at the real fresh drivers. ReflectedInverse shrinks and constructs its actual reflected inverse, with positive real derivative and side-preserving intervals. General arbitrary-profile H³ transport is reduced to ReflectedBoundaryTransport and ReadReflectedTransition, using the exact pushed physical Jacobian, compact rescaled profile supports, reflected horizontal derivative bounds, and uniform determinant lower bound. None is proof credit before actual compilation and exact imported standard-only checks.

For the remaining literal calibration, take an injective sphere neighborhood of the full simple continuation Y (CoverNeighborhood), excluding the seed. On the common unbounded-exterior corridor use the actual chart G0 = g_B ∘ P ∘ f_A; its derivative argument is the difference of the actual composed source and target inverse hydro lifts. A local reflected collar at the fresh driver gives a common real limit (LocalBoundaryTurn). At a sufficiently large positive free physical real anchor, use compact finite hull bounds, hydro map-out normalization and the literal cover argument's infinity limit; CoverFarReal supplies the positive cover slope and boundary image. Choose the anchor sufficiently far so both original real coordinates and their comparison driver coordinates lie past their respective tips. InteriorConnectedCorridor already transports a compact Y segment into the open common exterior while preserving its interior ends. Connect its far end inside the exterior far half-annulus to a positive real collar. In the connected source chart domain construct a simple crosscut with those two real endpoints (a shortest finite polygonal chain through the open connected region, shortcut at nonadjacent edge intersections and adjacent overlapping collinear edges; endpoints via their full half-disk collars). CrosscutCalibration applies actual n4_2 with literal far endpoint limit zero and same endpoint order. This forces the real tip limit to zero and feeds ReadReflectedTransition, giving the final joined-word literal calibration. The actual corridor geometry, finite far anchor and simple crosscut remain to be formalized; no mathematical inconsistency identified.

14:12 EST improvement to crosscut construction: avoid the generic polygonal loop-erasure theorem. Choose an interior start point on Y sufficiently close to its tip so its A-map-out coordinate is in the full reflected source collar and its physical cover image is in B's exterior. Choose a finite Y endpoint beyond the far radius, even if that endpoint is real. A compact intervening Y segment (simple) lies in an open neighborhood avoiding both histories and inside the cover-injective neighborhood. Translate the entire finite segment by a sufficiently small fixed positive imaginary height, retaining its initial point in the selected joint exterior collar and its final point beyond the far radius; TranslatedContinuation gives this elementary tube step. Both exterior memberships of the translated segment then follow by connected_subset_exterior from its first point. Its image under actual A map-out is a simple interior arc. Join a straight real-driver-to-start segment within the source near-tip collar, and a far connector comprising a vertical rise from the far source endpoint, a horizontal segment at a height above the far radius, and a vertical descent to a sufficiently large positive free real anchor; all are outside the far ball, with the initial small collar disjoint from the far connector. CrosscutTrim (draft) trims the middle simple arc at its last contact with initial and first subsequent contact with final, then joins the three simple pieces, giving exactly a simple crosscut inside the source comparison domain. SimpleJoin (draft) provides exact simple join and union trace. This avoids needing any general arcwise-connectedness or polygonal-loop-erasure theorem. Actual implementation and verification still pending.
