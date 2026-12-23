# Lines in the strip for block Q (igx-s4, 23 Dec). On paper; nothing compiled.
WORDS (for c3): marked separated I, p.good, s, n with 1/(n+1) < I.modulus (else FALSE: no point of the strip that far from the edge):
  ∃ F : Fld I.window → Curve, Measurable F ∧ ∀ᵐ h ∂I.gaussian p, I.lineBefore p h s (F h) ∧ ∃ w, (F h).finish = pt w ∧ w.re = I.modulus - 1/(n+1) ∧ (F h).firstTime (pt '' {z | z.re = I.modulus - 1/(n+1)}) = 1
SUPPLIER OF THE LINE: there is one; no new node. Reference = disk, ζ = exp(-modulus)/exp(z-modulus): inner edge -> unit circle, outer edge -> circle of radius exp(-modulus).
 E1 line from W: plane line (20.0, one force, every gap x) after a stop = radial line in the disk coupled with the disk field of the word (20.0 restart, 24.2, 21.1); tip -> 0 (20.1), so it reaches every collar.
 E2 line from O: the second plane ray (angle d/chi, starts at 0 = the force point) outside the stopped first ray. (Other way: word with marks at O and W, 35.2 life/tip + 21.1; then 'follows' must be moved to it.)
 E3 every x, not a.e.: run line 1 for a time eps first; the gap then has a density; each point of the strip is off that piece for eps small.
 E4 window: the two Dirichlet fields have the same inner data and are equivalent on every collar (Markov property + Cameron-Martin; x2's half-disc step, lem:windowgraph). Lean piece, not a node. Data CHECKED by hand: word w=-driver, force=-force (CircleWord.reciprocal), C = pi chi/2 - rho lam/2; CircleWord.strength = chi + r/(2 pi) is exactly the monodromy needed, both jumps match.
 Simple: the LIFT is simple (rho>=q/2-2: ae_simple_lift_of_avoid; rho<q/2-2: 23.1 boundary-force simplicity, moved to the lift by local equivalence: piece, not written).
INSIDE, all times: -2<rho<q/2-2: 28.2 first conclusion (strict, q<4 by p.good). rho>=q/2-2: N79_1Helpers.conicalHelpersAll (c1, strict). Then 27.5, 27.3 ShortHelpers (modulo Yu), N79_1RayMember (c1), N79_1RayWindow (c3).
JointLawAll for rho>=q/2-2: NOT a node, it is built: N28_2FinAtlas.exists_cast (family from 22.1) never uses rho; N28_2FinCast.Cast.joint uses rho only to fill `force`. Same lines without that field give JointLawAll for every rho.
INNER EDGE: t=0: x2's EdgeVersion member. Later contacts: 5.2 second conclusion, from a rational height with ready word (close to the contact; not written out).
MEASURABLE F: a.e. h has such a curve (E1-E4); c1's nestedness (ii) + first hit make it unique, so the coupling's kernel is a point mass and F is a function of h (standard Borel).
TESTS: rho=0: force invisible, separated, plane ordinary ray; JointLawAll as above (0>=q/2-2). -2<rho<0: contacts with inner edge and own translates; lift simple; 28.2 or helpers by the side of q/2-2. O-line weight near -2 ((r-d)/lam-2, d near r): sum with W's 2 stays > -2, life infinite, many returns, all at W/O side edge -> the 5.2 clause; no time is lost.
PIECES for the root: line_reference (E1-E3), collar_equivalent (E4), lift_simple, follows_inside, follows_edge, unique_point_mass.
CORRECTION 23 Dec 08:10Z: the reference disk is the EXTERIOR chart of the stub (psi = F_e^{-1} o logPoint), not zeta = exp(-z): only there does the radial driver continue the stub's driver (Driven). Data still match exactly: angular = H(psi) + S arg psi - chi arg psi', same C.

MERGE (interior clause of the reference line), paper, 23 Dec ~09:50Z. The step a.e. stub -> given stub CAN be done.
Reference = one disk coupling mu_x (field, line), x = force - driver in [0,2pi], transported by the chart of the stub.
Let D = a fixed countable dense set of the disk; G(x): mu_x-a.s. every interior point of the line is followed, nearby, by the local ray from a point of D.
(a) Rays move with charts: 24.3 (S24Coordinate.n24_3, strict; windows simply connected, seed at 0, so translate and rotate). CHECK: its mean m vs RayVersion (mean 0; Cameron-Martin on a small disc).
(b) So "followed" for a physical stub e with force-driver x is G_{D_e}(x), D_e = chart images of the rationals; G for one countable dense family implies G for another: short helpers 27.3 merge into the ray from each point (points fixed given the stub).
(c) Plane coupling stopped at a capacity time: conicalHelpersAll gives the property at all later points a.s.; disintegrate over the stub (null set of the plane, so no measurability of G is needed): G(x) holds for gap-law-a.e. x (N22_1StationaryAbsoluteGap: gap has the stationary law gapLaw, equivalent to Lebesgue on (0,2pi)).
(d) Given x0 arbitrary (also 0, 2pi): the gap of the radial SLE from x0 spends zero time in a Lebesgue-null set, so there are deterministic s_n -> 0 with x_{s_n} in {G} a.s. (occupation of null sets; not found in the tree; alternatively Girsanov away from {0,2pi}).
(e) Markov at s_n (field, line) in disk coordinates (as E1): the line after s_n is mu_{x_{s_n}} in the chart of e + A[0,s_n]; A is simple, so every later interior point lies off that stub; (a),(b) give the rays in the chart of e. Ray functions do not depend on the ambient window (c3 RayWindow).
rho = 0: no x, (c),(d) reduce to one value.
(a) CHECKED: c3 N79_1RayWindow.ray_window passes a ray function from (U,m) to (U',m'), any properData mean, given ExitGraph (28.3, as in c1 ray_member). So 24.3 (m=0 gives image mean -chi*a) + ray_window = covariance of RayVersion functions; use a smaller target disc inside the image (exit paths nest).
(d) REPLACED (general): y_n dense in the good gaps, tau_n = first time the gap from x0 is y_n; after tau_n the gap starts at a fixed good value; inf tau_n = 0 since the gap is not constant on [0,eps] (at 0, 2pi: zero occupation, N21_3GapOccupation). No null-set occupation needed; needs restart of (field,line) at stopping times.
FOR c1 (23 Dec ~12:15Z), disk_followed: the plan is the MERGE lines above; 28.3 / c3 RayWindow.ray_window for (a); (d) as REPLACED. Note a second instance, `fore_followed` in QLinesRoot (second line): same conclusion for the ordered word forceWord w (refForce) right left, coupling with constant refC p + p.d. Both are one calibration C = pi*chi/2 + lam/2 * sum rho_i (1 - 2 turns_i) (refC: one mark, turns 1; forceWord: marks right,2,left with turns 0,0,1, total the same rho), so prove disk_followed for an ordered word with that C if it costs nothing more.

## fore_followed: first look at absolute continuity (s4, 23 Dec ~13:10Z; paper, nothing compiled)
No restart helps: restart keeps the number of marks, the fore word has three (alpha and beta at the tip, weight 2 at w),
and c1's followed_gap gets its law from one-mark words only.
AC argument (on paper). Reference: the one-mark word with the same calibration C = pi chi/2 + lam/2 sum rho_i(1-2t_i).
Restart at a rational time s>0; run until sigma = a gap gets delta-close to a mark, or exit of a ball B off 0 and the unit circle.
 (i) path: radial Bessel Girsanov, bounded density up to sigma;
 (ii) field given the path to sigma: GFF of D\K_sigma plus m_sigma; the two m differ by a harmonic function that is 0 on
      both sides of the curve (same calibration), so cutoff * difference is in H^1_0(D\K_sigma): Cameron-Martin on B;
 (iii) "followed at t in B" reads only the path to sigma and the field on B, so a null event of the reference stays null.
 Countably many (s, B, delta) cover the times where the tip is off the earlier line (c1's t0 trick).
Missing in the tree: (ii) on a slit domain with random K (GreenGiven gives the conditional law; no Cameron-Martin for it
found) and a two-sided (i) for general words (N35_2FiniteTilt is only a lower bound near the antipode).
Found (s4, 23 Dec): (ii) exists for a fixed window: Lib/N37_4FinGrpCam cm_gau (density of the law shifted by a Green potential)
and ae_shift (null sets kept under a smooth compactly supported shift, hypothesis Gau). Still to check: conditional law given the
path as such a Gau law on D\K_sigma. For (i): Lib shift_ac_stopped (bounded predictable shift of Brownian motion) is the tool.
