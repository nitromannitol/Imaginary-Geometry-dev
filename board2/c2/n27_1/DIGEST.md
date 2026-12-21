# 27.1 digest for lead (igc-c2, board only). Started 2026-12-21T09:13Z; header refreshed 2026-12-21T13:49Z

**Compile state (supersedes the original header).** All 54 drafts under drafts/ compile together as the combined probe
probes/C_N27_1.lean (mkcombined.py; 96 built external imports, none with S27Arrival in its closure).
- Last clean ticket: **b70**, lean log /mnt/bigfiles/lean-coord-suna/teams/.lq/logs/1221-134445-679759-lean.log, C sha256 a99d2cc6.
  - 0 errors.
  - 447 of 447 `#print axioms` lines present: 445 are [propext, Classical.choice, Quot.sound]; 2 (chain_zero, chain_succ) use no axioms; 0 sorryAx.
  - The frozen-side statement harness H_N27_1 (d1399719) is rc 0.
- These are compiler-checked board drafts, not tree source. The root patch (ROOT-PATCH.md) waits on the open interfaces
  listed at the end of this file. The root keeps no premise beyond the five originals.

## Root shape
`n27_1_of (h22 … h26) k hk : Goal k` (ROOT-PATCH.md). The body patch replaces only `sorry`. The root has no premise
beyond the five originals: every interface below is an intermediate lemma.
Current top reduction (drafted): Assembly.n27_1_of_eventLower : (small symmetric WallTrial) → EventLower k → Goal k.

## Part B (ShrinkingTrials): reduced to one analytic estimate
Chain (all drafted):
ShrinkingTrials ⇐ BallTrials ⇐ TrialBound ⇐ **EventLower** (Bridge). The proved pieces of the chain are:
- fibre BC II;
- canonical goodSet, with its measurability;
- the Lévy 0–1 step (Lib N20_1Z);
- the AEMeasurable trial identity;
- the H0 indicator trick;
- the Markov kernel taken from OrdinaryFamily (exists_markov_of_independentOver).

EventLower asks the provider for:
- S-c: Borel success sub-events A n, with realized success ⇒ trial. Lib cannot measure trial itself; A n := {decoded prefix ∈ B_n}
  through Part A's decoder, so S-c shares Part A's decoder-to-event interface (I-e);
- S-d: labels jf. Drafted end to end: Record.exists_factor_of_recovers + safeLabels, with History.historyReadW as h′ (whole-plane index shift included). Ray continuity a.s. comes from the exit laws (ae_planeCont_of_exitLaws + N22_1.exit_continuous);
- a Borel receiver set H0. RESOLVED in design: H0 := {r | eventually c ≤ unconditioned cap probability} (Freeze.measurableSet_eventually_le, eventually_half_mul_le_measure_H0). γ0 ∈ H0 under the trial hypotheses is then the pointwise cap bound, with no analytic-set measurability needed;
- a filtration ℱ: σ(receiver) ⊔ finitely many compact-smooth energy coordinates (paper);
- **(L1′_H0)**: c·P(S∩H0) ≤ P(S∩H0∩trial_m), eventually in m, for S ∈ ℱ n.
  - Abstract chain drafted (Freeze): independence + w-dependent section bounds ⇒ eventual c/2 bound.
  - TV step drafted (CapTV): eventually_half_le_of_tv / eventually_ofReal_half_le_of_tv / eventually_half_le_of_shift
    (Lib tv_shift_zb + N25_2.le_tv). Plugs into Freeze's hc.
  - Open: the cap section bound's concrete inputs, namely (a) the cap kernel = model + shift with energy → 0, and (b) unit-scale model positivity. That is Part A positivity moved to cap m by the H24 local kernel, with TV cost
    √(exp(O(y_m²))−1) from Lib tv_shift_zb, after the paper's radius 3–4 cutoff. The independence comes from ig GFF
    indepFun_zbExt_sub.

Correction posted 08:31Z: (L1′) without the H0 restriction was false. I have found no MATH QUESTION.

## Part A (WallTrial)
- I-a: automatic (fieldRoute; Given via condDistrib on (field, prefix)).
- I-b: all pieces exist (greenGiven_condDistrib_full, grounded_represents_harmonic, ambient_restrict_gffLaw,
  Mathlib condDistrib_map, zbAdmissible_of_disjoint_ball). b1 and the assembly at the exit stop (Slice) are drafted.
- I-c: corridor geometry. The 6.4 field/corridor modules cannot be imported by N27_1, because they reach S27Arrival through other
  owners' helpers. Two routes:
  - N6_4FieldObs → N6_4FieldPull → N14_1Pair → N15_6 → N37_3Stage/G1/Opening/CapPath → … → S29Lifts → S28Graph → S28Returns → S27Arrival;
  - N6_4FieldCorr → N14_1LiftAgreement (only for the small lift_comp_on) → … → S27Arrival.
  A split of my own files alone does not help, and I will not copy. I-c must therefore be built from S27-free Lib pieces,
  or the lead could ask the owners to move small lemmas (e.g. N14_1.lift_comp_on) into S27-free modules.
  STRUCTURAL NOTE for the lead (not math). S27-free building blocks exist (N5_4ActualCorridor.actual_crosscut_corridor,
  N5_4CorridorChart.exists_ordered_jordan_chart, N5_4CorridorLaw, N4_1CorrA, N15_4StoppedGeometry). The route is in DESIGN.
  Checked: there is no import cycle for b64. S27Arrival's closure does not contain S06.
  Progress (S27-free): drafts/N27_1Escape + N27_1CorridorFit. fits_of_halfPlane takes outer = hWin, f : H → the paper's
  Jordan corridor D ⊆ V (V is doubly connected, so f is not onto V), the Lift from Lib N4_6LaunchLift, and obs from
  actual_crosscut_corridor (obs_of_crosscut, both endpoints interior contacts). Escape comes from boundary limits outside V.
  Chain now drafted: actual_crosscut_corridor → exists_ordered_jordan_chart + exists_inverse_chart (Lib) → fits_of_conformal
  + obs_of_crosscut + tendsto_localCoord_of_continuousWithinAt.
  Residue of I-c: (i) collar boundary values q ∉ V (D's collar arcs lie on ∂V); (ii) placing D in the slit window, i.e.
  normalising at the interior arc tip p (paper Lemma ordinarygeometry); (iii) `matched`. Word.mean is an epsilon bounded
  harmonic extension, and Lib has boundary-limit lemmas for it only in 6.4-specific form (N6_4FieldGap).
- I-d: decoders drafted; (d1) is mapped to Lib readers.
- I-f: SOURCE FOUND, the frozen, proved n5_4 (S27-free): chordal positivity of ConfinedLanding with OpenReading. Its axiom audit
  (probes/P_n5_4.lean) runs in the next ticket.
- I-e (2026-12-21T09:32Z update): split into e1–e4.
  - e1 (range ⊆ B(0,2)) is drafted in N27_1Range: a Borel prefix event plus rangeAt_subset_ball.
  - e4: arithmetic half drafted in N27_1WallGap. wallGap k x (e.sign·λ) e 0 ⇔ terminalIndex x (e.select 0 1), since
    Passage.ray has offset 0 and period k > 0.
  - e3 (2026-12-21T09:46Z) is DRAFTED down to fresh and the decoded event (N27_1Lands). lands_of_regular: Ray.consistent along the
    exhauster + every stopped coordinate PrefixRegular + fresh at s + decoded trace shrinkage
    (trace(geometry j) \ trace(geometry i) ⊆ ε-ball, endTime i > s) ⇒ Ray.lands. Consistency and PrefixRegular hold a.s.
    (ae_prefixRegular_of_exitLaws). All consistency facts (agreement, monotone end times) are proved from Ray.consistent
    alone.
  - e4 index: Law.exists_index_decoder (premise 26.1 clause 2). On the divergent event the exit indices are a measurable
    function of Ray.code, so the decoded event can carry the index.
  - e2 (fresh) and the terminal-index limit remain. Both come from the cap-cover decoding: chordal segments are simple,
    stay in the corridor away from the past, and land with the reading s(λ−P).
  - Assembly.mem_wallSet_of: e1 + e2 + e3 + e4 (terminal-index form) ⇒ wallSet.
  - Route.wallTrial_of_fieldRoute_ae: hsub only needs to hold a.e. (Lib N2_9.positive_mono_ae).
- RAY-SIDE DECODER (2026-12-21T09:32Z). ProperGraph/ExitGraph need PlaneGraph, which comes from n24_5 with a Ranks order and is not
  among the allowed premises. So they are not used. The source is InteriorTests (first conjunct of n25_6), clause 2.
  - Conditionally on the absolute prefix at an exitStop, Opening.tested holds for the continuation cut at the inner cap
    edge. This gives Equivalent to the identity-launch chordal experiment and one measurable G that decodes the actual
    continuation, the model segment and every matching valid launch (Launch.agreement).
  - Drafted in N27_1Tested: pos_of_tested (with Lib N15_4.experiment_hit_measure: chordal confined hit > 0 ⇒ actual > 0),
    confinedLanding_mem_hitSet and pos_hitSet_of_positive (from n5_4), tested_decoder.
  - Caps lie in compact exit windows, so landing on ∂hWin comes from the countable cap cover (the lead's plan). Remaining:
    the cap family and its measurable choice from the prefix; matchesOn for the corridor launch on each cap; fixing G
    through the lead's kernel-uniqueness route.
- Part B cap input (a): constant absorption drafted (CapTV.restrictDist_regular_congr, exists_const_shift via
  N25_2.exists_cutoff).

## Update 2026-12-21T10:12Z (outage period; all board-only, uncompiled until b65)
Counts: 30 drafts, 188 `#print axioms` lines, 58 built S27-free external imports.

**Resolved since 09:13Z**
- Fixing G (lead 07:24Z kernel route), done in a simpler form:
  - Tested.decoder_eq_of_tested: any fixed measurable D with the identity-launch graph property recovers the actual continuation under every tested law (G = D on the model experiment, then J' ≪ experiment).
  - CapDecoders.exists_cap_decoders: such D_i exist, one per ready word, from proven 4.1 (Lib N4_1.agreement_graph_L3).
  - CapDecoders.chordal_decoder_eq: the same D decodes every valid launch matching the identity launch (N4_1.agreement_common + experiment_equiv_actual_record). The chordal side needs proven 4.1 only.
- Ray-side step:
  - Tested.ae_decoder_of_conditional / _ae: fiberwise decoder identities integrate along Conditional (Lib N1_1.ae_of_conditional; the _ae version via N1_1.map_pair_eq_compProd + Measure.ae_ae_of_ae_compProd).
  - RayStep.ray_cap_step / _ae / _family: at a cap stop of exitJoint, D_ι(cap field) = actual continuation a.s. on the admissible set (H22 + H25 clause 1).
- Step decoders as functions of the corridor field:
  - CapChart.cap_field_factor: a ray cap field is a pullAdd of coordField (Lib N4_6FieldCompose.pullAdd_comp).
  - CapChart.pullAdd_restrict_input and chordal_step: chordal cap fields read only restrictField C.obs.
  - CapChart.measurable_capStep: a countable cap family with a measurable index is a measurable Φ.
- I-c(iii) matched:
  - CorridorFit.matched_of_limits (Word.mean boundary values via Lib N4_1.mean_spec').
  - CorridorFit.contact_turn (lift → n·2π on contact intervals via my S27-free N6_4Reflect/N6_4Turn).
  - WallGap.wall_reading_mem / lam_one_add_wall: the wall corridor word reads k − 4 ∈ (crit k, avoid k), exactly n5_4's OpenReading window for flowing k; λ(1 + (k − 4)) = λ − period k.
- Root harness: Harness.lean (ROOT-PATCH premise lambdas have types H22…H26; Goal k = verbatim n27_1 conclusion) and probes/H_N27_1.lean (verbatim text against S27Arrival's n27_1).

**Precise technical interface (not a mathematical gap)**: hφ, the a.e.-measurability of the InteriorTests reading fromExit.
- Design: countably-valued cap stops, so that only fixed-time measurability is needed.
- Field part at fixed s: Lib N29_2ExteriorCorrection.exists_measurable_exteriorCorrection_from_trace + N29_2.measurable_pullAdd_chartFamily (pattern N29_2OpeningField.measurable_exterior_pullback).
- Curve part: Lib measurable_inward_of_cont + N20_1T.exists_measurable_tip. W1's reserved, unverified board drafts N25_6CurveRead.aemeasurable_toEdge(_of_escape) would be used by provenance after verification.

**Still open for Part A**
- (G1) Cap geometry: the countable opening family O_i, a fixed nest N and a measurable index ι from the stop data; admissibility (lifted word, usable, unforced, MapsTo into V); the matching corridor launch B_i with chart = C.f ∘ (cap map); matchesOn.
- (G2) Chaining over successive cap stops (τ_n, V_n): the exit laws of V_n vs the maximal law (Maximal's exit marginals) to obtain h1s for positive_of_corridor.
- (G3) e2 (fresh) and the terminal-index limit, read off the decoded chordal segments (simple a.s. by n23_1 clause 3; landing with the reading λ − P).
- I-c residue (i) collar boundary values and (ii) arc-tip normalisation.

**Still open for Part B**: inputs (a)/(b) of the cap section bound (unchanged).

No MATH QUESTION.

## Next on return of b64
1. 6.4 critical path: parse, fix or commit, gates, push, READY.
2. Add C_N27_1.lean as a probe in the same combined ticket, if a 6.4 ticket is needed, or else as a separate ticket
   after READY.

## Update 2026-12-21T10:52Z (outage period; board only, first compile in b65)
Counts: 33 drafts, 207 probe lines, 72 built S27-free imports.

**Part A: the cap-chain design is complete; no MATH QUESTION.**
- The step identity (G2-id) holds by computation from the frozen definitions. strength(lifted word) = Seed.a, so InteriorTests' read (windowTerm − chartTerm ∘ F) is the pure flow-line coordinate change of the total field (regular field + seed singularity −A·arg − b·log|·|) up to 2πχℤ. The chordal 4.6 restart read is also a pure coordinate change, so one measurable step decoder Φ serves both sides. Details: DESIGN, "(G2-id) RESOLVED".
- Chain state = plane prefix curve. The step chart is the radial exterior chart of the prefix hull (new HullRead: radial capacity uniqueness via the Schwarz lemma, plus a Borel chart read from the hull and from the prefix curve). A rigid DiskWindow opening from a countable family, through C.f⁻¹, gives E_c.
- Chordal steps: new ChordalStep: one restart graph per rational flared nest, from the proved n4_1 + 4.6 (RestartInt). Route.positive_of_corridor_coupled runs the chordal chain under coupled k w.
- Ray steps: RayStep.ray_cap_step_maximal (InteriorTests under the maximal law).
- Measurable Φ: new CapStep (joinC, rawImage, chart-family pullAdd, countable cap choice).
- Premise reduction: the corridor comparison now comes from the proved n4_1 clause 2 (identical to n25_6 clause 2), so Route no longer takes H25.
- Remaining formalisation (technical, each with Lib precedent):
  - the (G2-id) identity in Lean (branch bookkeeping via extLog/sameBranch continuity and connectedness);
  - readouts from the prefix: o.a's lifted angles (tip via c.finish, winding as an integer-turn index) and chartTerm (extLog/jCoord of the hull chart);
  - admissible sets and the measurable cap/opening choice (IndexedCover pattern);
  - PrefixStops for the cap stops;
  - the slice field must be the total field (mean m + g) with the corridor matched to m + g.
- G3 (e2 fresh, terminal index) follows from the decoded chordal segments. The e4 lift-limit lemma is the lead's reserved 27.5 draft exists_arg_limit_of_tendsto, used by provenance.

**Part B**: unchanged (cap section bound inputs (a)/(b)).

## Addendum 2026-12-21T11:18Z (board only, uncompiled until b65)
New drafts (37 total; 246 probe lines; 80 built S27-free imports):
- **N27_1ChartIdent**: (G2-id) in Lean, pure algebra on frozen definitions plus N21_3ExtLog. strength(lifted) = Seed.a. windowTerm − chartTerm∘F = −A·θ − b·log‖F‖ − σ·φ + c on any preconnected S where o.f lands in puncDisc. The lifts θ and φ exist canonically (exists_lifts_F). fromExit's field part rewritten accordingly.
- **N27_1OpeningLift**: explicit sameBranch lifts for small nests (closed outer cap ⊆ closedBall 0 (3R)), o.f′(0) of argument a.w + π/2, and o.f maps H∖{z} into puncDisc.
- **N27_1RayRead**: ray_read_eq assembles the ray-step read from usable + small nest + o.a = lifted word.
- **N27_1CommonDecoder**: ae_decode_ray_step. The bare 4.6 opening graph G_N (the same G as the chordal RestartInt) decodes every tested ray read a.s., via tested.1, Launch41 (n4_1 clause 1) and the identity launch. One decoder per nest for both step types.
Explicit family conditions now in use, choices rather than open mathematics:
- small nests;
- o.word has no marks in the outer flat;
- o.word.ready (InteractingSLE ordered + threshold; single-mark lifted word with ρ > −2; to be proved);
- o.model.valid N (= idLaunch_valid, given ready).

## Addendum 2026-12-21T11:56Z (board only, uncompiled until b65)
New drafts (45 total; 337 probe lines; 84 built S27-free imports):
- **N27_1ChartTermMeas**: the chart term as a measurable read from any measurable chart read Gc (HullRead): capRead, derivRead, chartTermRead, identified with s, chart′ and e.chartTerm (chartTermRead_eq).
- **N27_1OpeningWord**: closed form o.inv(cis(w+y)) = ‖z‖·sin(y/2)/sin(arg z + y/2), pivot = 2π − 2·arg z, so locations sit on the side the word assigns. word_ready_lifted (o.word.ready for lifted openings, −2 < ρ). location_ne_zero. **ae_decode_ray_lifted**: the bare 4.6 nest graph decodes every tested ray read of a valid lifted opening whose single location avoids the outer flat. No open family hypothesis remains.
- **N27_1TotalField / N27_1RayTotal**: pullAdd of h + regular g = pullAdd with g∘f in the term. ray_read_total writes the ray read as a coordField-type read of the total field. Scope: this is a structural identity, off the critical path, because the worlds link at the level of laws through o.model.experiment.
- **N27_1AdmissibleMeas**: measurableSet_mapsTo, the measurability of the cap admissibility MapsTo F (closure outer) V.
- **N27_1CapEnergy**: Part B cap input (a), energy half: energy_add_le and tendsto_energy_combined. Part B (a) now reduces to the geometric O(y_m) bound on the cap correction.
Design closures (DESIGN, 11:46Z): U's lift is ray data (N22_1RayMeas, N21_3VisibleDecode.driverAtRecord_eq), so no prefix-curve read of U is needed.
Edge case location 0 (X(s) ∈ {0, 2π}), drafted at 11:57Z: ae_decode_ray_lifted_right0/left0 add two fixed decoders per nest (words ⟨[], [(0,ρ)]⟩ and ⟨[(0,ρ)], []⟩) via idLaunch_matches. The ray decoder covers every lifted opening.
No MATH QUESTION.

## Part A ray-step status table (updated 2026-12-21T12:45Z; rows above CapStep in b65, new rows after it)
| piece | status | where |
|---|---|---|
| ray read explicit and measurable (chart term, lifts, window term) | drafted | ChartTermMeas, OpeningLift, RayRead, ChartIdent |
| ray read = pure read of the total field | drafted (off critical path) | TotalField, RayTotal |
| fixed decoders per nest, every lifted opening (bare, right0, left0) plus selector | drafted | CommonDecoder, OpeningWord.ae_decode_ray_select, exists_edge_graphs |
| admissibility (MapsTo) measurable | drafted | AdmissibleMeas |
| chart from the decoded prefix (hull read) | drafted | HullRead |
| step decoder measurable (joinC ∘ rawImage ∘ D ∘ pullAdd) | drafted | CapStep |
| step decoder with force angle in the state | drafted | CapStep.capStepDecoderX |
| map-back measurable and correct on valid prefixes ((G2-meas)) | drafted (closed) | MapBackCode.exists_mapBack_code (Lib N4_6ChartCode), MapBack |
| decoded segment = ray portion between stop and exit | drafted | MapBack.mapped_toEdge_portion |
| chain state invariant (trace, start, finish) and actual chain chainState | drafted | PrefixState, CapStepState |
| h1s deterministic half: chainState (n+1) = capStep (field, chainState n) given hD | drafted | CapStepState.chainState_succ |
| h1s probabilistic half: hD a.s. at each cap | reduced to RayStep.ray_cap_step_maximal via CapRead.capRead_eq_fromExit (cap read = fromExit read on valid prefixes) | CapRead, CapStepState |
| corridor transfer, general state | drafted | Route.positive_of_corridor_coupled_state |
| (G2-class) force-angle transport, or X ∈ (0, 2π) at cap stops | **open (construction/geometry)** | DESIGN 12:2xZ |
| (P4) stops valid + recursion | Lib (closedHit_valid); recursion drafted (CurveSplit.through_join) | CurveSplit |
| (G2) chordal alignment with 4.6 receiving (Word.one s 0 v, turn index) | **open (construction)** | DESIGN 10:42Z |
| I-e (e2 fresh, e4 terminal index) | partially drafted; e4 core **open** | Range, WallGap |
| I-f (chordal positivity) | source = frozen n5_4 (audit probe P_n5_4 queued in b65) | DESIGN 09:11Z |
| map-back per-cap side conditions hne (tip off the pole image up to the exit), hK (compact box), hL (positive edge length) | **closed, compiled b69/b70** | CapTrap (trap, before_exit), CapExit (exists_tip_lt: Schwarz on g_t; exit_mem; edge_clock_pos), CapChain |
| h1s chain identity at a cap stop with side conditions discharged | **compiled b70** | CapChain.chainState_succ_of_stop |

## Open interfaces after b70 (2026-12-21T13:49Z), precise forms
1. **(G2-class) stop data from the decoded state.** The ray cap step at stop τ_n needs the opening o with
   o.a = e.lifted ρ τ_n = CircleWord.reciprocal (−U τ_n) (−V τ_n) ρ. Concretely:
   - o.f depends only on cis(−U τ_n), the circle preimage of the tip under e.inv τ_n (PlaneRay.atTip);
   - the decoder depends on X τ_n ∈ [0, 2π] only through its class (bare / right0 / left0, OpeningWord) and through the
     cap-cover choice, whose outer flat must avoid the word location o.inv(cis(−V)).
   Both must be Borel functions of the decoded state on both sides. Frozen PlaneRay imposes no equation on X
   ("No equation is imposed here on the separator X"), so any transport of X is an a.s. statement under the law
   (coherence; Lib N21_3InteriorDerivative.hasDerivAt_force_of_interior). In Lean, CapStep.capStepDecoderX carries the
   transport Ξ as an explicit measurable input.
   **Update 14:20Z, mostly closed on the board:**
   - TipRead, PrefixPath and TipReader (b71/b72 clean) read the tip data from the prefix curve: time, cis lifted w, and the real lifted w for s ≥ 0.
   - ForceUniqueAE and ForceReader (b73/b74) give a Borel Ξ with X(S₂) = Ξ((prefix S₁, prefix S₂), X(S₁)) a.s. on the integral-form good set. Boundary touches are included.
   - Residue (law level): the a.s. integral form V(s+t) − V(s) = cotInt X on the chain's stop windows. Supply is Lib 22.1-lane N22_1.absolute_force (ρ ≠ 0, AbsoluteExitLaw, centre = volume, radial test data). ρ = 0 is passive marks, handled separately.
2. **(G2) chordal alignment** for h2s: Word.one s 0 v and the turn index, with the chordal stops chosen so that the
   force-point locations avoid the outer flat (P3).
3. **hD at the chain state:** RayStep.ray_cap_step_maximal at o = o(stopData), transported to the state read by
   CapRead.capRead_eq_fromExit. It is deterministic once item 1 provides o as a function of the state.
4. **I-c residue:** (i) collar values, (ii) slit-window placement, (iii) matched.
5. **I-e:** e2 (fresh) and the e4 terminal-index limit. e4 waits on the lead's reserved 27.5 (N27_5AccessSecantLimit);
   I am not duplicating it.
6. **Part B (a)/(b):** the cap kernel as model plus a small-energy shift (H24 localKernel plus the GFF domain Markov
   property), and unit-scale model positivity.
No MATH QUESTION.
