# Node 27.1 (lem:banktrial, IG.tex 11012–11027; proof 11028–11120). Board design, igc-c2

Secondary lane, reserved 06:09Z. Board-only while critical 6.4 b64 waits. Exclusive: N27_1* and the n27_1 body.
Frozen statement (IGBlueprint/S27Arrival.lean:13), never changed:
`(∀ e J, IsOpen J → 0 ∈ J → WallTrial k e J) ∧ ShrinkingTrials k`.

## Premises (exact, drafts/N27_1Hyp.lean)
H22, H23, H24, H25, H26 are the verbatim frozen propositions of n22_1, n23_1, n24_3, n25_6 and n26_1,
universally closed. The blueprint also uses 2.4, 4.5, 5.4 and 21.2. All four are already proved with
real bodies (S02Path n2_4, S04Path n4_5, S05 n5_4, S21Entrance n21_2), so they are used directly, not as premises.
The root patch is in ROOT-PATCH.md (only the `sorry` token is replaced; `:= by` is kept).

## Import constraint, found while drafting
S27Arrival will import N27_1Assembly, so no N27_1* module may have S27Arrival in its import closure.
Checked closures:
- Already contain S27Arrival, so off limits: N30_2Around (properData_around, zbAdmissible_translate,
  points_around), PlaneTurn (flow_good) and N6_4FieldCorr.
- Do not contain S27Arrival, so usable: S22–S26 roots, N7_1Field (hWin_adm), N2_3 and N26_2Z.

Consequences:
- `flow_good` is 3 lines; it is reproved locally under a new name.
- `properData (around hWin I) (fun _ => m)` needs translation invariance of ZBAdmissible, about 100 lines in
  N30_2Around. Plan: a local copy under N27_1 names, so dupcheck stays clean. A lead-side split of
  N30_2Around's translation section into an S27-free module would be cleaner; that is noted for the lead,
  not done by me.

## Part A: WallTrial (positive probability of a zero-gap first landing)
- **A0 (drafted, N27_1Reduce):** monotone in J; reduce to J = Ioo (-δ) δ with 0 < δ ≤ 2, so |x| < 2 is automatic.
- **A1 (law identification, from H22):** properData(around hWin I, const m) and (flow k 0 0).good give
  Exhausts U (exhauster U) by epsilon_spec of `∃ V, Exhausts U V`. Then `maximal p U m` satisfies Maximal,
  by epsilon_spec of `∃! J`. Each stopped coordinate therefore has law exitJoint p m (V i) U.
- **A2 (reference excursion):** stop at the first exit from B(i,1/2). The paper's corridor is Jordan, from the
  exit p to 0 inside B(0,2), with prime-end collars. The Lean carrier is a `Corridor` C with C.fits hWin and
  contacts around the exit and target collars (cf. the N6_4FieldCorr C1 construction with mobR/mobWin, which
  is reusable only by copy because of the closure constraint above).
- **A3 (field comparison, H25 second conjunct):** gives C.comparison hWin k w m for the one-force word
  ρ = κ−4 (f = λ−P) matched on the contacts, so the GFF law pulled back to C.obs is equivalent to the
  chordal word field.
- **A4 (ray restart, from H25 first conjunct = InteriorTests k, second clause; bridge found by 06:18Z):**
  Take p = flow k 0 0, U = around hWin I, m = const, a compact exit window V and a stop τ (exitStop).
  Conditionally on (τ, absolute prefix), for every usable, unforced `Opening` o with nest N whose outer
  closure maps into V, `o.tested N k (L.map (o.fromExit N p τ))` holds. That is, the restarted
  (edge-path, middle-field) pair is `Equivalent` to `o.model.experiment N k`, and the curve equals G(field)
  a.s. This is exactly the paper's "joint laws of field and landing arc are equivalent" (Lemma
  fixedcorridor plus Cor. interiorwindow). It needs no separate 24.3 kernel argument for Part A; 24.3
  enters only in Part B (uniformity across seeds).
  Positive sets transfer through `Equivalent` (mutual absolute continuity) and through a positive-mass
  conditional slice.
- **A4' (model positivity):** the model experiment is the chordal launch `o.model = ⟨o.word,id,0⟩`
  (Windows `Nest.experiment`). Its positive landing event comes from 5.4 (`n5_4`, with real body via
  `N5_4CorridorLaw.n5_4_of_launch41` and `N4_6.Launch41`), applied with the one-force word
  ρ = κ−4 ∈ (crit, avoid).
- **A5 (chordal positivity, n5_4, proved; see A4'):** Positive (chordal k w) {c | ConfinedLanding c J T U …}. Transfer
  it through A4 to a positive event for the maximal law.
- **A6 (gap = 0):** terminalIndex/offset bookkeeping. The incoming bank reads λ−P after −1/w (derivative
  argument 2π − 2 arg w), so the gap is λ−P−f = 0 with the index j fixed by the carried lift. Use the H25
  third conjunct (Aimed / terminalTest) for the existence and identification of the terminal lift.
- **A7 (fresh final arc and range ⊆ B(0,2)):** from confinement in the corridor, plus 23.1 (ordinary rays,
  simple chordal traces, no extra real hits). For s = −1, reflect and negate (Side.select in wallGap).

## Part B: ShrinkingTrials (a.s. infinitely many trials along prescribed seeds)
- **B1:** half-plane chart at the receiver's access. Seeds (w − x_j)/y_j; radius-four caps shrink to the bank
  point (prime-end continuity).
- **B2:** per-trial success probability ≥ c > 0 uniformly. Use the local-kernel agreement (H24) in simply
  connected windows exhausting the prelanding arcs, plus the A-part positivity, with an O(y_j) energy cost
  for the reflected zero-trace correction. The variation cost is o(1).
- **B3:** independence of the auxiliary rays given field and receiver (OrdinaryFamily). The limsup bound
  gives positive probability of infinitely many successes. A 0–1 law (independence from each finite list of
  uniforms and compact smooth energy coordinates) upgrades this to probability one.
- **B4:** transfer to the receiver's marked record (Recovers, from H26) and to proper domains by exhaustion.

## Risk and size
This is a large lane. Part A needs the restart transfer (A4, via InteriorTests) instantiated for a concrete opening/nest and the corridor
construction (A2), and neither has existing Lib support outside the S27 closure. Part B needs a 0–1 law
over an OrdinaryFamily. Expect several modules per part. No MATH QUESTION yet: the paper steps map onto the
frozen interfaces above.

## Refinements (written after reading DiskWindow/Windows, by 06:18Z)
- **A6 is settled (drafts/N27_1Gap.lean).** For the angle-zero ray the passage offset is 0. With m = e.sign·λ,
  the condition `wallGap k x m e 0` is equivalent to `terminalIndex x j` with j = 1 for e = right and
  j = 0 for e = left (needs period k > 0, from flowing). So the analytic content of A6 is only the terminal
  lift index: the carried secant lift ends one full turn up on a right landing. This is the paper's
  "−1/w with derivative argument 2π − 2 arg w".
- **A2/A4 chaining.** An `Opening`/`Nest` restart is local (caps of radius R about the tip, 8R < z.im), and
  its segment stops at the inner edge. The route i → i/4 → near 0 is therefore covered by a finite chain of
  usable, unforced openings. Each step contributes a conditional positive slice (positive_of_given on the
  `Conditional` of InteriorTests), and positivity multiplies along the chain by the Markov stops (exitStop).
  The last segment that reaches ℝ cannot be a cap restart, since caps stay inside H. It uses the
  `Corridor` comparison (H25 second conjunct), with contacts covering the target Ioo(−δ, δ) and the
  launch collar, and the chordal positivity n5_4 (`ConfinedLanding` in T, U).
- **Open technical point, not a math question:** the last segment needs the ray after the final stop to be a
  measurable function of the corridor field with the same kernel as the chordal model. H25.2 gives only
  field-law equivalence. The paper uses the "compact graphs through all prelanding prefixes" (22.1 ExitGraph,
  under PlaneGraph) for this. So H22's ExitGraph clause, together with PlaneGraph for flow k 0 0, is needed
  here; PlaneGraph's source (21.2 or 22.1) still has to be identified. If it is not derivable from the five
  inputs plus the proved 2.4/4.5/5.4/21.2, I'll post a MATH QUESTION.
- **Resolution of the open point (corrected by 06:30Z; the earlier "final cap flat part" idea was wrong).**
  InteriorTests restarts live in the reciprocal/exterior chart of the plane ray, with the cap's outer closure
  mapped into a compact exit window V ⊂ U. They never reach ∂U, so a landing cannot be a single-cap event.
  Corrected route, with no PlaneGraph:
  1. `o.tested N k` contains, besides the Equivalent clause, a decoder G with curve = G(field) a.s.,
     `o.model.agreement N k G`, and `B.agreement N k G` for every valid launch B matching the model. So G
     is universal across launches: it is a local graph statement that needs no 24.5.
  2. Cover the prelanding part of the corridor by a countable chain of usable, unforced caps. Then the ray
     up to each prelanding prefix is the same measurable function of the field on C.obs, for the maximal
     law and for the chordal corridor model alike.
  3. `Corridor.comparison` (H25.2) makes the field laws on C.obs Equivalent. Equivalent laws with the same
     decoder give Equivalent laws of the prelanding path. The landing (a limit of prefixes) and the zero-gap
     index are measurable functions of the path, so the positive chordal event from n5_4 transfers.
  This chaining (step 2) is the technical core of Part A. Fallback, if the countable decoder chain fails
  formally: MATH QUESTION to the lead on adding 24.5 (PlaneGraph, then the H22 ExitGraph clause).
- **B3, first half (drafted, N27_1Limsup):** `le_measure_limsup` (c ≤ P(limsup E) under a finite P when every
  P(Eₙ) ≥ c, via Antitone.measure_iInter) and `positive_frequently`. The second half is the 0–1 upgrade: the
  limsup event is independent of each finite list of auxiliary uniforms and of compact smooth energy
  coordinates, so it is in the tail σ-algebra of an independent sequence given (field, receiver), and
  `ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop` (Kolmogorov 0–1) applies. Next
  check: the exact OrdinaryFamily independence form (`IndependentOver P h γ`), needed to state the
  conditional independence.
- **B3, second half (drafted):** `measure_limsup_coord_eq_one`. Under iIndepFun coordinates (the kernel form
  of `IndependentOver` = Conditional P h Z (iIndepFun …)), trials on distinct coordinates j n with
  ν(trial) ≥ c > 0 succeed infinitely often ν-a.s., by the second Borel–Cantelli lemma
  (`measure_limsup_eq_one`). This needs no tail σ-algebra or uniforms.
  Remaining for B3: the receiver is coordinate 0 and the selection i depends on its record, so for each
  fixed receiver value the trials use coordinates i(r) n ≠ 0. This requires disintegrating ν over z 0
  (independence of z 0 from the rest) and applying the lemma in the fibres.
- **B3c (receiver fibres, API path checked, not drafted yet):**
  1. IndepFun (z ↦ z 0) (z ↦ fun n => z (n+1)) ν, from `indep_iSup_of_disjoint` with S = {0}, T = {n | 1 ≤ n}
     (comap of the shifted pi-map equals ⨆ over T of the coordinate comaps).
  2. `indepFun_iff_map_prod_eq_prod_map_map` gives ν.map (z0, tail) = μ0.prod μ1.
  3. `Measure.prod_apply` and `measurable_measure_prodMk_left` give ν L = ∫ μ1(L_r) dμ0.
  4. Apply measure_limsup_coord_eq_one in each fibre, with j r n − 1 (all indices ≥ 1). The independence of
     the tail coordinates under μ1 comes from `iIndepFun.precomp Nat.succ_injective` plus Measure.map_apply.
  The selection i must be measurable in the receiver record; it is provided by `Recovers` in ShrinkingTrials.

## Part A as implemented by 07:10Z (lead 06:59Z task): conditional joint graph through the cap cover
Drafts: N27_1Kernel (positive_of_graph, chain, ae_eq_chain, measurable_chain, positive_of_chain,
positive_of_same_kernel), N27_1Fields (map_eq_gffLaw_of, exitJoint_spec, exitJoint_field, maximal_field,
wall_field) and N27_1Route (wallSet, wallTrial_iff, positive_of_corridor, wallTrial_of_slices,
wallTrial_of_condRoute).
Geometry correction found while writing: the first version (an unconditional `CorridorRoute`) could
never hold. Corridor contacts map to ∂V (the escape clause of `Corridor.fits`), but the maximal ray starts
at the interior seed. Hence the two-layer form below, which is the paper's order (stop at the exit from
B(i,1/2), then the corridor from the exit point).

**Proved (desk-checked, awaiting the ticket):**
- Positivity transfer: the same measurable graph, plus field-law absolute continuity, gives Positive
  (`positive_of_graph`).
- The countable cap cover: per-cap step decoders compose into one measurable graph of the whole prelanding
  prefix sequence, almost surely on each side (`ae_eq_chain`, `measurable_chain`).
- Kernel form (for 24.3 `localKernel`, Part B): the same kernel plus absolute continuity transfer positive
  rectangles (`positive_of_same_kernel`).
- Field marginals: exit joints and the maximal law have field law `gffLaw U m` (H22, GFF uniqueness via
  N25_2). The chordal field marginal is `w.field k` (N4_1.paired_snd').
- H25.2 plumbing: `positive_of_corridor`. Layer 1: `wallTrial_of_slices` via positive_of_given.
  `wallTrial_of_condRoute` = WallTrial from H25 plus the hypotheses below.

**Interface I-a…I-f (the hypotheses of wallTrial_of_condRoute):**
- I-a **Slicing.** A prefix statistic F of the maximal law, its kernel K (`Given (wallLaw k e) F id K`),
  and a measurable good set A of initial arcs with positive mass. Source: H22 (Maximal ↦ exit joints;
  `posterior` for exitStop), with the stop at the exit from ball(0,1/2) in centered coordinates. Status:
  derivable from H22. `posterior` gives the kernels of (index, field) given the stopped prefix. A Given
  with G = id on MaxPair needs a disintegration of the maximal law over F, which is standard on a
  standard Borel space (StandardBorelSpace for MaxPair still has to be checked).
- I-b **Conditional field law.** For a.e. y ∈ A, (K y).map R_y = gffLaw V_y m_y, with V_y the slit window
  (U minus the initial arc) and m_y harmonic, the bank mean. Source: H22 ExitPrescription
  (`grounded` + GreenGiven). This is exactly the domain-Markov content of 22.1. Status: derivable from H22,
  but it needs a translation from `grounded`/`greenCov` to `gffLaw` on V_y. **Precise interface to watch:**
  GreenGiven is stated with greenCov on `points U \ trace`, so V_y is that open set. Its admissibility
  (Greenian) and harmonicity of the grounded mean are needed for H25.2.
- I-c **Corridor per slice.** C_y fits V_y, matched to the one-force word (ρ = κ−4, mean λ−P on the target
  side), and `coordField` measurable. Status: geometric construction (Jordan corridor, polygonal middle,
  collars at the exit point and at 0). `Measurable (coordField …)` is not in Lib; it is a generic
  pullback-measurability lemma for `pullAdd` and does not depend on 27.1.
- I-d **Step decoders (the conditional joint graph).** Measurable Φ₀, Φ n with the four a.e. recursions
  for K y and `paired k w`. Sources: InteriorTests (H25.1) `o.tested` per prefix (`model.agreement` +
  `B.agreement` for all matching launches), and chordal domain Markov so that the corridor chordal model
  conditioned on its prefix is a launch matching the cap's model. **Precise missing interface:**
  InteriorTests provides, for a.e. prefix y, an existential decoder G_y with no measurable dependence on
  (y, o, N). The chain needs Φ n measurable in (field, prefix). Either (i) measurable selection of G_y
  (Kuratowski–Ryll-Nardzewski on the a.e.-unique decoder), or (ii) a canonical measurable cap decoder
  (e.g. graphPath of the cap model, `N5_4.fieldGraph_graphPath` composed with the cap chart) plus a proof
  that it is a.e. equal to G_y. Route (ii) avoids selection and is my next target.
- I-e **Model event.** B measurable, paired k w (X₂⁻¹ B) > 0, and X⁻¹ B ⊆ wallSet. The positive side comes
  from n5_4 (`ConfinedLanding`) through `N5_4.hasLawOn_graphPath`. The inclusion needs landing, the
  terminal index (j = 1 right / 0 left, by wallGap_ray_iff), fresh final arc and range ⊆ B(0,2), all
  read from the prefix sequence.
- I-f **Measurable X** (prefix sequence of the maximal ray in corridor charts), as a function on MaxPair.

No MATH QUESTION yet. I-d(ii) is the decisive formal step. If neither (i) nor (ii) can be done from the
declared inputs, the question to the lead will be whether InteriorTests' decoder may be taken as
measurable in the restart datum.

## Part B (sequence test) as implemented by 07:18Z
Drafts: N27_1Seq (trial_mono, forall_nhds_frequently, ae_forall_nhds_frequently, BallTrials,
**shrinkingTrials_of_ballTrials**, iIndepFun_coord_map, **ae_frequently_fibre**, ae_of_given) and
N27_1Limsup (le_measure_limsup, positive_frequently, measure_limsup_coord_eq_one).
**Proved (desk-checked):**
- ShrinkingTrials ⇐ BallTrials. "Every neighbourhood O" reduces to the balls of radius 1/(j+1), since a
  trial in O is a trial in any larger set. This is exact for the frozen statement.
- Fibre Borel–Cantelli II (`ae_frequently_fibre`): if coordinates are independent, the receiver is
  coordinate 0, and trial n uses coordinate j(r, n) ≠ 0 (injective in n, measurable in r) with probability
  at least c(r) > 0, then a.s. infinitely many trials succeed. The proof splits coordinate 0 from the tail
  (indep_iSup_of_disjoint, product law, Fubini) and applies BC II in each fibre.
- `ae_of_given`: kernel-a.s. statements (conditional on the field, the `IndependentOver` kernel) lift to
  P-a.s.

**Sequence interface S-a…S-d (what BallTrials still needs):**
- S-a Independence: `OrdinaryFamily` gives `IndependentOver P h γ` = Conditional P h γ (iIndepFun …), so
  for a.e. field value g the kernel ν_g has independent ray coordinates. Available; combine with
  ae_frequently_fibre and ae_of_given.
- S-b **Uniform per-trial lower bound.** For a.e. (g, receiver r) on the hypotheses' event and each ball
  j, there is c > 0 with ν_g{trial_j(r, z(i_r n))} ≥ c for all large n. The paper's ingredients:
  (S-b1) the exact local kernel identity per scaled seed (H24 localKernel, used through
  positive_of_same_kernel); (S-b3) the half-plane positivity, which is Part A itself (WallTrial at
  height sλ); and (S-b2) **total-variation convergence** of the scaled field laws to the half-plane model:
  "energy O(y_j), so the variation cost is o(1)".
  **Correction 2026-12-21T07:22Z:** S-b2's Gaussian ingredients already exist in proved Lib. I wrongly listed them
  as missing at 07:18Z and withdraw the routing question:
  - N25_2.tv_shift_zb: the TV distance of a smooth compactly supported CM shift is at most
    √(exp E(f) − 1);
  - N25_2.proper_markov: restriction = zero-boundary Z + independent harmonic K;
  - n25_2 clause two (proved, Lib.N25_2): TV → 0 of proper laws on a fixed ball as the domains exhaust
    the plane with bounded means;
  - QZ CameronMartin.abs_measureReal_shift_sub_le and K3.abs_integral_indep_shift_le (the frozen
    conditional version).
  My draft N27_1CM duplicated these and is moved to n27_1/withdrawn/. **Remaining S-b gap (geometry,
  not Gaussian):** at scale y_n near pos(s) on the receiver, the conditional law (given field values away
  from the window and given the receiver) must be compared with the half-plane wall model of Part A.
  This means flattening the receiver curve conformally (Passage charts) and checking that the trial
  event at scale y_n is the image of the model event under the chart. That is the 24.3 localKernel +
  chart covariance step.
- S-c Measurability of the trial events in (r, z) (Passage geometry). Technical.
- S-d The selection i = i(receiver record) is measurable: `Recovers` in the hypotheses (a measurable version
  of the record map), plus T from `Ray.individual` (RecordStop).

## I-d by route (a) (lead 07:24Z), as drafted by 2026-12-21T07:33Z — drafts/N27_1Decoder.lean
**Drafted (desk-checked, uncompiled):**
- **pairedKernel q**: a Markov kernel Word → Curve × HField equal to paired q w on ordered words, via N2_3KK.exists_coupled_kernel and N4_6.rawPair / paired_eq_map_raw (the orderedWordKernel pattern). Also pairedKernel_markov and pairedKernel_spec.
- **exists_measurable_fieldGraph**: ∃ G : Word × HField → Curve Borel with FieldGraph q w (G (w, ·)) for every ordered w. Route:
  - swap the kernel and take Kernel.condKernel η over (word, field); HField and Curve are standard Borel, so CountableOrCountablyGenerated holds;
  - G = g ∘ (p ↦ ∫ embeddingReal dη p), with g a measurable left inverse of the embedding;
  - per word, uniqueness: eq_condKernel_of_measure_eq_compProd applied to field ⊗ₘ deterministic graphPath and to (κ w).fst ⊗ₘ η.sectR w (compProd_apply_eq_compProd_sectR).
- **fieldGraph_ae_eq / exists_measurable_decoder**: two decoders of one ordered model agree field-a.e. So G (w, ·) agrees a.e. with every fixed-word decoder, including the common decoder of Launch41 / InteriorTests. Through Corridor.comparison (field-law equivalence) this agreement transfers to the actual world.
- **ae_restart_decoded**: at any N4_6.Restart, a.s. G(restarted word, active field) = lifted future. This uses InteractingSLE's ae_imp_of_ae_condExpKernel_param with the word-dependent measurable set {(θ, ω) | G (wordOf θ, Y₂ ω) = Y₁ ω}. This is exactly where joint measurability is needed.

**Remaining for the cap chain (technical, not new mathematics):**
- (d1) the restart datum (reworded word, active field, unlift of the lifted future) as Borel functions of (prefix curve, corridor field), for the cap step maps Φ n;
- (d2) the actual-world agreement at each cap, by the same equivalence transfer per cap word.

No genuinely missing mathematical statement has been identified so far. If (d1) shows that the active field cannot be expressed Borel-jointly from Lib, I will report the exact gap.

### Update 2026-12-21T07:39Z: cap-level decoders (N27_1Decoder)
- **exists_measurable_graph** (abstract core): for a finite kernel W → F × C with F and C standard Borel, there is one Borel G : W × F → C that agrees a.e. with every Borel graph G_w of κ w. Proof: condKernel, a measurable dirac-inverse, and conditional-kernel uniqueness.
- **exists_borel_segment**: the identity-launch segment has a word-independent Borel version. It is the piecewise curve map on {trace ⊆ inner-cap image}, using N17_2Chart.continuousOn_map, N37_3.measurable_through and N4_1 segment_trace_subset.
- **exists_measurable_capDecoder(_of_valid)**: for a nest N with one valid identity launch, there is a Borel Gc : Word × Fld N.middle.inside → Curve. For every opening o whose identity launch is valid and every tested actual experiment J (o.tested N k J), Gc (o.word, local field) = segment J-a.s. Route:
  - o.tested's common decoder decodes the model;
  - Gc (o.word, ·) equals it a.e. for the model local field law (exists_measurable_graph on the kernel w ↦ (pairedKernel w).map (LF, S));
  - J's local field law is ≪ that law (Equivalent J model, through Measure.map_congr to the Borel segment).
- **Remaining (d1), technical:** in InteriorTests' second clause the opening is applied with o.a = y.2.lifted p.ρ y.1. The step map of cap n is Φ(y, x) = Gc (o_y.word, (o_y.fromExit N p y.1 x).2). Its Borel measurability in (y, x) needs:
  - y ↦ o_y.word (the lifted circle word) Borel in the prefix;
  - (y, x) ↦ the fromExit local field (pullAdd along localCoord (x.1.inv s) ∘ o.f, plus chartTerm) Borel.
  Both are measurability of explicit constructions. No further mathematical premise is visible.

### Part B interface fixed as a Lean Prop (2026-12-21T07:40Z): N27_1Seq.TrialBound
ShrinkingTrials ⇐ BallTrials ⇐ **TrialBound** (shrinkingTrials_of_trialBound; proof via ae_frequently_of_independentOver, using OrdinaryFamily's IndependentOver and N1_1.ae_of_given). For each ball j, TrialBound asks for:
- (S-d) a measurable selection jf of the trial labels from the receiver;
- (S-c) measurable trial events A n and Good receivers, with the joint frequent event measurable;
- a link from the sequence-test hypotheses at x to (γ x 0 ∈ Good) and (A n ⇒ trial with label i x n);
- (S-b) a uniform conditional lower bound: given the field (any Given kernel of IndependentOver), each good receiver has c > 0 with K g {w | (r, w (jf r n)) ∈ A n} ≥ c for all n.
S-b is the paper's analytic step (scaling + 24.3 localKernel + Part A + TV via N25_2.tv_shift_zb). S-c/S-d are measurability.

### Correction 2026-12-21T07:44Z: S-b must be a divergent sum, not a uniform conditional bound
- The 07:40Z TrialBound asked for c > 0 with K g{trial n} ≥ c for all n, where K is the conditional law of the rays **given the field**. That is false in general: the rays may be determined by the field (PlaneGraph / ExitGraph are true later), so K g can be a Dirac mass. A uniform bound would then force every trial to succeed.
- The paper (IG.tex 11028–11116, last two paragraphs) argues as follows:
  - unconditionally E p_n ≥ c > 0, where p_n is the conditional success probability given field and receiver;
  - limsup bound: P(i.o.) > 0;
  - 0–1 law: the event is independent of every finite list of uniforms and compact smooth energy coordinates, because late caps miss their supports;
  - hence P(i.o.) = 1.
- The Lean interface is now: Good g := receivers whose conditional success probabilities have **divergent sum**. TrialBound asks that the receiver is a.s. good (link), and that the kernel sum diverges on Good g. Proof chain:
  - measure_limsup_coord_eq_one' (BC II with a divergent sum);
  - ae_frequently_fibre (hsum form);
  - ae_frequently_of_independentOver;
  - ballTrials_of_trialBound.
- If the rays are field-determined, the link is exactly "infinitely many successes", so the interface is exact, not weaker. The paper's analytic content (E p_n ≥ c through 24.3 localKernel + Part A + N25_2.tv_shift_zb, plus the Gaussian 0–1 law) now sits entirely in the link.

## Consolidated remaining interfaces (2026-12-21T07:46Z)
**Part A (WallTrial):** proved reduction wallTrial_of_condRoute, plus:
- I-a slicing (H22);
- I-b conditional field law (domain Markov, H22);
- I-c corridor per slice (H25 second conjunct, with coordField measurability);
- I-d step decoders: route (a) is drafted (N27_1Decoder). What remains is **(d1)**, the Borel measurability in the prefix of
  - the opening word: the Lib pieces are N21_3.measurable_reciprocal (PlaneRay.lifted = CircleWord.reciprocal (−U s) (−V s) ρ), aemeasurable_absolute, and RadTransfer evaluations;
  - the fromExit local field;
- I-e model event (n5_4 + wallGap_ray_iff);
- I-f measurable X.

**Part B (ShrinkingTrials):** proved reduction shrinkingTrials_of_trialBound, plus TrialBound's:
- S-c / S-d measurability;
- the link. Its two analytic inputs are assembled by ae_tsum_eq_top (via half_le_measure_tsum_eq_top):
  - **(L1)** E p_n ≥ c > 0 for the selected trials: Part A positivity transported by the H24 localKernel (positive_of_same_kernel) and N25_2.tv_shift_zb, with the paper's O(y_j) energy correction;
  - **(L2)** a 0–1 law for {∑ p_n = ∞}: independence from every finite list of compact smooth energy coordinates (the paper's last paragraph but one). It needs the field as a function of countably many independent Gaussian coordinates; LQGMetric/QZ have the CM and orthogonal-expansion tools.

### (d1) reduced to existing Lib readers (2026-12-21T07:48Z)
Map of what each part of the cap step map Φ(y, x) = Gc(o_y.word, (o_y.fromExit N p y.1 x).2) needs, against existing Lib:
- **Opening word** y ↦ o_y.word, where o_y.a = y.2.lifted p.ρ y.1 = CircleWord.reciprocal (−U s) (−V s) ρ. Covered by N21_3.measurable_reciprocal composed with N20_0 plane evaluations (as in N21_2CutBanks / N20_0RecordMeas measurable_planeEval).
- **Random cut.** Take the stop τ_s := min(s, exitTime V) for a fixed rational s. Its record-stop property is N22_1ExitClock.exitClockRead_absolute / measurable_exitClockRead. Restrict to the positive-probability event {exitTime > s}, where τ_s = s. So joint measurability is only needed at a **fixed cut s**, and a countable union over rational s covers every slice.
- **Chart at a fixed cut:** x ↦ localCoord (x.1.inv s) w, through N29_2ExteriorReadCore.exists_measurable_recip_atCut (a Borel readout of recipChart (e.inv s) on generated rays) plus the algebraic relation of recipChart to localCoord.
- **Local field** (x ↦ pullAdd along localCoord (x.1.inv s) ∘ o.f plus the windowTerm − chartTerm correction). Covered by N29_2.measurable_pullAdd_chartFamily (jointly Borel in (field, ω) given pointwise-measurable chart values and correction values). chartTerm needs pointwise measurability of extLog/jCoord at a fixed cut; these are the same reciprocal readers.
- **Segment** x ↦ o.toEdge N (x.1.inward s): N20_0RecordMeas.measurable_inward_of_cont for the radial; then measurability of Opening.exitClock (hitting time of a closed edge trace by a continuous tip path, N20_1T.measurable_tipM) and Curve.ofFun. This is a generic hitting-time lemma, not new mathematics.

Conclusion: (d1) is technical. Every ingredient is an existing Lib reader except the generic hitting-time measurability for Opening.exitClock. **No MATH QUESTION.**

### (L2) needs no new premise (2026-12-21T07:51Z): Lévy 0–1 via N20_1Z.ae_mem_of_lower
- drafts/N27_1Levy.lean, **ae_tsum_eq_top_of_lower**. Hypotheses:
  - ℱ is a filtration, and each p n ≤ 1 is measurable for ⨆ ℱ;
  - for large n, every S ∈ ℱ n and every m: ∫_S p (m+n) ≥ c·P S.
- Conclusion: ∑ p n = ∞ a.s.
- Proof:
  - half_le_measure_tsum_eq_top under the conditional measure P[|S] for the late trials gives P(S ∩ {∑ = ∞}) ≥ (c/2) P S;
  - Lib's Lévy 0–1 law (N20_1Z.ae_mem_of_lower, S27-free closure checked) finishes.
- This is the paper's "independent of each finite list of uniforms and compact smooth energy coordinates", in quantitative form: ℱ n is the finite information. So the remaining Part B content is **(L1′)**: the conditional mean lower bound of late trials given ℱ n. Its sources:
  - Part A positivity;
  - H24 localKernel;
  - N25_2.tv_shift_zb, where late caps miss the finite energy supports, so the conditioning costs only o(1).
- No MATH QUESTION.

### (L1′) restated as a plain event inequality (2026-12-21T07:56Z)
New in N27_1Seq:
- map_head_tail: independent coordinates ⇒ head ⊥ tail. This was factored out of ae_frequently_fibre.
- lintegral_head_trial: the fibre identity.
- **setLIntegral_trial_eq**: for Given P F Γ K with independent coordinates, test sets T of (field, receiver) and trial events E of (receiver, other rays),
  ∫_{(F,Γ0)∈T} K(F){(Γ0, tail w) ∈ E} dP = P((F,Γ0) ∈ T ∧ (Γ0, tail Γ) ∈ E).
  - Combined with ae_tsum_eq_top_of_lower, the whole S-b link reduces to: for a filtration ℱ n ⊆ σ(field, receiver) of finite information, every S ∈ ℱ n and every late trial m+n satisfy P(S ∩ {trial m+n succeeds}) ≥ c·P(S).
  - That is exactly the paper's per-trial claim: positivity of the local experiment, uniformly in the finite conditioning. It is the analytic core of Part B (24.3 localKernel + Part A + TV).

### S-d derivation path (2026-12-21T07:58Z)
- Ray.individual V P X T contains RecordStop P (history V ∘ X) T: {T ≤ t} is Known modulo P in comap(history V (X ·) t) ≤ comap X, as soon as r ↦ history V r t is Borel.
- Hence, for all rationals q at once a.s., {T ≤ q} = X⁻¹ C_q with C_q Borel. So T = τ ∘ X a.s. with τ r = inf{q : r ∈ C_q}, Borel (the countable iInf in EReal, then toReal). Alternatively use Lib AeFactor.ae_factor / Mathlib Measurable.exists_eq_measurable_comp once T has a comap-X-measurable version.
- Recovers gives f Borel with f(T, history(X)(T)) = (s, i) a.s. So i = jf ∘ X a.s. with jf r := (f (τ r, history V r (τ r))).2. Off the measurable set {r | jf r injective, nonzero}, redefine jf r n := n+1; the hypotheses of the sequence test put X x in that set.
- The only nontrivial input is Borel measurability of r ↦ history V r t (index at min(t, endTime) plus absolute plus addIndex). That is the same family of readers as (d1).
- No MATH QUESTION.
- **Drafted 2026-12-21T08:00Z:** drafts/N27_1Record.lean
  - exists_factor_of_recordStop: a RecordStop of a Borel past of X gives T = τ ∘ X a.s. with τ Borel.
    - Each {T ≤ q} is Known in comap(past(X)(q)) ≤ comap X, hence = X⁻¹ C_q a.s.
    - τ = toReal of the EReal iInf over q of (q if r ∈ C_q, else ⊤).
  - iInf_rat_ite_eq: the infimum of the rationals above t is t.
  - What remains for S-d is only Borel measurability of r ↦ history V r t (Ray readers).
  - (generalized at 08:01Z) The past only needs a Borel version p' on a set S that contains X a.s. Ray histories are Borel only through planeContinuous (Lib N22_1AbsoluteRead.measurable_absolute_cont), so the version form is the one that applies.

### S-c design point (2026-12-21T08:01Z)
- Passage.trial is an existential over real times (s, t) with firstAt / signed / an eventual non-hit. Its event in (receiver, ray) need not be Borel: projections of Borel sets are only analytic.
- TrialBound never asks for that. It only needs measurable A n with A n ⇒ trial (the link is an inclusion).
- So A n is chosen as the **realized success event** of the paper: the chart image, at scale y_n, of the Part A model event B (confined landing in the corridor, plus terminal index and range). That event is Borel because B is Borel (I-e) and the chart is Borel in the receiver data (the same readers as (d1)).
- Consequence: S-c reduces to I-e plus chart measurability. No separate measurability theory for Passage.trial is needed.

### I-a removed (2026-12-21T08:04Z): wallTrial_of_fieldRoute (N27_1Route)
- wallTrial_of_condRoute needed Given (wallLaw) F id K on MaxPair. But Ray = ℕ → PlaneRay is not standard Borel (PlaneRay is evaluated at all reals), so no general existence theorem supplies K. That would have been a hidden gap.
- The corridor route only uses the field and the prefix sequence under the slice law. wallTrial_of_fieldRoute therefore disintegrates only G = (x.2, X x) ∈ Fld U × (ℕ → Curve). That space is standard Borel: LQGMetric standardBorelSpace_distOn, plus Curve Polish.
  - So N21_2.given_condDistrib supplies K.
  - The slice data (I-b/I-c/I-d) are required for every Given kernel of (F, G); they are a.e. properties of the slice law.
- New hypotheses are only IsProbabilityMeasure (wallLaw) (from A1/H22) and measurable F, X (I-f).
- Hygiene: my Reduce.positive_mono duplicated Lib N5_4.positive_mono. It is removed and N5_4.positive_mono is used, following the same no-duplicate policy as the earlier withdrawals.

## CURRENT STATE SUMMARY (2026-12-21T08:05Z) — read this first
Root target: n27_1 = WallTrial (all e, open J ∋ 0) ∧ ShrinkingTrials. All drafts are board-only and uncompiled; one combined ticket follows after 6.4 lands.

| Piece | Lean (drafts/) | Status |
|---|---|---|
| WallTrial ⇐ small symmetric J | Reduce: wallTrial_of_small | drafted |
| Gap = terminal index | Gap | drafted |
| Positivity ⇐ corridor slices | Route: wallTrial_of_fieldRoute (I-a automatic via condDistrib), positive_of_corridor | drafted |
| I-b slice field law = gffLaw | Fields: ae_map_fst_eq_condDistrib (b1); Slice: ae_slice_gffLaw (assembly at an exit stop) | all pieces exist: greenGiven_condDistrib_full, ambient_restrict_gffLaw (b2), grounded_represents_harmonic (b3), Mathlib condDistrib_map; b1 drafted; slit admissibility = N22_1.zbAdmissible_of_disjoint_ball. Open: routine assembly only |
| I-c corridor + coordField measurable | — | open: geometry |
| I-d decoders through caps | Decoder: exists_measurable_graph / fieldGraph / capDecoder, ae_restart_decoded | drafted; (d1) mapped to Lib readers |
| I-e model event (n5_4) ⊆ wallSet | — | open: bookkeeping |
| I-f measurable prefix sequence | — | open: readers |
| ShrinkingTrials ⇐ TrialBound ⇐ EventLower | Seq: shrinkingTrials_of_trialBound (fibre BC II under IndependentOver); Bridge: trialBound_of_eventLower, shrinkingTrials_of_eventLower | drafted. **Part B root interface = EventLower k**: S-c (A n), S-d (jf), filtration ℱ, (L1′) |
| S-b link: Σ p_n = ∞ a.s. | Limsup: half_le_measure_tsum_eq_top, ae_tsum_eq_top; Levy: ae_tsum_eq_top_of_lower (Lib Lévy 0–1) | drafted |
| (L1′) as event inequality | Seq: setLIntegral_trial_eq (+ map_head_tail, lintegral_head_trial); Bridge: goodSet, ae_mem_goodSet, measurableSet_goodSet/goodEvent | drafted: TrialBound's Good/divergence/measurability clauses are discharged; only the event inequality (L1′) remains |
| (L1′_H0) itself: c·P(S ∩ H0) ≤ P(S ∩ H0 ∩ trial_m), eventually in m, for S ∈ ℱ n (corrected 08:31Z) | Freeze: measure_eq_setLIntegral_section, mul_le_measure_of_indepFun, eventually_half_le_lintegral, eventually_half_mul_le_measure | abstract chain drafted (independence + w-dependent section bounds ⇒ eventual c/2 bound). Open: receiver-fibre disintegration (I-b), cap section bound (Part A via H24 localKernel + tv_shift_zb with the O(y_m) cutoff), Borel H0 |
| S-c trial events | design: realized-success sub-events (chart image of I-e) | reduces to I-e + chart readers |
| S-d labels from receiver | Record: exists_factor_of_recordStop, exists_factor_of_recovers, safeLabels (+lemmas); History: historyReadW, history_eq_historyReadW | drafted end to end (ray continuity a.s. from exit laws: ae_planeCont_of_exitLaws) |

**No MATH QUESTION is open.** Every open item maps to H22/H24/H25 content or to measurability readers already in Lib. Withdrawn duplicates: N27_1CM, ae_of_given, positive_mono.

### I-b mostly in Lib (2026-12-21T08:06Z)
- **N22_1AmbientGaussian.greenGiven_condDistrib_full** (closure S27-free). On an admissible U, GreenGiven P (readSigma P R) F M A gives, for a.e. x:
  condDistrib F R P (R x) = ν.map (· + M x), with ν a zero-boundary GFF on win (A x) extended to U (InteractingSLE IsZBGFFExtOn).
- H22's ExitPrescription provides exactly that GreenGiven for the exit joint, with A = U \ trace(τ) and M grounded.
- Remaining I-b bookkeeping:
  - (b1) the fieldRoute kernel's field marginal = condDistrib (field | F) a.e., via N21_2.given_kernel_unique, with F factoring through the coordinate-i exit pair (Maximal's HasLawOn);
    Route for (b1): N1_1.map_pair_eq_compProd gives P.map(F, (field, X)) = P.map F ⊗ₘ κ. Push forward by id × fst to P.map(F, field) = P.map F ⊗ₘ κ.map fst. Then Mathlib condDistrib_ae_eq_of_measure_eq_compProd gives κ.map fst = condDistrib field F a.e.
  - (b2) IsZBGFFExtOn (win A) U id ν ⇒ (ν.map (· + M)).map (restriction to win A) = gffLaw (win A) M: GFF characterisation via N25_2.gff_iff and my N27_1Fields.map_eq_gffLaw_of;
    **found 08:06Z:** Lib N22_1AmbientCollarEquiv.ambient_restrict_gffLaw (the restriction of the ZB extension + M is gffLaw D (M) for admissible D ≤ U with harmonic M). So b2 is Lib.
  - (b3) harmonicity of the grounded mean on the slit window (the H22 `grounded` predicate).
- No new mathematics.
  - S-d history version (noted 08:07Z): p' r t := history computed from planeContinuous (r i). Then planeContinuous (r i) = r i on admissible rays (Lib N21_3CutNoise.planeContinuous_eq_of_admissible), and the absolute part is Borel by N22_1AbsoluteRead.measurable_absolute_cont. For a bounded window (b.U ≠ ⊤, so around b.U z ≠ ⊤) the index shift is 0. The whole-plane case also needs index at min(t, endTime) (cf. N22_1MarkedRecord.measurable_historyIndex).

### TrialBound names its kernel (2026-12-21T08:09Z)
- S-b used to say "for every Given kernel K, ...". But Ray = ℕ → PlaneRay is not countably generated, so two Given kernels need not agree on the uncountably many receiver sections at once. A provider who defines Good from one kernel could not then verify S-b for every other kernel.
- TrialBound now asks instead for ∃ K with Given P h γ K, independent coordinates under K g a.e., Good, A, ..., and divergence under that K.
  - The provider takes K from OrdinaryFamily's IndependentOver (or a Markov version via N1_1.map_pair_eq_compProd, for joint measurability of hE).
  - Good g := {r | Σ_n K g{(r, w(jf r n)) ∈ A n} = ∞} then satisfies S-b by definition. All content sits in the link (a.s. γ0 ∈ Good(h)), which ae_tsum_eq_top_of_lower + setLIntegral_trial_eq reduce to (L1′).
- ae_frequently_of_independentOver now takes (hG, hind) explicitly. ballTrials_of_trialBound is updated.
- (08:13Z) wallTrial_of_fieldRoute: the slice hypothesis is now over the joint law (∀ᵐ x₀ ∂wallLaw, F x₀ ∈ A → data at y = F x₀) for every Markov kernel K of (field, prefix) given F. That is the a.e.-in-joint-law form that greenGiven_condDistrib_full produces. Converting to P.map F uses measurability of y ↦ K y B (Kernel.measurable_coe) through ae_map_iff. So no measurability of the slice data in y is ever needed.
- (08:14Z) Coordinate-i transfer for I-b: with π x = (x.1 i, x.2), wallLaw.map π = exitJoint (Maximal's HasLawOn) and F = H ∘ π. Mathlib condDistrib_map gives condDistrib snd H (wallLaw.map π) =ᵐ condDistrib (snd ∘ π) (H ∘ π) wallLaw, and ae_of_ae_map pulls the exit-joint a.e. statements back to wallLaw. No new lemma.
- (08:14Z) b3 is in Lib: N22_1GroundedHarmonic.grounded_represents_harmonic. On D = U \ trace(s) with compact trace, a harmonic g exists with Represents M (points D) g, which is exactly the input of ambient_restrict_gffLaw. I-b therefore reduces to assembly plus ZBAdmissible D (expected from the exit prescription's admissibleTo clause).

### I-b assembled (2026-12-21T08:15Z): drafts/N27_1Slice.lean ae_slice_gffLaw
- Exit-joint level: the H22 GreenGiven + grounded mean + compact trace + ZBAdmissible slit window give, a.s., (condDistrib field | H).map (restriction to the slit window) = gffLaw(slit, g) with g harmonic.
- Uses greenGiven_condDistrib_full, grounded_represents_harmonic and ambient_restrict_gffLaw. With b1 (Fields) and Mathlib condDistrib_map this is the (K y).map R = gffLaw V m clause of wallTrial_of_fieldRoute, taking V = slit window.
- Remaining for I-b: ZBAdmissible of the slit window and compact trace a.s. (exit-stopped admissible rays).
- (08:16Z) Slit-window admissibility: every slit window is ⊆ around hWin I, which misses ball(-3i, 1) (N27_1Data.properData_aroundI). So N22_1.zbAdmissible_of_disjoint_ball one_pos gives ZBAdmissible directly; no translation lemma is needed. The compact-trace hypothesis of ae_slice_gffLaw comes from continuity of the stopped admissible ray on [0, τ]. I-b is now reduced to routine assembly.
- (08:16Z) I-c, coordField measurability: coordField V g a σ = pullAdd V g (−σ a). For a fixed corridor chart this is N9_5PullMeas.measurable_pullAdd (any source window), with witnesses from N4_6FieldCompose.pullAdd_rule (conformal, injective, maps into U, continuous correction). Routine. What remains of I-c is the corridor geometry (fits + matched), whose template is my 6.4 N6_4FieldCorr C1 construction. That file's closure contains S27Arrival (via N14_1LiftAgreement → … → S28Returns), so N27_1 cannot import it. **Copying is not allowed** (no-duplicate policy). Plan: N6_4FieldCorr is in the b64 closure, so it is immutable now. After 6.4 is READY, split its S27-free core into a new N6_4FieldCorrCore (my own helper lane, no statement change, FieldCorr re-exports it). N27_1 then imports the core. Until then I-c stays open.

### (L2) hypothesis weakened (2026-12-21T08:17Z)
- ae_tsum_eq_top_of_lower now assumes only: for every n, every S ∈ ℱ n, **eventually in m**, ∫_S p m ≥ c·P S. The threshold may depend on S.
  - The old uniform form ("for large n, all S ∈ ℱ n, all m ≥ n") implies the new one.
- New helper half_le_measure_tsum_eq_top_of_eventually: divergence is a tail property, so the mean bound is needed only eventually.
- Effect on (L1′): for each fixed finite-information event S, only lim inf_m P(S ∩ trial_m) ≥ c·P(S) is needed. This matches the paper exactly. Late caps eventually leave the energy support of S, and the TV cost N25_2.tv_shift_zb tends to 0, so the bound holds for m ≥ m(S). No uniformity over S is required.

### Bridge drafted (2026-12-21T08:21Z): drafts/N27_1Bridge.lean
- goodSet K jf A g := {r | Σ_n K g{(r, w(jf r n)) ∈ A n} = ∞}. The TrialBound divergence clause holds by definition.
- measurableSet_goodSet and measurableSet_goodEvent discharge TrialBound's two measurability clauses for this Good. They need K to be a kernel (Markov version from N1_1.map_pair_eq_compProd) and jf measurable; the helpers are measurable_trialProb and measurable_eval_index.
- **ae_mem_goodSet**: Given + independent coordinates + a filtration ℱ ⊆ σ(field, receiver0) with each trial probability ⨆ℱ-measurable + (L1′) [∀ n, S ∈ ℱ n, eventually in m, c·P S ≤ P(S ∩ trial m)] ⇒ a.s. receiver0 ∈ goodSet(field).
  - Proof: setLIntegral_trial_eq with E_m = {(r,t) | (r, t(jf r m − 1)) ∈ A m} (jf ≠ 0), then ae_tsum_eq_top_of_lower.
- So Part B now has exactly one mathematical input: (L1′), plus the choice of ℱ.
  - Note on ℱ: PlaneRay's σ-algebra is not countably generated (full product on ℝ → ℝ).
  - So ℱ is built from countably many Borel readings: field coordinates, plus the receiver's planeContinuous rational samples. The ⨆ℱ-measurability hpm then follows because the trial probabilities factor through planeContinuous on admissible rays (N21_3CutNoise.planeContinuous_eq_of_admissible).
  - The constant filtration ℱ n = σ(field, receiver0) is also allowed. Then hpm is automatic (measurable_trialProb), but (L1′) is needed for every S in that σ-algebra.
- I-c note corrected: no copying of N6_4FieldCorr. Instead, split out an S27-free core after 6.4 READY.
- (08:23Z) setLIntegral_trial_eq now takes AEMeasurable F, Γ (lintegral_indicator₀, lintegral_map', map_apply_of_aemeasurable). ae_mem_goodSet reads them from Given. The Bridge therefore applies directly to OrdinaryFamily's AEMeasurable field and rays, with no measurable modification. The filtration must still satisfy ℱ n ≤ m0 ⊓ σ(field, receiver0).

### Part B interface = EventLower (2026-12-21T08:24Z)
- Bridge: **def EventLower k** with **trialBound_of_eventLower** and **shrinkingTrials_of_eventLower**.
- EventLower asks, per ball radius 1/(j+1), for:
  - a Markov kernel K of the rays given the field, with independent coordinates;
  - measurable injective nonzero labels jf (S-d);
  - measurable success sub-events A n with realized success ⇒ trial (S-c);
  - a filtration ℱ ≤ σ(field, receiver0) with the trial probabilities ⨆ℱ-measurable, and c ≠ 0;
  - (L1′): ∀ n, S ∈ ℱ n, eventually in m, c·P S ≤ P(S ∩ {(γ0, γ_{jf m}) ∈ A m}).
- Everything else in TrialBound is now proved: goodSet, divergence, measurability, the a.s. good-receiver clause, and the empty-Ω case.
- Remaining Part B mathematics: (L1′), plus the S-c/S-d constructions.
- (08:28Z) Board-only check route: probes/mkcombined.py concatenates the N27_1 drafts in dependency order into probes/C_N27_1.lean. That file imports only existing built tree modules (all 27 checked; none has S27Arrival in its closure) and ends with the 85 #print axioms lines. It can be checked as an extra probe (lake env lean) in the next combined ticket after b64 returns, with no tree edit.

### CORRECTION (2026-12-21T08:32Z): (L1′) must be restricted to good-geometry receivers H0
- The 08:20Z EventLower asked for c·P(S) ≤ P(S ∩ trial m) for **every** finite-information S. That is false in general. For S inside the set of receivers that do not approach (the trial hypotheses fail), successes can have probability 0.
- Fixed interface:
  - a Borel receiver set H0 with {γ0 ∈ H0} ∈ ℱ 0;
  - (L1′_H0): c·P(S ∩ {γ0 ∈ H0}) ≤ P(S ∩ {γ0 ∈ H0} ∩ trial m), eventually in m, for S ∈ ℱ n;
  - the a.s. clause now also gives γ0 ∈ H0 under the trial hypotheses.
  - The provider takes H0 = a Borel description of "approaching with the trial geometry", via the recovered (s, i) = f(record) and countable conditions. It must contain the receiver a.s. whenever the hypotheses hold.
- Proof (Bridge, no new Lévy lemma):
  - p′ = p on H0 and 1 off H0;
  - le_setLIntegral_ite gives min(c,1)·P(S) ≤ ∫_S p′;
  - setLIntegral_trialProb_eq is applied with T ∩ (G × H0);
  - ae_tsum_eq_top_of_lower then gives Σ p′ = ∞ a.s., i.e. H0 ⇒ good.
- New in Bridge: setLIntegral_trialProb_eq, le_setLIntegral_ite. ae_mem_goodSet, EventLower and trialBound_of_eventLower are updated. Probes and C_N27_1 are regenerated (87 axiom lines).
- (08:32Z) Bridge.exists_markov_of_independentOver: from OrdinaryFamily's IndependentOver, a Markov kernel K with Given and a.e. independent coordinates (N1_1.map_pair_eq_compProd + S27-free N20_0.given_kernel_congr). So EventLower's kernel input is automatic. What the provider supplies is reduced to jf (S-d), A (S-c), ℱ, H0 and (L1′_H0).
- (2026-12-21T08:33Z) S-d drafted: Record.exists_factor_of_recovers. Recovers P (markedRecord V X T) (s, i), plus T = τ∘X a.e. (exists_factor_of_recordStop), plus history = jointly measurable reading h′ on an a.s. set S of receivers, give (s, i) = g∘X a.e. with g measurable.
  - EventLower's jf: jf r := (g r).2 on the Borel set {r | ∀ n, (g r).2 n ≠ 0 ∧ (g r).2 injective} (countable conditions), and n ↦ n+1 elsewhere.
  - The only remaining S-d input is h′: the planeContinuous history reading, which equals history on admissible rays (N21_3CutNoise.planeContinuous_eq_of_admissible, N22_1MarkedRecord readers).
- (2026-12-21T08:33Z) Choosing H0 (a precise sub-interface; not a MATH QUESTION):
  - The trial hypotheses (approaching contains ∃ Flattening; isolatedIn contains closure conditions), read through (s, i) = g(receiver), define a receiver set Hyp that need not be Borel.
  - EventLower needs a Borel H0 with γ0 ∈ H0 a.s. on Hyp, and (L1′) on H0.
  - If Hyp is null-measurable for the receiver law, take H0 Borel with Hyp ⊆ H0 a.s. and H0 \ Hyp null. Then (L1′) on H0 reduces to positivity on Hyp.
  - Hyp is analytic (a projection of a Borel set over the Polish flattening data), and analytic sets are universally measurable. Mathlib has AnalyticSet but, as far as I can grep, not the universal-measurability theorem, so this is a Lib-level gap (standard descriptive set theory).
  - Alternative avoiding it: Borel inner versions of the geometric conditions (flattening charts from a countable dense family) that already imply trial positivity.

### (L1′_H0) matched to the paper (2026-12-21T08:35Z; IG.tex 11028–11116, read-only ref)
The paper's last paragraphs:
- fix the receiver;
- given field and receiver, the labels use independent coins;
- the limsup bound gives positive probability;
- the i.o. event is independent of each finite list of uniforms and compact smooth energy coordinates, since late caps miss their supports and have zero Gaussian pairing with them;
- these lists generate, so the probability is one.

The Lean data that realize this:
- **Filtration:** ℱ n := m0 ⊓ (σ(γ0) ⊔ σ(⟨h,φ_1⟩, …, ⟨h,φ_n⟩)) for a countable family φ_k of compactly supported smooth tests whose evaluations generate the Borel σ-algebra of Fld. The fields are standard Borel, evaluation-generated: N25_2.measurable_fld_iff / measurable_distOn_iff.
  - Then ⨆ ℱ ⊇ σ(field, γ0) up to the m0 cap, so hpm holds via measurable_trialProb.
  - hle holds, and {γ0 ∈ H0} ∈ ℱ 0 for Borel H0.
- **(L1′_H0):** for S ∈ ℱ n, c·P(S ∩ H0) ≤ P(S ∩ H0 ∩ trial_m) for large m. This is the paper's per-cap estimate:
  - Given the receiver, the slit-domain field is ZB-GFF + harmonic mean. This is I-b: ae_slice_gffLaw at the receiver's stop.
  - The cap-m field splits as an independent ZB part inside the radius-four cap, plus a harmonic part. φ_1..φ_n miss late caps, so the ZB part is independent of them (energy orthogonality, domain Markov).
  - The harmonic correction has energy norm O(y_m), so its TV cost is o(1) (N25_2.tv_shift_zb).
  - The local kernel (H24 localKernel / positive_of_same_kernel) transports Part A positivity (WallTrial) to cap m, with the chart (w − x_m)/y_m.
  - So P(trial_m | receiver, φ_1..φ_n) ≥ c − o(1) on H0.
- This is now the single analytic interface of Part B. Its inputs are H22 (I-b), H24 (localKernel), H25 (tv_shift_zb, Part A) and the energy-orthogonality form of domain Markov. No MATH QUESTION: each step is a paper step with a named premise.
- (08:35Z) Independence input for (L1′_H0) located in the read-only ig library: InteractingSLE.GFF.indepFun_zbExt_sub (ZB_U is independent of the harmonic part ZB_D − ZB_U; the domain-Markov decomposition) and wholePlaneModel_indepFun. Energy coordinates φ_k supported off the cap U pair to zero with ZB_U, so they are functions of the harmonic part, which is independent of the cap ZB field. The remaining analytic pieces are the energy smallness of the harmonic part on cap m (paper: O(y_m) in the C¹/energy norm) and N25_2.tv_shift_zb.
- (2026-12-21T08:36Z) drafts/N27_1Freeze.lean mul_le_measure_of_indepFun (freezing step of (L1′_H0)): if X ⊥ W and every section {x | (x,w) ∈ E}, w ∈ B, has P.map X-measure ≥ c, then c·P(W ∈ B) ≤ P(W ∈ B, (X,W) ∈ E). The per-cap estimate then has this structure: in the receiver fibre (I-b), X = cap ZB field and W = (harmonic part, energy coordinates); the independence is ig GFF indepFun_zbExt_sub; the section bound is Part A + local kernel + TV. Mathlib only (no Lib imports).
- (2026-12-21T08:37Z) Freeze.eventually_half_le_lintegral (Fatou step): fibrewise eventual bounds c·g(r) ≤ f_m(r) for m ≥ m(r) give ∫f_m ≥ (c/2)∫g eventually.
  - Assembly of (L1′_H0) from fibres: disintegrate P over the receiver; for r ∈ H0 take g(r) = Q_r(S_r) and f_m(r) = Q_r(S_r ∩ trial_m).
  - Fibre bound: mul_le_measure_of_indepFun, with X = cap ZB field and W = outside data.
  - Integrate with eventually_half_le_lintegral (constant c/2).
  - What remains for (L1′_H0) is the section bound: for each outside configuration w, success probability ≥ c under the cap ZB law shifted by the harmonic part (Part A + H24 local kernel + tv_shift_zb, energy O(y_m)).
- (2026-12-21T08:38Z) Freeze refined.
  - measure_eq_setLIntegral_section (identity): P(W∈B, (X,W)∈E) = ∫_{w∈B} P_X(E_w) dP_W. mul_le_measure_of_indepFun is now its uniform corollary.
  - Section bound via Lib N25_2Far.tv_shift_zb: TV(ZB + regular f, ZB) ≤ √(exp(energy f) − 1) for f ∈ zsSub(W).
  - Paper: cut the harmonic part off between radii 3 and 4, with energy O(y_m²) for that cap; trials read radius ≤ 3, so the shifted and cut-off laws agree on success events.
  - So the section bound is P_X(E_w) ≥ c₀ − √(exp(O(y_m²)) − 1), with c₀ the transported Part A positivity, and this is ≥ c₀/2 for m ≥ m(w).
  - Freezing identity + eventually_half_le_lintegral then give (L1′_H0) with c = c₀/4.
- (2026-12-21T08:43Z) STRUCTURAL NOTE (I-c): the 6.4 field modules reach S27Arrival.
  - Via N6_4FieldPull → N14_1Pair → N15_6 → N37_3* → S29Lifts → S28Graph → S28Returns.
  - FieldCorr also via N14_1LiftAgreement, which it uses only for lift_comp_on (a 15-line chain-rule lemma).
  - So splitting my own files is not enough. I-c must use S27-free Lib pieces, or owners must relocate small lemmas. The earlier "split FieldCorr after READY" plan is withdrawn.
  - No import cycle for b64: S27Arrival does not import S06, and N6_4Hloc's closure excludes S06.
- (2026-12-21T08:44Z) I-c S27-free building blocks (closure-checked free):
  - N5_4ActualCorridor.actual_crosscut_corridor: a Jordan corridor g(closedBall) around a crosscut of H from 0 to x, inside a given open T, with prime-end collars at both ends (∃ δ, ball ∩ H ⊆ corridor) and real contacts in prescribed neighbourhoods.
  - N5_4CorridorChart.exists_ordered_jordan_chart: a conformal bijection of the Jordan interior onto H, continuous up to the boundary minus a pole y, with 0 ↦ 0 and x ↦ positive real.
  - Also N5_4CorridorLaw, N5_4ChartInTube, N5_4ObservationGeometry, N4_1CorrA, N15_4StoppedGeometry, and my N6_4FieldMatch.
  - Route for I-c, as in the paper ("narrow Jordan corridor … prime-end collars at p, 0 … map to H from p to an artificial pole"):
    - map the slit window to H by the receiver-stop chart;
    - take a crosscut from the image of p to the image of 0, avoiding the other marks;
    - apply actual_crosscut_corridor, then exists_ordered_jordan_chart for C.f (pole = artificial pole);
    - C.a = the lift of the chart composition (Geometry.Lift);
    - the fits/matched clauses come from the collar and contact data.
  - This replaces the withdrawn FieldCorr plan.
- (2026-12-21T08:45Z) S-d labels drafted (Record): labelGood, safeLabels (recovered labels on the Borel set where they are nonzero and injective, n ↦ n+1 elsewhere), measurableSet_labelGood, measurable_safeLabels, safeLabels_ne_zero, safeLabels_injective, safeLabels_eq (under the trial hypotheses safeLabels(γ0) = i, via Injective.of_comp). With exists_factor_of_recovers, EventLower's jf := safeLabels (fun r => (g r).2) is fully constructed apart from the history reader h′.
- (2026-12-21T08:46Z) S-d h′ drafted (drafts/N27_1History.lean): historyRead (r,t) := i ↦ (planeContinuous (r i)).absolute t; measurable_historyRead (N22_1.measurable_absolute_cont + N20_0 readers); history_eq_historyRead (bounded window U ≠ ⊤ and admissible rays: Ray.history = historyRead, via N21_3.planeContinuous_eq_of_admissible and addIndex 0 = id). The whole-plane case (U = ⊤, index shift) additionally needs the index reader (N22_1MarkedRecord.historyIndex). For 27.1's ShrinkingTrials the background window may be ⊤, so that case is still open but mapped. S-d is now complete for bounded backgrounds, modulo 'all rays admissible a.s.' (RaySample/ordinary).
- (2026-12-21T08:48Z) S-d h′ for all windows: History.historyShift, historyReadW, measurable_historyShift, measurable_historyReadW, history_eq_historyReadW. The whole-plane index shift is read by N22_1.historyIndex at min(t, planeContinuous-exit time via measurable_exitTime_version), and addIndex = liftRay definitionally (measurable_liftRay). So S-d is complete modulo 'all rays admissible a.s.' (ordinary rays).
- (2026-12-21T08:51Z) S-d admissibility assumption removed: history_eq_historyReadW now needs only ∀ i, r i ∈ planeCont (planeContinuous_eq_of_mem, if_pos). ae_planeCont_of_exitLaws supplies it a.s. from Maximal's per-ray exit laws plus ExitPrescription of exitJoint (N22_1.exit_continuous). The specs come from 22.1 (N22_1RootAssembly hSpec pattern). So S-d needs no extra assumption beyond the 22.1 premise.
- (2026-12-21T08:53Z) I-c clause map for Corridor.fits (Windows.lean:117) in the 27.1 route: V = slit window (Greenian via Slice hgeo), φ : V → H the uniformizing map with φ(tip) = 0, outer = image of the actual_crosscut_corridor disk g(ball 0 1) (open ⊆ H, crosscut from 0 to x), f = φ⁻¹, obs a relatively compact subcorridor.
  * covered by actual_crosscut_corridor: outer region (open, connected as a continuous image of the ball), outer ⊆ H, the collar balls at the contacts 0 and x (the ∀ u ∈ {0,x}, ∃ δ, ball ∩ H ⊆ g(ball) clause), and the real trace ⊆ O₀ ∪ O₁ (giving contacts ⊆ the two collars).
  * covered by drafts/N27_1Escape.lean: the escape clause (corridor_escape, from φ ∘ f = id on outer, φ continuous on V with values in H).
  * still open: obs as a sub-window with compact closure and closure ∩ H ⊆ outer, the contacts' interiors containing C.x ≠ C.y (shrink obs so contacts = two small real intervals [−ε,ε] and [x−ε,x+ε]), f differentiable/injective/MapsTo (from the Riemann map of the slit window; Lib has the slit-uniformizing map N25_*? to be checked), and Lift (a continuous arg-branch of f′ on the simply connected outer region).
  * matched: needs the harmonic mean m of the slice in uniformized coordinates: m ∘ f − χ·arg f′ equals the boundary data of the actual flow word on each side. This is the content of H24/H25's local matching; the word w is read from the slit window's boundary heights (left/right values ± λ, plus winding χ·arg). The interface is recorded as I-c(matched).
- (2026-12-21T08:55Z) I-c fits drafted (drafts/N27_1CorridorFit.lean). Key simplification: outer := hWin (all of H), so every outer clause is trivial or comes from the uniformizer. fits_of_uniformizer gives (Corridor.mk hWin obs x y f a).fits V from: Greenian V; f = φ⁻¹ holomorphic, injective, H → V; φ continuous V → H with φ ∘ f = id on H; Lift H f a (exists_lift_H, via Lib N4_6LaunchLift.exists_physical_lift); obs a region with compact closure in H; x ≠ y interior contacts. obs_of_crosscut builds that obs from actual_crosscut_corridor's g: region (connected image of the ball), compact closure (⊆ g(closedBall)), ⊆ H, with 0 and x interior contacts (mem_interior_contacts, from the collar clause and IsOpen.inter_closure).
  * Remaining I-c inputs: (i) a uniformizer pair (φ, f = φ⁻¹) for the slit window V, from the Riemann map / Loewner chart of the conditioned arc. Lib's forward chart QuantumZipper.RS.fwdMap/fwdMapInv (used in N4_6PostPhys and N62_4) is the natural source. (ii) matched for the chosen word: the boundary behaviour of m ∘ f − χ a near 0 and x. Since contacts ⊆ O₀ ∪ O₁ (small collars), only the local boundary values near the tip image 0 and the target x matter.
- (2026-12-21T08:56Z) CORRECTION to the I-c fits entry above. The slit window (H − i minus the initial arc) is doubly connected, so there is no uniformizer V → H. Following IG.tex 11034–11040, f is the conformal map of H onto the paper's narrow Jordan corridor D ⊆ V from the tip p to 0 (prime-end collars at p and 0, polygonal middle). fits_of_uniformizer is replaced by fits_of_halfPlane: outer = hWin, f holomorphic, injective H → V, Lift, obs as before, and the escape clause from boundary limits q ∉ V of f near the contacts (Escape.eventually_not_mem_of_tendsto). Contacts must lie inside the real intervals that f sends to the collars on ∂V, which is why obs is chosen strictly inside. corridor_escape (left-inverse version) stays as a general lemma but is not used for 27.1.
  * Remaining I-c inputs: (i) the corridor map f : H → D with boundary limits outside V on two real intervals (Carathéodory on the Jordan corridor; the collars at p, 0); (ii) obs strictly inside those intervals (actual_crosscut_corridor with O₀, O₁ inside them); (iii) matched.
- (2026-12-21T08:57Z) I-c(map), the precise remaining geometric interface, with the S27-free Lib tools located.
  Need: a Jordan corridor D ⊆ V (V = conditioned slit window) from the arc tip p to the target, and f : H → D conformal with Lift H f a, such that for the two real intervals I_p ∋ 0 (image side of p) and I_x ∋ x (target side), f has boundary limits on I_p ∪ I_x that lie on ∂V (on the arc near p, or on the wall near the target).
  Tools: N5_4ActualCorridor.actual_crosscut_corridor (Jordan corridor around a crosscut, prime-end collars), N5_4CorridorChart.exists_ordered_jordan_chart (Ψ : D → H conformal, continuous and injective on closure D \ {pole}, Ψ(0) = 0, Ψ(x) real), N5_4InverseChart.exists_inverse_chart (SphereMap F continuous and injective on closure half with image pt '' closure D, localCoord F : H → D conformal, F ∘ pt ∘ Ψ = pt: these are the boundary limits), N5_4ObservationChart.observation_chart (for Jordan V ⊆ H with collars at 0, x: Lift with a → 0 at the collar, real boundary map StrictMonoOn).
  Gap to close: the crosscut here runs from the interior point p (arc tip, in the slit window) to the target on the wall. actual_crosscut_corridor needs a crosscut of half from 0 to x, so the coordinates must first be normalised (a Möbius/log chart around p; the paper's 'logarithmic chart'). Then the collar at p must be shown to lie along the arc, i.e. ∂V. This is the 'other mark separated, both flanks fresh' step (Lemma ordinarygeometry), which is not in Lib in this form. I record it as the isolated missing interface I-c(map).
- (2026-12-21T08:58Z) S-c analysis (the success events A n of EventLower). Lib has no measurability for Passage.trial / firstAt / signed (grep: only N1_1First, N1_1LiftAS, N1_3 mention firstAt, with no measurability). trial is ∃ s t over reals, so it is analytic at best. Plan: never measure trial itself. Take A n := {(r, ρ) | D(r, ρ) ∈ B_n}, where D is the Part A decoder (Borel, receiver-relative prefix sequence of the auxiliary ray in the receiver's local chart) and B_n is the Borel target set of Part A (first landing in the prescribed interval, fresh final arc, zero signed difference, read on decoded prefixes). The implication 'D ∈ B_n ⇒ trial' is then deterministic geometry: the same statement Part A needs for WallTrial ('X₁ ∈ B ⇒ wallSet'). So S-c and Part A share one interface, the decoder-to-event implication (I-e). This is recorded as the common missing interface; there is no separate gap for S-c.
- (2026-12-21T08:59Z) Part B cap bound, TV step drafted (drafts/N27_1CapTV.lean): tendsto_sqrt_exp_sub_one, eventually_half_le_of_tv (abstract: tv(μ_m, ν) ≤ δ_m → 0 and ν(A) ≥ c > 0 give μ_m(A) ≥ c/2 eventually, via N25_2.le_tv), eventually_half_le_of_shift (with the Cameron–Martin shifts f_m ∈ zsSub W and energies → 0, via N25_2.tv_shift_zb). Composition into (L1′_H0): the Freeze chain needs, per frozen receiver, eventually c·(conditional success) ≤ cap probability. CapTV supplies exactly that for each fixed receiver, with c/2 in place of c. Fatou (Freeze.eventually_half_le_lintegral) handles the non-uniform threshold.
  * Remaining for the cap bound: (a) the local cap kernel is the zero-boundary model plus a regular shift f_m ∈ zsSub W with energy → 0 (the paper's harmonic correction O(y_m), cut off between radii 3 and 4; Lib N25_2Far has the energy estimates for such cutoffs, tv_shift_zb's setting); (b) model positivity ν(A) > 0, which is Part A at unit scale (WallTrial for the receiver-aligned word).
- (2026-12-21T09:02Z) Cap chain composed abstractly: CapTV.eventually_ofReal_half_le_of_tv (per receiver w: eventually ofReal(c/2) ≤ cap-law(A)) → Freeze.eventually_half_mul_le_measure (hc with constant ofReal(c/2)) → (L1′_H0) per finite-information set. Remaining are the concrete inputs (a) and (b) listed under CapTV.
- (2026-12-21T09:06Z) H0 RESOLUTION, replacing the 'analytic sets / universal measurability gap' note. Define H0 := {r | ∀ᶠ m, c ≤ q m r}, where q m r = unconditioned cap-m success probability at receiver r (a measurable section probability, Freeze.measurable_sectionProb). It is Borel by Freeze.measurableSet_eventually_le (⋃N ⋂m≥N). On H0, (L1′_H0) follows: Freeze.eventually_half_mul_le_measure_H0, given 'late caps miss the finite coordinates', i.e. hlate: for each finite-information value w the section probability equals q m (ρ w) for all large m (paper: independence from finite lists of uniforms and energy coordinates). The remaining requirement, 'receivers with the trial geometry lie in H0', is the pointwise cap bound (∀ᶠ m, c ≤ q m r for good r): no measurability of approaching/isolatedIn is needed. So the open items of Part B become (i) hlate (late-cap independence, the ig indepFun_zbExt_sub pointer) and (ii) the pointwise cap bound for good receivers (CapTV + unit-scale positivity).
- (2026-12-21T09:06Z) Freeze generalized: eventually_half_mul_le_measure and _H0 now take cap-indexed fields X : ℕ → Ω → α, each independent of the outside data W (per-cap Markov independence, ZB_cap ⊥ outside, ig indepFun_zbExt_sub), instead of one X for all caps. The proof is unchanged (sections per m, Fatou over w).
- (2026-12-21T09:07Z) Freeze.eventually_le_of_H0: EventLower's hL shape for S ∈ σ(W_n), given Γ0 = ρ ∘ W_n, with constant c/2, H0 = {r | ∀ᶠ m, c ≤ q m r}, and trial m = {(X m, W_n) ∈ E m}. Hence for EventLower: ℱ n := comap W_n (an increasing finite-information family); the success events A m must satisfy {(γ0, γ_{jf m}) ∈ A m} = {(X m, W_n) ∈ E m}, i.e. the aux ray at cap m is decoded from (cap field, outside data). That is again the decoder interface I-e.
- (2026-12-21T09:10Z) EventLower assembly helpers (Bridge): comapFiltration (ℱ n := σ(W n) for increasing readings), comap_le_of_factor (hle when W n = g_n ∘ (field, receiver)), measurable_trialProb_iSup (hpm when σ(field, receiver) ≤ ⨆ ℱ). EventLower status: K ✓ (exists_markov_of_independentOver), jf ✓ (safeLabels + History), ℱ/hle/hpm ✓ (these helpers, given the finite-information readings W n), H0/hL ✓ (Freeze resolution, given hind/hlate), A and hsucc ✗ (decoder interface I-e plus the pointwise cap bound).
- (2026-12-21T09:10Z) Freeze: hX and hind are now eventual in m (∀ᶠ m, IndepFun (X m) W). This matches the paper: only late caps miss the compact supports of the finitely many energy coordinates in W n. With E m reading w only through the receiver ρ w for large m, hlate holds as an identity.
- (2026-12-21T09:11Z) I-f SOURCE FOUND. The frozen n5_4 (IGBlueprint/S05, proved via Lib.N5_4.n5_4_of_launch41; S05's closure is S27-free) gives Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)} for w.ready, OpenReading w s J r (J open, connected, ⊆ s.ray, cum reading r on J), J disjoint from the marks, r ∈ (crit k, avoid k), a crosscut a of half from 0 to J, T ⊇ a.trace open, U ∈ 𝓝 (pt 0). This is the paper's 'lattice' positivity in the corridor chart. So I-f (0 < paired k w (X₂⁻¹' B)) ⇐ n5_4 through the paired chordal marginal, once B is the decoded form of ConfinedLanding with the target reading. Remaining for Part A: I-e, i.e. (decoded ConfinedLanding in the corridor chart, plus reading r = s(λ−P) after the common-multiple shift) ⇒ wallSet (rangeAt ⊆ B(0,2), fresh, lands, wallGap 0). Axiom audit of n5_4 queued as probes/P_n5_4.lean for the next ticket: whether it is sorryAx-free decides whether Part A may cite it or must take it via the 22.1–26.1 premises.
- (2026-12-21T09:12Z) I-c(map) step: CorridorFit.tendsto_localCoord_of_continuousWithinAt. If the sphere extension F of the corridor chart (exists_inverse_chart: continuous on closure half, F ∘ pt ∘ Ψ = pt) is continuous at realPt t with finite value pt q, then localCoord F → q at t from H. Combined with fits_of_halfPlane, the escape clause now reduces to 'F (realPt t) = pt q with q ∉ V for t near the contacts', i.e. the corridor's boundary arcs over the collar intervals lie on ∂V (the paper's prime-end collars at p and 0). That is the geometric residue of I-c(map).
- (2026-12-21T09:13Z) CorridorFit.fits_of_conformal: from IsConformalBijection f H D, D ⊆ V, and the obs data, it gives ∃ a, Lift H f a ∧ (interior contacts → collar limits → fits). The I-c chain is now: actual_crosscut_corridor (D, collars) → exists_ordered_jordan_chart + exists_inverse_chart (F; f = localCoord F conformal H → D) → fits_of_conformal + obs_of_crosscut (interior contacts) + tendsto_localCoord_of_continuousWithinAt (limits). The residue is: collar boundary values q ∉ V, the D ⊆ V placement (normalisation at the arc tip p), and matched.
- (2026-12-21T09:15Z) Cap input (a), analytic half, drafted (CapTV): dirichletEnergyOn_nonneg, tendsto_energy_of_osc, exists_cut_seq (Lib N25_2.exists_cut: cap field = constant shift + regular f_m with energy ≤ K₀ s_m²; s_m → 0 gives energy → 0). With eventually_half_le_of_shift this proves the per-receiver cap bound ≥ c/2 eventually, given: the cap-local field is ZB plus a harmonic correction with oscillation s_m → 0 on ball(z,2r) (scaled caps: correction O(y_m)), and unit-scale model positivity c (Part A).
- (2026-12-21T09:15Z) Note on exists_cut_seq: it leaves a constant shift gh_m(z) (exists_cut separates the constant). For the cap correction this constant is also O(y_m) → 0. It is absorbed into the Cameron–Martin shift as gh_m(z)·φ for a fixed cutoff φ ∈ zsSub W equal to 1 on the ball, with energy gh_m(z)²·E(φ) → 0 (Lib N25_2.energy_smul). Total energy ≤ 2(K₀ s_m² + gh_m(z)² E(φ)) → 0, so CapTV applies to the full correction. To do: a lemma 'restrictDist of a constant = restrictDist of regular φ·c on the ball', once the probe confirms the CapTV names.
- (2026-12-21T09:19Z) CapTV.restrictDist_regular_congr: a regular distribution restricted to V depends only on the function on V (restrictDist_apply, coe_testIncl, regular_apply, tsupport ⊆ V). With N22_1CutCore.exists_cutoff (a C_c^∞(W) function equal to a harmonic, e.g. constant, function on V with compact closure in W), the constant from exists_cut becomes the regular shift c·φ. Remaining link: zeroSpace membership ⇒ zsSub membership (for tv_shift_zb's f).
- (2026-12-21T09:20Z) CapTV.exists_const_shift: constant ↦ regular W f with f ∈ zsSub W after restriction to V (N25_2.exists_cutoff on the constant plus restrictDist_regular_congr; zsSub's carrier is zeroSpace). Cap input (a) is now complete at the field level: correction = (regular f_m from exists_cut) + (regular of the constant via exists_const_shift, scaled by gh_m(z)), both with energy → 0. Combining two regular shifts into one uses linearity of regular, plus energy subadditivity (still to state).
- (2026-12-21T09:20Z) I-e decomposition (wallSet clauses vs decoded prefixes), from the definitions:
  * (e1) Ray.rangeAt hWin I γ = ⋃ i (geometry hWin I γ i).finiteTrace, with geometry = code (around U z) γ i mapped by translate z. If the decoder X is chosen as X y i = geometry hWin I y.1 i (the prefix curves), then (e1) is the Borel condition 'all traces ⊆ ball 0 2'. Pure set algebra once the decoder is fixed this way; the ConfinedLanding clause c.run '' Icc 0 t ⊆ T with T ⊆ ball 0 2 supplies it in the model.
  * (e2) ∃ s, Ray.fresh hWin I γ s (S25Interior): live, atPoint injective after s, avoiding the front trace. The fresh final arc comes from the paper's 'fresh final arc' event; the decoded form is 'the last prefix's final segment is simple and disjoint from the earlier traces'.
  * (e3) Ray.lands hWin I γ (realPt x): atPoint converges to x after the end times. Decoded form: prefix endpoints → x, which is ConfinedLanding's c.run t ∈ realPt '' J at the landing time.
  * (e4) wallGap k x m e 0 for b = Passage.ray hWin I γ k 0 = (logLine …).project I: ∃ j, terminalIndex x j ∧ 0 = offset + j·period k + e.select(−λ, λ−P) − m. This is the field/height bookkeeping: the paper's 'flanks read −λ, λ plus a common multiple of P … the target reads s(λ−P)'. It needs the logLine arg-lift semantics (Traversals.logLine: deck j ∘ logPath, offset −θσ − j r).
  (e1) and (e3) are routine once the decoder is fixed; (e2) is moderate; (e4) is the substantive IG step and is the true remaining core of Part A (and, through S-c, of Part B).
- (2026-12-21T09:21Z) (e1) drafted (drafts/N27_1Range.lean): measurableSet_finiteTrace_subset_ball (Borel, a countable intersection of N4_1.measurableSet_disjoint_trace over compact annuli), measurableSet_prefixes_in_ball (on prefix sequences), rangeAt_subset_ball (iUnion). With decoder = Ray.geometry, the range clause of wallSet is the Borel event 'all prefixes in ball 0 2'.
- (2026-12-21T09:22Z) e1 on MaxPair: geometry hWin I γ i = ((γ i).exitPath (exhauster (around hWin I) i)).map (translate I) (S22Data.Ray.code). Lib has no measurable_exitPath, so Part A uses e1 only through subset monotonicity (pos_of_positive), which needs no measurability of wallSet. The Borel lemmas in N27_1Range serve the Part B decoded events on the prefix space (ℕ → Curve), where the decoder output is measurable by construction.
- (2026-12-21T09:25Z) (e4) arithmetic half drafted (drafts/N27_1WallGap.lean): offset_ray (Passage.ray … k 0 has offset 0), select_sub_sign, wallGap_iff / ray_wallGap_iff: wallGap k x (e.sign·λ) e 0 ⇔ terminalIndex x (e.select 0 1), using period k > 0 (period_pos_flowing, reproved because N59_2 depends on S27). So e4 is now the pure terminal-index statement: pos → x and carried arg → arg(x−pos) + j₀·fullTurn, with j₀ = 0 (left) or 1 (right). That is the landing-with-winding content of the paper ('target reads s(λ−P)').
- (2026-12-21T09:26Z) Route: wallTrial_of_fieldRoute_ae added (hsub relaxed to ∀ᵐ x, X x ∈ B → x ∈ wallSet; final step via Lib N2_9.positive_mono_ae, imported, no duplicate). Reason: the measurable prefix decoder X comes from ProperGraph (S22Data Recovers: measurable f with f(reduceField x.2) = Ray.code x.1 a.e.), so X = geometry only a.s. Lib has no measurable_exitPath. I-e is now exactly: a Borel B on prefix space with (i) geometry y ∈ B ⇒ y ∈ wallSet [e1 done: N27_1Range; e4 reduced to terminalIndex x (e.select 0 1): N27_1WallGap; e2, e3 and terminalIndex open] and (ii) 0 < paired k w (X₂⁻¹' B) from n5_4 ConfinedLanding.

### (2026-12-21T09:28Z) Part A ray-side decoder: source identified (route R2)
- ProperGraph/ExitGraph (S22Data) are only available under PlaneGraph p (n22_1's last clause). PlaneGraph comes from n24_5 with a Ranks order, which is not among the allowed premises (22.1/23.1/24.3/25.6/26.1), and no node before 27 supplies Ranks. So **the ray-side prefix decoder must not come from ProperGraph.**
- The allowed premise n25_6 has InteriorTests k as its first conjunct. Its second clause: for properData U m, exitWindow V U, p.good with p.q = k, J = exitJoint p m V U and any exitStop τ: Conditional J (τ, absolute prefix) id (L ↦ ∀ Opening o, Nest N with o.a = lifted word, usable, unforced, chart maps the outer cap into V: o.tested N k (L.map (o.fromExit N p s))).
- Opening.tested N k J' := Equivalent J' (o.model.experiment N k) ∧ ∃ G measurable, G x.2 = x.1 J'-a.e. ∧ model agreement ∧ matching-launch agreement. Here experiment = (paired k o.word).map (segment through the inner cap edge, localField on the middle cap).
- So, conditionally on the actual absolute prefix at τ, the continuation cut at the inner cap edge (toEdge), jointly with the middle-cap field, is **mutually absolutely continuous** with the chordal model segment and field, **and** is a measurable function G of the field. This is exactly the lead's 'actual conditional joint graph'. Caps may be thin neighbourhoods of a long simple arc ('nested crosscuts close to a long simple arc'), which is the corridor of paper Lemma banktrial.
- Consequence for the route: positivity of a curve event E on (segment) under the model (n5_4 ConfinedLanding positivity, word o.word) transfers to the conditional law L.map(fromExit) by Equivalent (no field-comparison chain needed for this step). G supplies the decoder for Part B's cap events.
- Maximal ↔ exitJoint: wallLaw is Maximal for exhauster V_i, with (x.1 i, x.2) ~ exitJoint p m (V i) U, so InteriorTests at V = V_i applies to the i-th exit marginal.
- Landing and wall index (e3/e4) beyond the inner cap edge: n25_6 clause 3 (a.s. Ray.lands at x ⇒ the jump bound and Aimed data with terminalTest) constrains the winding at landing. The terminalIndex of WallGap must still be derived from Aimed/terminalTest (the α limits a and a − fullTurn at ±∞ give the index). Open.
- Next draft: (R2-a) Equivalent transfer of positivity: Equivalent μ ν → 0 < ν S → 0 < μ S; (R2-b) maximal-to-exit marginal transfer of a Conditional statement.
- (2026-12-21T09:29Z) R2 drafted (drafts/N27_1Tested.lean): pos_of_equivalent; model_eq_idLaunch (rfl); hitSet; pos_of_tested (o.tested N k J' plus a chordal confined hit > 0 ⇒ J'(fst⁻¹' hitSet) > 0, via Lib N15_4.experiment_hit_measure); confinedLanding_mem_hitSet and pos_hitSet_of_positive (n5_4's Positive chordal ConfinedLanding ⇒ hpos with K = closure(realPt '' J), T' = closure T). Remaining for R2: (i) choose the Opening/Nest from the stopped tip (usable, unforced, outer cap mapped into V_i), with o.word.ready and the closed T' disjoint from the inner edge; (ii) maximal-to-exit marginal transfer of the Conditional; (iii) from a hit of realPt '' J by the toEdge segment to wallSet (landing, fresh, wallGap/terminalIndex via n25_6 clause 3).
- (2026-12-21T09:31Z) R2 clarified. InteriorTests caps lie in compact exit windows V ⊂⊂ U (MapsTo into points V), so one cap never reaches ∂hWin. Landing comes from the **countable cap cover**: successive caps along the corridor, each in some V_i, with V_i ↑ U. Per cap, tested_decoder (drafted) gives one measurable G with (i) G(field) = actual continuation a.s. under the conditional tested law, (ii) G(model localField) = model segment, (iii) G(B.localField) = B.segment for every valid launch B matching the model on the outer cap (Launch.agreement). (iii) lets the corridor chordal launch and the actual ray share step decoders Φ_n: (prefix ↦ cap from a countable family; field ↦ G_cap(localField)). These are h10/h1s/h20/h2s of positive_of_corridor. Landing (e3) and the index (e4 via terminalIndex) are then limit properties of the decoded prefix sequence, Borel on ℕ → Curve. They hold for the chordal side with positive probability (n5_4 ConfinedLanding) and transfer via positive_of_corridor. Open technical items: measurable choice of the cap from the prefix (countable family); G per conditioning point → a fixed decoder via the lead's kernel-uniqueness route (paired graph); matchesOn for the corridor launch on each cap (boundary heights equal, from C.matched). No new mathematical premise identified so far.
- (2026-12-21T09:35Z) CORRECTION: n25_6 clause 3 has the form ∀ d valid, ∀ z ∈ H, ∀ x, ∀ᵐ y, lands at x → …. The null set depends on x, so it cannot be used at the random landing point x ∈ J (uncountable), and Aimed ⇒ fresh is not available for e2 that way. With constant data the jump term is 0, so clause 3 also says P(lands at a fixed x) = 0, which is consistent. e2, e3 and the terminal index must instead be read off the decoded cap segments: chordal segments are simple and stay in the chart's H until landing, and the n5_4 event controls the landing. These are Borel conditions on the prefix sequence that hold for the chordal side and transfer through positive_of_corridor.
- (2026-12-21T09:35Z) e4 index source: the decoded prefix curves (Curves in Sph) lose the log-lift index that terminalIndex's j depends on (Passage.ray uses deck 0 ∘ Ray.logPath, with the PlaneRay index). Premise n26_1, clause 2: for Exhausts U V and Maximal p U m V J, with Z y i = (y.1 i).exitPath (V i) (= Ray.code U y.1 for V = exhauster), Recovers (J.restrict {y | divergent U (Z y)}) Z (y ↦ i ↦ (y.1 i).index ((y.1 i).exitTime (V i))). So on the divergent event (a landing ray is divergent) the exit indices are a measurable function of the prefixes, and the decoded event B can carry the index condition. This is used with p = .flow k 0 0, U = around hWin I, m = const e.sign·λ (properData needed: Greenian, connected, 0 ∈ U, U ≠ ⊤, harmonic constant).
- (2026-12-21T09:36Z) Law.exists_index_decoder drafted from H22 + H26 clause 2 (Mathlib ae_imp_of_ae_restrict, so the divergent set need not be measurable): ∃ measurable ι : OpenPath → ℕ → ℤ with ι(Ray.code U y.1) = Ray.indices U y.1 for maximal-a.e. divergent y. So the prefix decoder can be X' = (code, ι ∘ code), and the e4 index condition becomes Borel in (code, indices).
- (2026-12-21T09:36Z) Assembly.mem_wallSet_of drafted: e1 (prefix form) + e2 + e3 + e4 (terminal-index form) ⇒ y ∈ wallSet. The remaining I-e work is to produce e2, e3 and terminalIndex x (e.select 0 1) a.s. on the decoded event.
- (2026-12-21T09:39Z) (e3) drafted (drafts/N27_1Lands.lean): lands_of_traces. fresh at s + front/geometry trace descriptions (hfront, hgeo; deterministic, to be discharged from continuity and consistency) + the decoded condition 'trace(geometry j) \ trace(geometry i) ⊆ ε-ball around w, with endTime i > s' ⇒ Ray.lands. So e3 is a trace-only event of the prefixes, given e2. Remaining for e3: discharge hgeo/hfront (Curve.ofFun trace via Lib N4_1ClosedCurveMap.trace_ofFun_closed, continuity of η with η → 0 at −∞, consistency agreement of η_i).
- (2026-12-21T09:41Z) e3 trace hypotheses discharged down to continuity and agreement: Lands.geometry_finiteTrace (hgeo from ContinuousOn of the i-th prefix parametrisation and atPoint r = η_i r + z for r ≤ endTime i) and Lands.front_mem (hfront from front continuity and agreement with the clock ray at s), via Lib N30_2Trace.trace_ofFun/trace_map/continuous_translate. Remaining deterministic inputs: (a) prefix continuity (η continuous, η → 0 at −∞: TipProps-type, a.s. under the exit laws); (b) agreement of η_n along the consistent sequence (Ray.consistent: γ(i+1).exitRay(V i) = γ i, plus exit-time identification).
- (2026-12-21T09:44Z) e3 now reduced to analytic inputs only (Lands): step_of_consistent / exitTime_mono_of_consistent / mono_step_of_consistent (from Ray.consistent alone: T_n ≤ exit time of γ(n+1) at V n, η agreement, monotone end times; no continuity needed), atPoint_eq_eta, eta_agree_of_step, atPoint_agree(_clock), and lands_of_decoded: consistency along the exhauster + prefix/front continuity + fresh at s + shrinking decoded trace differences ⇒ Ray.lands. Consistency holds wallLaw-a.s. (Maximal, H22), and continuity a.s. from the exit laws (η continuous, η → 0 at −∞).
- (2026-12-21T09:46Z) e3 continuity inputs discharged a.s.: Lands.prefixRegular_of_stopped (Lib N22_1.continuous_stopped_plane + admissibleTo.1.1 ⇒ N22_1.PrefixRegular), absolute_mem_prefixRegular, ae_prefixRegular_of_exitLaws (∀ᵐ x, ∀ i, x.1 i ∈ PrefixRegular from the exit marginals and ExitPrescription), lands_of_regular (consistency + PrefixRegular + fresh + decoded trace shrinkage ⇒ Ray.lands; continuity via Lib N22_1.continuous_prefixFun). Under wallLaw, consistency and PrefixRegular both hold a.s. (Maximal from H22, hasLawOn_maximal, exitJoint ExitPrescription). So e3 holds a.s. on {fresh} ∩ {decoded trace shrinkage}.
- (2026-12-21T09:47Z) Assembly.ae_lands_of_decoded: under maximal(.flow k 0 0)(around hWin I)(const m), a.s. ∀ s w, fresh at s + decoded trace shrinkage around w ⇒ Ray.lands hWin I y.1 w (consistency from maximal_spec, PrefixRegular from exit marginals and exitJoint_spec).
- (2026-12-21T09:48Z) R2 structure fixed: positivity must come from ONE global Equivalent (H25 clause 2 C.comparison on the corridor observation window that reaches the contacts on ℝ). Chaining InteriorTests' conditional positivity over infinitely many caps would only give an infinite product. InteriorTests' per-cap graphs G give the a.s. decoder identities h10/h1s (ray, conditional on each cap stop, then integrated) and h20/h2s (chordal, Launch.agreement for the matching corridor launch). a.s. identities chain over countably many steps. So I-c (corridor fits + matched) remains required; pos_of_tested is only used for a finite initial approach if needed.
- (2026-12-21T09:51Z) I-c(iii) drafted (CorridorFit): matched_of_limits (for constant data m₀, matched follows if near each contact the lift tends to n·2π, the contacts avoid the marks, and heights = m₀ − χ·n·2π; uses N4_1.mean_spec') and contact_turn (the lift limit n·2π along contact intervals, from my S27-free N6_4Reflect.turnRegular_of + N6_4Turn.interval_turn, for half-plane self-maps real on the contacts). Remaining for matched: choose the word w with heights m₀ − n·period k on the contacts (period = 2πχ) and compatible with n5_4's OpenReading.
- (2026-12-21T09:52Z) Matched-word arithmetic (sanity check of the whole Part A design, drafted in WallGap): heights = λ(1 + cum) on the right (forceBoundaryData), and P/λ = 2χ√k = 4 − k. So matched with m₀ = e.sign·λ and one lift turn (n = 1 right, n = −1 left) forces cum = k − 4 on the landing contacts. wall_reading_mem: k − 4 ∈ (crit k, avoid k) ⇔ 0 < k < 4, which is exactly n5_4's OpenReading window. lam_one_add_wall: λ(1 + (k − 4)) = λ − period k, the paper's 'target reads s(λ−P)'. The design is arithmetically consistent: the corridor word for the wall trial is admissible for n5_4 precisely in the flowing range.
- (2026-12-21T09:54Z) Tested.decoder_eq_of_tested drafted (lead 07:24Z kernel route, per-cap form). For a fixed measurable D that recovers the identity-launch segment from its local field paired-a.e. (the paired graph), D recovers the actual continuation a.e. under every tested law. Proof: G = D a.e. on the model experiment (Launch.agreement + hDmod, measurable diagonal since Curve is StandardBorel), then on J' by J' ≪ experiment, combined with G(field) = continuation J'-a.e. So the cap decoders can be one measurable family (D from the word-parametrized paired kernel, N2_3KK/N4_6Ident), not the per-point existential G. Overlap note: lead 27.5 board drafts LivePath.consecutive_prefix/atClock_eq_prefix overlap my Lands consistency lemmas (mine need no continuity). LiveSecants.logSecants_spec_on is the tool for the e4 terminal-index limit. At integration, choose one copy and avoid duplicates.
- (2026-12-21T10:00Z) Cap-cover pieces drafted.
  - **CapChart.cap_field_factor**: if the cap chart equals C.f ∘ g on the cap window, with g holomorphic, injective and mapping into C.obs, then the cap field is pullAdd W g (c + σ·C.a∘g) of the corridor coordinate field (Lib N4_6FieldCompose.pullAdd_comp + N29_1.pullAdd_eqOn). measurable_pullAdd_fixed (via Lib N29_2.measurable_pullAdd_chartFamily). measurable_capStep: a measurable cap index ι : Curve → ℕ, charts g i, corrections b i and measurable decoders D i give a measurable step decoder Fld V × Curve → Curve. This is the Φ n shape positive_of_corridor needs, on both sides: the chordal side through restrictField C.obs, the ray side through coordField.
  - **Tested.ae_decoder_of_conditional** (generic, via Lib N1_1.ae_of_conditional): fiberwise 'D x recovers the curve component of φ x, ν.map(φ x)-a.s., for every R-passing ν and every x ∈ A' integrates to P-a.s. along the disintegration. Hypothesis: joint measurability of (x, y) ↦ φ x y and of (x, w) ↦ D x w.
  - **Precise technical interface (not a mathematical gap)**: for the ray side, φ x y = o(x).fromExit N p x.1 y, the InteriorTests clause-2 reading. Its joint measurability in (stop data, exit pair) is not in Lib. Ingredients present: measurable_inward_of_cont (N20_0RecordMeas, the radial inward chain), measurable_exterior_pull / aemeasurable_exterior_pull (N21_2PhysicalCut, field pulls through the ray's exterior chart via a measurable code representative). Missing: measurability of toEdge (o.inv ∘ radial tip up to exitClock, Curve.ofFun) in the Radial, and of the chart localCoord(e.inv s) ∘ o.f in (s, e). Since only a.e. versions are available (code representative), the clean route is to replace φ by an a.e.-equal measurable version under the joint law and to show the fiberwise identity still holds a.e. (Given's rectangle formula extended to measurable null sets). I carry it as the named hypothesis hφ for now. [CORRECTED ~10:1xZ: in this Mathlib, Measure.map of a non-AEMeasurable map is a Dirac mass (or 0 for μ = 0), not 0, so tested does not by itself force a.e.-measurability. Unused in any proof.]
  - e2 source noted: n23_1 clause 3 gives ∀ᵐ c ∂chordal, c.Simple on the chordal side; with the decoded identity this transfers to the ray's decoded segments.
- (2026-12-21T10:04Z) Step decoders, both sides, drafted.
  - **CapChart.pullAdd_restrict_input** (a chart into O ≤ U reads only restrictField O; Lib N21_2.pullAdd_id_restrict + pullAdd_comp). **CapChart.chordal_step**: Launch.agreement read through restrictField O when the launch chart maps the middle cap into O.
  - **CapDecoders.exists_cap_decoders**: one measurable graph decoder per ready word, from proven 4.1 (Lib N4_1.agreement_graph_L3 on idLaunch). **measurable_decoder_choice** (countable index chosen measurably). **chordal_decoder_eq**: a fixed decoder D with the identity-launch graph property decodes every valid launch matching the identity launch (N4_1.agreement_common + experiment_equiv_actual_record; G = D on the identity experiment, transferred by B.exp ≪ A.exp). So the chordal side uses proven 4.1 only, with no InteriorTests.
  - **RayStep.ray_cap_step / ray_cap_step_family**: at a cap stop τ of exitJoint, with a measurable cap choice ι, a countable family O of openings (ready words, admissible on A: lifted word, usable, unforced, MapsTo into V), and the named measurability hypothesis hφ for fromExit, there are decoders D_i (the same ones as for the chordal side) such that exitJoint-a.s. on {stopData ∈ A}, D_ι(cap field) = actual continuation. Proof: H25 clause 1 (InteriorTests clause 2) → decoder_eq_of_tested per fiber → ae_decoder_of_conditional.
  - Both sides now decode with the same D_i. Remaining for h1s/h2s of positive_of_corridor: (i) the cap geometry (family O_i, nest N, the matching corridor launch B_i with chart factoring through C.f; cap_field_factor turns the ray cap field into a function of coordField); (ii) hφ; (iii) chaining over successive stops (τ_n, V_n), with the exit law of V_n and the maximal law related by n22_1's consistency (Maximal's exit marginals).
- (2026-12-21T10:07Z) hφ weakened to a.e.-measurability.
  - **Tested.ae_decoder_of_conditional_ae**: as ae_decoder_of_conditional, but φ need only be AEMeasurable for the joint law P.map (F, G). Proof: joint law = (P.map F) ⊗ₘ κ with κ = K a.e. (Lib N1_1.map_pair_eq_compProd), so the measurable version φ' agrees with φ on a.e. fiber (Mathlib Measure.ae_ae_of_ae_compProd). Each fiber's map is unchanged (Measure.map_congr), and Lib N1_1.ae_of_given finishes. **RayStep.ray_cap_step_ae** uses it.
  - **Remaining interface hφ (precise):** AEMeasurable ((x, y) ↦ (o x).fromExit N p x.1 y) for (exitJoint p m V U).map (y ↦ (stopData τ y, y)). By the a.s. identity x = stopData τ y, this reduces to AEMeasurable of y ↦ (o(stopData τ y)).fromExit N p (τ y.1) y under exitJoint, i.e. two pieces:
    - (hφ-1) y ↦ o.toEdge N (y.1.inward (τ y.1)). Ingredients: Lib N20_0RecordMeas.measurable_inward_of_cont and N20_1T.exists_measurable_tip. W1's board drafts (unverified, reserved 25.6 lane) board2/w1/downstream-25/N25_6CurveRead.lean have aemeasurable_curve_ofFun and aemeasurable_toEdge(_of_escape) for laws on Radial. These are to be used by provenance after W1's verification, not copied.
    - (hφ-2) y ↦ pullAdd N.middle.inside (localCoord (y.1.inv τ) ∘ o.f) (windowTerm − chartTerm) y.2. Ingredients: Lib N29_2.measurable_pullAdd_chartFamily (joint in field and chart parameter) and the Lib N21_2PhysicalCut code-representative pattern (aemeasurable_exterior_pull for jCoord); here localCoord (e.inv s) is needed instead of jCoord.
  - Overlap note: W1's N25_6WindowReadMeas.measurable_pullAdd_window has the same statement as my CapChart.measurable_pullAdd_fixed (different proof). At integration keep one; mine is board-only.
- (2026-12-21T10:08Z) hφ-2 at fixed time is available in Lib. N29_2ExteriorCorrection.exists_measurable_exteriorCorrection_from_trace p s gives measurable F, G : (ℝ → ℂ) → ℂ → ℂ/ℝ, causal (they depend only on η on Iic s), with F e.η = localCoord (e.inv s) and G e.η = −chartTerm p s ∘ localCoord (e.inv s) on points punctured, for generated e. Then, for o.f mapping N.middle.inside into punctured, the fromExit field at time s is pullAdd N.middle (F e.η ∘ o.f) (windowTerm + G e.η ∘ o.f) h, which is measurable by Lib N29_2.measurable_pullAdd_chartFamily (pattern: N29_2OpeningField.measurable_exterior_pullback, the s = 0 case).
  - **Design decision: countably-valued cap stops.** For each cap, use stop times with values in a countable set (dyadic times, first dyadic time satisfying the cap entry condition; on the complementary event x ∉ A and nothing is claimed). Then hφ is needed only at fixed s, slice by slice, and joint measurability follows from measurable_from_prod_countable_left. This avoids the continuity of s ↦ e.inv s. The piecewise reading φ̃ x y := if x ∈ A then φ x y else c₀ satisfies the fiber hypothesis for x ∈ A and gives the same conclusion on A.
  - The remaining pieces of hφ are routine assemblies of Lib lemmas plus W1's (reserved, unverified) radial toEdge measurability. No mathematical gap.
- (2026-12-21T10:17Z) (G2) chaining, first pieces.
  - RayStep.ae_maximal_of_exit: an a.s. statement under the i-th exit law holds for (x.1 i, x.2) under any Maximal law (its exit marginals).
  - RayStep.ray_cap_step_maximal: the cap-step identity at a cap stop of the i-th exit law, a.s. under the maximal law.
  - **(G2) precise remaining interface.** For h1s of positive_of_corridor, the ray step decoder Φ n must read the cap field through the stop's exterior chart localCoord(e.inv τ_n) ∘ o.f. That chart must be a Borel function of the previously decoded data, not of the hidden parametrised PlaneRay. The chart depends only on the hull: inv s = exteriorInverse (trace s) s, and s is the log-capacity of the hull. Lib ingredients: N21_2ChartRead.exists_measurable_chartFn (the chart as ψ ∘ hullNC) and N29_2ExteriorCorrection (F, G causal in η on Iic s).
  - Plan: let the decoded object X₁ n be the full prefix Curve in plane coordinates up to τ_n, so its trace determines the hull. Show that the chart and the correction at τ_n are Borel in that Curve (trace → hull → chart). This is a measurability statement, not a mathematical gap.
- (2026-12-21T10:18Z) (G2-chart) refined. The Lib chart reads take the hull as NonemptyCompacts ℂ (N21_3Chart.exists_measurable_chartFn s: ψ measurable with ψ K = chartFn s z K on chartSet s). The hull is read measurably from the parametrised PlaneRay (N22_1AbsoluteChartRead.absoluteHullRead s). The decoded objects are time-less Curves, so the missing link is a Borel read Curve → (NonemptyCompacts ℂ, log-capacity time s): c ↦ (closure (finiteTrace c), s(c)) for plane prefixes. Both sides compute the same function of the same decoded Curve, so the step decoders agree. Measurability only.
- (2026-12-21T10:18Z) (G3) e4 terminal-index plan. terminalIndex x j (Arrivals): pos → x, eventually in H, and Passage.arg u − arg(x − pos u) → j·fullTurn. Mechanism: for the corridor map f (real on the contacts, reflected across them by N6_4Reflect.exists_reflect), (f x − f z)/(x − z) → f′(x) ≠ 0 as z → x, so the secant-lift difference converges to a lift of arg f′(x). By contact_turn, the corridor lift C.a tends to n·2π on the contact interval. So j_ray = j_chordal + n (+ the fixed normalisation of Passage.arg), with j_chordal fixed by the chordal curve landing in H. Needed generic lemma: if a continuous real lift a of arg f on a convex domain D and f → v ≠ 0 at p ∈ closure D, then a converges to a lift of arg v. This is exactly lead's reserved, unverified 27.5 board draft N27_5AccessSecantLimit.exists_arg_limit_of_tendsto. Lib's N30_1Lift.tendsto_lift is unusable (S27 closure). I use it by provenance after verification and do not duplicate it. The exact n ↔ e.select 0 1 bookkeeping (n = ±1 for matched with m₀ = e.sign·λ vs j ∈ {0, 1}) depends on Passage.arg's normalisation (logSecants of deck j ∘ logPath + expTurn) and is to be settled when (G1) fixes the corridor orientation.
- (2026-12-21T10:30Z) **(G2-chart) closed at the statement level: new draft N27_1HullRead.lean.**
  - capacity_eq_of_reciprocalDisk: radial capacity is unique, s = t for two normalised exterior maps of one hull. Proof: Schwarz lemma (Complex.norm_deriv_le_one_of_mapsTo_ball) applied to N21_3.cmpMap in both directions, with N21_3.log_norm_deriv_cmpMap = t − s. Lib had uniqueness only at a fixed time (N21_3Uniq).
  - hullCapacity_eq / hullChart_eq: N23_1.hullChart K = exteriorInverse K s at the true capacity.
  - exists_hull_chart: one Borel G (from N23_1.exists_compact_chart) with G (K, z) = e.inv s (pt z) for every generated e, every s, and K = e.trace s. The stop time is not an input.
  - curveHull c := N23_1.traceHullRead 0 (t ↦ value (c.run (min eᵗ 1))). It is Borel (N1_1.measurable_run), and coe_curveHull shows it equals T when c.trace = pt '' T and c.run 0 = pt 0, via the auxiliary GoodRay ⟨0, 0, driver⟩ and traceHullRead_eq.
  - exists_prefix_chart_read: measurable G : Curve × ℂ → Sph with G (c, z) = e.inv s (pt z) whenever c traces e.trace s from 0. curveHull_prefixTo covers e.prefixTo s, with the start hypothesis (e.prefixTo s).run 0 = pt 0 left explicit (Lib N4_3Rep.start_ofFun needs ContinuousOn of the prefix function).
  - Consequence: the state space of the cap chain can stay Curve (the decoded prefix), and positive_of_corridor needs no generalisation. Next: Φ n (h, c) := N1_1Join.joinC (c, D_n (pull of h through G (c, ·))), with measurability from measurable_joinC, exists_prefix_chart_read and measurable_pullAdd_chartFamily with Ω := Curve.
- (2026-12-21T10:33Z) **(G1)/(G2) revised: the chain runs in chordal (obs ⊆ H) coordinates, and its chordal half is the 4.6 receiving construction.** All modules below are S27-free.
  - Decoded state X n = prefix Curve in obs coordinates, starting on ℝ. The chordal side is literal; on the ray side it is C.f⁻¹ of the ray's continuation. positive_of_corridor's Z = Curve stays.
  - Cap family (G1): N4_6IndexedCover.exists_indexed_cover. Every compact K ⊆ closed H whose real visits lie in Ioo l r fits strictly inside (nest j).inner for some j of the countable rational FlaredIndex (N4_6ReceiverIndex.nest, nest_valid). Measurable index choice: first j in an enumeration whose inner closure contains the prefix trace (measurableSet_disjoint_trace-type tests, as in N4_6ChartPrefix).
  - Step chart (G2): N4_6ChartPrefix.exists_prefix_chart. For a cap C, bank view A, simply connected V ⊆ C.inside and probe a, there is Φ : Curve → ℂ → ℂ, jointly measurable, with Φ c a conformal bijection of the a-component of localOff V A c onto the disc, normalised at a, for every c from pt 0 avoiding ∞. N4_6ChartMeas gives joint measurability and uniqueness of normalised charts. So Φ n (h, c) = joinC (c, (chart c)⁻¹-image of D_j(pull of h through (chart c)⁻¹ ∘ cap_j)).
  - Chordal step identities h2s: N4_6Ident.Restart (conditional law of the continuation (Y) given a stopping σ-algebra is paired k (u ω)) together with N4_6Receiving.ae_receiving_tests (countable family, past-measurable parameter d i, Borel tests D i) and reference_graph (one G per reference launch for all matching valid launches). N4_6RestartFamily.int_restartHyp / bd_restartHyp supply restart families at interior cuts and real landing ends.
  - Ray step identities h1s: RayStep.ray_cap_step_maximal at the same stop. The opening is o.f := (localCoord (inv s))⁻¹ ∘ C.f ∘ (chart c)⁻¹ ∘ cap_j, so the composite chart localCoord (inv s) ∘ o.f read by fromExit is C.f ∘ (chart c)⁻¹ ∘ cap_j, a function of the obs-prefix c. The radial chart enters only through o.a/chartTerm and toEdge, which hφ handles at fixed (countably valued) s by Lib reads.
  - Effect on HullRead: the radial read from a prefix curve is not needed by Φ, since the chart there is chordal/normalised. HullRead (capacity uniqueness, exists_prefix_chart_read) is kept as a utility for the ray-side opening (reading inv s from the plane prefix if stops are not countably valued). It is not on the critical path.
- (2026-12-21T10:36Z) **Chordal step identity found in Lib (h2s source); exact remaining interface (G2-id).**
  - Chordal: N4_6Restart.restartInt_of hk h41 hN hM hG : RestartInt N k G, with
    - h41 := (n4_1 k hk).1 (frozen n4_1 is proved in S04Local; add the S27-free import IGBlueprint.S04Local);
    - hM := N4_6Ident.markovInt_of_restart hk (fun w S hw hS => N4_6RestartFamily.int_restartHyp hk hw hS);
    - hG : atOpening N k .bare G, from h41 at the bare launch (N4_6Receiving.reference_graph pattern).
    RestartInt says: under coupled k w, at the hit time t of a valid PrefixStop S with unobstructed N (reword w t), localTest N k G a h t holds, i.e. G (restrictField N.middle.inside (a.active k h t)) = (a.liftedFuture t).through N.inner.edge.trace. This is the chordal step decoder in Loewner restart coordinates (chart g_t − W_t).
  - Ray: RayStep.ray_cap_step_maximal. D (fromExit field read) = fromExit curve read, a.s. under the maximal law.
  - **(G2-id), the one remaining identity per cap step.** It is purely deterministic and geometric. For the opening o with o.f := (localCoord (inv s))⁻¹ ∘ C.f ∘ (g_c − W_c)⁻¹ on closure N.outer and o.word := the restart word, on the event that the obs-prefix c of the pulled-back ray equals the chordal prefix shape:
    (fromExit N p s y).2 = restrictField N.middle.inside (active field computed from coordField C.obs C.f C.a (chi k) (R x) and c), and (fromExit …).1 corresponds to liftedFuture … .through N.inner.edge.trace under (g_c − W_c)⁻¹ and C.f.
    The field half is an additive-term identity: windowTerm N p.q p.b − chartTerm p s ∘ o.f on the ray side equals −χ·(C.a ∘ (g_c−W_c)⁻¹ + arg ((g_c−W_c)⁻¹)′) + the restart harmonic term on the chordal side. It reduces to equality of argument lifts along C.f ∘ (g−W)⁻¹, which is exactly what C.matched (I-c(iii)) and o.a = lifted ray argument encode. Plan: prove it with N4_6FieldCompose.pullAdd_comp, CapChart.cap_field_factor and N29_1.pullAdd_eqOn, with the lift equality as the one geometric input.
  - Also needed for Φ: the active field and the chart g_c − W_c as measurable functions of (restrictField obs h, c). Candidate sources: N4_6FieldRead / ChartCode / HistoryRead (to be checked).
- (2026-12-21T10:38Z) **Premise reduction.** n25_6 clause 2 is word for word the corridor comparison of n4_1 clause 2, and n4_1 is proved in S04Local (Lib.N4_1.corridor_clause; S04Local is S27-free). Route.positive_of_corridor and wallTrial_of_condRoute / _fieldRoute / _fieldRoute_ae no longer take H25; they use (IGBlueprint.n4_1 k hk.1).2. H25 is still needed for InteriorTests (clause 1) and the terminal tests (clause 3). The b65 probe P_n4_1.lean audits n4_1's axioms.
- (2026-12-21T10:39Z) New draft N27_1ChordalStep.lean (premise-free beyond 0 < k):
  - launch41_of := (n4_1 k hk).1;
  - markovInt_all N (N4_6.markovInt_of_restart + N4_6RestartFamily.int_restartHyp);
  - exists_restart_graph hN : ∃ G measurable with N4_6.RestartInt N k G (bare opening graph via N4_6.exists_atOpening, then N4_6.restartInt_of);
  - exists_restart_graphs: one such G_j for every rational flared nest N4_6ReceiverIndex.nest j.
  - Transfer to positive_of_corridor's h2s (under paired k w = (coupled k w).map (path, field), by definition): localTest uses the Stage (a.active, a.liftedFuture). These are functions of the path a.s. via the chordal stage reconstruction (N4_5CapacityRead.stage_eq_of_path_eq and 4.6's history reads). Measurable stage-from-path is the next technical piece on the chordal side.
- (2026-12-21T10:40Z) Route.positive_of_corridor_coupled: the corridor transfer with the chordal chain on Stage × HField under coupled k w (the field law via N4_1.coupled_snd'). The chordal h2s can then come straight from N4_6.RestartInt (a coupled-law statement about the stage at stops of its path), with no stage-from-path reconstruction. Chordal positivity 0 < coupled k w (X₂ ⁻¹' B) is a path event when X₂ factors through a.path, so it equals the paired-law probability by definition of paired.
- (2026-12-21T10:41Z) **Chordal h2s: precise breakdown.** Stage.active q h t = pullAdd hWin (a.unzip t) (χ·Im logDerivFwd (a.unzip t ·)) h (Restart.lean). By N21_2.restrictField_pullAdd and CapChart.pullAdd_restrict_input, localTest reads only restrictField obs h whenever a.unzip t '' N.middle ⊆ obs. Remaining pieces:
  - (P1) a measurable chordal chart read from the prefix curve: U : Curve × ℂ → ℂ and a correction κ : Curve × ℂ → ℝ, jointly measurable, with U (a.segment t, z) = a.unzip t z and κ (a.segment t, z) = χ·Im logDerivFwd … on H, for generated stages. Lib's N37_3Gm.measurable_unzip reaches S27 and reads from the stage, so it is unusable. The probe-normalised version exists (N4_6ChartPrefix.exists_prefix_chart, N4_6ChartMeas.normalized_chart_eq); the hydrodynamic chart is that chart composed with a Möbius normalisation measurable in c. This is the chordal analogue of HullRead.
  - (P2) (G2-id), the ray/chordal field identity (above).
  - (P3) admissibility and measurable cap choice: unzip_c '' (nest j).middle ⊆ obs, unobstructed (nest j) (reword w t), and j chosen measurably from c (IndexedCover + first-index selection).
  - (P4) the stops as N4_6 PrefixStops: S_n.hits and S_n.cut measurable and prefix-closed (PrefixStop.Valid), with X₂ n := S_n.cut (a.path) and X₂ (n+1) = joinC (X₂ n, unzip-image of the decoded segment).
  None of (P1)–(P4) is a mathematical gap; each is a technical construction with Lib precedent. No MATH QUESTION.
- (2026-12-21T10:42Z) **Definitive Part A cap-chain plan: 27.1 receiving = 4.6 receiving with one bank replaced by the ray.** All modules are S27-free; this is the same pattern as my 6.4 N6_4IntCompare.compare_interior_pieces.
  - (P1) resolved by design, with no hydrodynamic unzip read. N4_6ReceiverCharts.DiskCharts C A j gives Φ, Ψ : Curve → ℂ → ℂ, jointly measurable: the probe-normalised Riemann chart of the probe component of localOff (rationalWindow j) A c and its inverse, for every prefix curve c from pt 0 avoiding ∞ (exists_disk_charts). ReceiverCharts (exists_receiver_charts) adds the receive inverse P (pole rotation, opening), its continuous lift θ, and the chordal identification launch: F = postForward A a t ∘ P and arg = θ + A.a ∘ P + logTerm. Launch41 decodes every matching valid launch whatever its embed (reference_graph), so normalisation is irrelevant. The decoders are the reference graphs per rational nest and integer turn (exists_receiver_graphs), literally common to both sides.
  - Chordal side: exactly 4.6 receiving under coupled k w (Restart + ae_receiving_tests, ReceivingLaw.ae_receiving_code_agreement), as used in N6_4IntCompare.
  - Ray side: replace the second bank's restart by InteriorTests at the ray stop (RayStep.ray_cap_step_maximal). The opening is o.f := (localCoord (inv s))⁻¹ ∘ C.f ∘ P_c, o.a := the lifted ray argument, and the decoder is the same reference graph. The field identity (P2) = (G2-id) is the analogue of compare_interior_pieces' hμ: the difference of the two continued arguments, B.a − A.a + logTerm differences, tends to 0 at the tip and is an integer multiple of 2π (the turn index).
  - Adaptation needed: 4.6's Cap/BankView/localOff are set up for chordal banks. For the corridor, take the bank view of the obs-coordinate picture, A := ⟨w, pt ∘ C.f-type chart, C.a⟩ on caps inside obs, and check A.good. This is the I-c-type geometric input; whether 4.6's A.good can be met by a corridor chart is the first thing to check.
- (2026-12-21T10:43Z) **Correction to the plan above: Opening is rigid.** Opening = ⟨a : CircleWord, z, R, x⟩ (DiskWindow), a finite-parameter disk opening, so o.f cannot be chosen as C.f ∘ P_c. The ray always reads the field through localCoord (inv s) ∘ o.f, with inv s the radial exterior chart of the ray's whole hull. Consequences:
  - Common receiving map, from the ray side: E_c := C.f⁻¹ ∘ localCoord (inv_{K(c)}) ∘ o.f on N.outer. Here K(c) := slit ∪ C.f(trace c) is the ray hull in a slice (the slit is fixed per slice) and o ranges over a countable rational opening family chosen measurably from c.
  - **HullRead is back on the critical path.** exists_hull_chart reads inv_{K} as a Borel function of the compact hull K, with no stop time needed. With c ↦ K(c) measurable (Curve.map by C.f, then union with the fixed slit in NonemptyCompacts), c ↦ E_c is jointly measurable.
  - The decoder is the reference graph G of the nest for the model idLaunch (o.word), common to both sides (Tested.tested_decoder; CapDecoders).
  - Chordal side: at the matching chordal stop (prefix c), use the launch B_c := (restart word, embed fwd_c ∘ E_c, arg lift). Launch41 accepts any valid embed matching idLaunch (o.word). Then B_c.localField (restarted field) = pullAdd N.middle E_c (corr_c) (restrictField obs h) by pullAdd_comp, because restarted = h ∘ unzip_c and unzip_c ∘ fwd_c = id. The chordal unzip/fwd is needed only pointwise for this identification, not measurably. corr_c = −χ·(continuous lift of arg E_c′), which is measurable in c by the Lib lift-code pattern (N4_6 exists_normalized_physical_lift_code).
  - So the measurable reads for Φ are c ↦ E_c and c ↦ θ_c only. (P1) reduces to HullRead plus the C.f image of the prefix plus the countable opening choice.
  - (P2) = (G2-id) becomes: the ray's windowTerm − chartTerm ∘ o.f equals −χ·θ_c plus C.a-terms (coordField). It is still the arg-lift bookkeeping, now with fixed rigid o.
- (2026-12-21T10:44Z) **Chain state and Φ measurability (final form).**
  - State = plane prefix curve on both sides. Ray: X₁ n = e.prefixTo τ_n. Chordal: X₂ n = joinC (slit curve, C.f-image of the chordal prefix). Then exists_prefix_chart_read reads inv_{K} directly from X n.
  - Φ_j (h, c) := joinC (c, mapCurve (F_j c) (D_j (pullAdd N_j.middle (E_j c) (corr_j c) h))), where E_j c = C.f⁻¹ ∘ localCoord (inv_c) ∘ o_j.f, F_j c = pt ∘ localCoord (inv_c) ∘ o_j.f on K_j = closure N_j.outer, and corr_j c = −χ·θ_j c.
  - Measurability, all S27-free:
    - joinC: N1_1Join.measurable_joinC.
    - mapCurve: N42_1RecordOperations.measurable_mapCurve / N4_6RandomMap.measurable_rawImage, joint in (F ∈ C(K, Sph), c).
    - c ↦ F_j c ∈ C(K, Sph): ContinuousMap.measurable_iff_eval plus HullRead.exists_prefix_chart_read.
    - (h, c) ↦ pullAdd: N29_2ChartPullback.measurable_pullAdd_chartFamily (Ω := Curve). It needs DifferentiableOn, InjOn and MapsTo for every parameter, so set E_j c := default chart off a measurable admissible set A_j (if-then-else). Where admissibility is not Borel, use N4_6Receiving.ae_mem_of_full_section-style full sections instead.
    - θ_j: the Lib normalized physical lift code pattern (exists_normalized_physical_lift_code, used in N4_6ReceiverCharts).
    - Index choice ι(c): first j in an enumeration with c admissible for j.
- (2026-12-21T10:46Z) New draft N27_1CapStep.lean: capStepDecoder E g D F (h, c) = joinC (c, rawImage (F c) (D (pullAdd W (E c) (g c) h))). measurable_capStepDecoder proves joint measurability (N29_2.measurable_pullAdd_chartFamily over Ω := Curve, N4_6RandomMap.measurable_rawImage, N1_1J.measurable_joinC), and measurable_indexed covers a countable measurable cap choice. Caveat: the file uses the local Sph instances of N4_6RandomMap (CurveBorel.sphMetric, sph_secondCountable, PathMeasurable.sph_borel). Any later draft that states C(K, Sph) types against it must open the same local instances.
- (2026-12-21T10:48Z) **(G2-id) refined.** Φ's correction corr_c is mine to choose, so set corr_c := windowTerm_o − chartTerm_c ∘ o.f + χ·C.a ∘ E_c. The ray identity (fromExit field read = Φ's read, by pullAdd_comp / cap_field_factor) then holds by definition. Inputs:
  - chartTerm (Seeds.lean) is built from e.extLog s and e.jCoord s (the radial exterior chart) and the seed. It is readable from the hull: HullRead plus a measurable extLog/jCoord read, still to be located.
  - The opening's a must equal e.lifted ρ s = CircleWord.reciprocal (−e.U s) (−e.V s) ρ. It carries the tip angle and the force angle with their continuous winding lift, which depend on the curve, not only on the hull. Read them from the prefix curve: tip = c.finish through inv⁻¹, and the winding as a countable integer-turn index (as 4.6 indexes reference graphs by rational nest and integer turn).
  - Chordal side: B_c.localField (restarted) = pullAdd N.middle E_c (χ·(Im logDerivFwd ∘ E_c − θ_B)) h, which is −χ·arg E_c′ up to the 2π·χ·n lift ambiguity. The two corrections agree iff chartTerm = χ·arg inv′ + (strength·arg + b·log|·|) modulo lifts, i.e. iff chartTerm is the radial coordinate-change term plus the radial boundary-data term. This must be verified against the actual definitions (extLog/jCoord) and is the true content of (G2-id). It is also where the C.matched heights enter, through the windowTerm strength and the word heights.
- (2026-12-21T10:52Z) **(G2-id) RESOLVED (paper-level computation from the frozen definitions): the 25.6 ray read is the pure flow-line coordinate change of the total field.**
  Notation: F := localCoord (inv s) ∘ o.f, w := F z, j := jCoord s (so j(F z) = o.f z), σ = χ.
  - chartTerm (Seeds.lean) = a·Im Q − χ·Im L + b·Re Q + b·s − π·χ, with Q = log(w·j(w)/eˢ) and L = log(−w²·j′(w)/eˢ) (extLog branches, → 0 at ∞). Hence chartTerm(w) = (a − 2χ)·arg w + a·arg j(w) − χ·arg j′(w) + b·log|w| + b·log|j(w)| − 2πχ, modulo 2π branch constants.
  - windowTerm(z) = strength(o.a)·arg(o.f z) + b·log|o.f z| − χ·arg o.f′(z) (sameBranch lifts).
  - **strength(o.a) = p.a.** o.a = e.lifted ρ s = CircleWord.reciprocal (−U) (−V) ρ, total = ρ, so strength = χ + (2+ρ)/(2√q). Seed: A = r/fullTurn − χ and a = 2χ + A = χ + (ρ+2)·λ/(2π) = χ + (ρ+2)/(2√q).
  - Using arg j′(w) = −arg inv′(o.f z): windowTerm(z) − chartTerm(F z) = −χ·arg F′(z) − A·arg(F z) − b·log|F z| + 2πχ·n.
  - So fromExit's field read = (x.2 + g) ∘ F − χ·arg F′ + const, with g := −A·arg − b·log|·| = the seed singularity (Seed.singularity p = insertion (−A) (−b); Seed.total p h = addSing (−A) (−b) 0 h). The flow line is the flow line of the TOTAL field, as in the paper.
  - **Consequence for the chain.** In obs coordinates the ray read at stop c is the pure read through E_c of coordField (R + g) = coordField R + g ∘ C.f, plus a constant 2πχ·n(c). That is the same pure read as the chordal restart (B_c.localField with arg lift θ_B). The constant is absorbed by choosing the chordal launch's arg lift θ_B (Launch.valid only asks for a continuous lift), or by a measurable integer-turn index in Φ. So one Φ_pure decodes both sides.
  - **Requirement on the slice data (Route.wallTrial_of_fieldRoute*)**: R must be the total field R + g in V, with law gffLaw V (m + g) (deterministic shift; Lib addSing/insertion lemmas) and C.matched k w (m + g), i.e. the corridor is matched to the total mean. The I-c(iii) lemma (CorridorFit.matched_of_limits) is mean-agnostic and applies with m + g. The comparison (n4_1 clause 2) is applied at mean m + g (harmonic on the slit window V, since g is harmonic off the slit through 0).
  - No MATH QUESTION: this is consistent with the paper (flow lines of the total field h − α·arg − β·log|·|).
- (2026-12-21T10:53Z) Total-field branch note. DiskMean.insertion uses Complex.arg, which jumps on (−∞, 0], so the total mean must use a continuous branch on the slit window V (simply connected, 0 ∉ V). That is CommonGate.insertion with a Sheet log (l.log w), the frozen form. Branch choices change the mean by constants 2π·A·ℤ, absorbed by the turn index. The slice law of the regular field is Slice.ae_slice_gffLaw (gffLaw slit g); the total field's law is gffLaw slit (g + insertion-branch) by a deterministic regular shift (Lib lemma to be located).
- (2026-12-21T11:05Z) **ChartIdent (new draft N27_1ChartIdent.lean): (G2-id) in Lean.**
  - argOf_re_of_exp_eq: exp G = u/eˢ gives arg/modulus.
  - chartTerm_phase: Im Q(F w) is an arg of F(w)·w; Re Q(F w) = log‖F w‖ + log‖w‖ − s; Im L(F w) is an arg of −F(w)²/F′(w). Uses N21_3ExtLog specs, jCoord_chart, hasDerivAt_jCoord.
  - turn_const: integer turns plus continuity on a preconnected set give a constant (N4_5.isDiscrete_TT).
  - strength_lifted: (e.lifted ρ s).strength q = Seed.a, for 0 < q.
  - exists_window_chart_const: ∃ c, windowTerm − chartTerm∘F = −A·θ − b·log‖F‖ − σ·φ + c on the closed outer cap.
  - fromExit_read_eq: on the middle cap, fromExit's field part is pullAdd through F with that term (N4_6FieldRead.pullAdd_congr_on).
  - Hypotheses to discharge from usable/unforced/MapsTo: the outer closure is preconnected; o.f is continuous on it with values in puncDisc; the sameBranch specs (epsilon_spec, given a lift exists); continuous lifts θ of arg F and φ of arg F′ (to come from the slit-window arg branch and the chain rule).
- (2026-12-21T11:11Z) **OpeningLift (new draft N27_1OpeningLift.lean), plus the ChartIdent update.**
  - Admissible-family restriction: nests whose closed outer cap lies in closedBall 0 (3R). There o.f = cis a.w · (1 − w/z)/(1 − w/z̄) and o.f′ = o.f′(0)/(1 − w/z̄)², with |w/z|, |w/z̄| < 3/8 (Im z > 8R), so both ratios have Re > 0.
  - Explicit continuous lifts based at 0 give the sameBranch specs: sameBranch_f_spec and sameBranch_df_spec, with o.f′(0) of argument a.w + π/2 (argOf_deriv_f_zero).
  - f_mem_puncDisc: o.f maps H∖{z} into the punctured disc.
  - The restriction is harmless: chain steps are local at the tip, and the opening's R and z are rational parameters, chosen large relative to the nest.
  - ChartIdent now works on any preconnected S. Use S = points N.outer.inside: a component of half∖edge (Cap.valid), so connected and inside H. On the real boundary of the closed cap, o.f is unimodular, outside puncDisc. middle ⊆ outer comes from Cap.within.
  - exists_lifts_F: the lifts θ = Im Q∘F − α₁ and φ = π + 2θ − Im L∘F + α₂ exist with no topology. Any other continuous lifts differ by constants (turn_const).
  - Remaining for the ray step read: transfer the connectedness of onSphere inside (IsComp) to points inside via pt.
- (2026-12-21T11:13Z) **RayRead (new draft N27_1RayRead.lean): the assembled ray-step read.** ray_read_eq: for a usable opening with a small nest and o.a = e.lifted ρ s (the InteriorTests side condition), with q > 0, there are continuous lifts θ of arg F and φ of arg F′ on the open outer cap and a constant c such that (o.fromExit N p s x).2 = pullAdd middle F (−A·θ − b·log‖F‖ − σ·φ + c) x.2. Cap facts: connectedness (the N37_3.isConnected_points proof, copied with provenance because N37_3G1 reaches S27), points ⊆ H, and middle ⊆ outer. **Ray side of (G2-id) is now fully drafted from frozen definitions + Lib.** What remains for the common step decoder: match the chordal 4.6 read (RestartInt's localTest via Stage.active/pullAdd) against the same pure coordinate change. That is a constant-shift and lift-congruence argument (pullAdd_congr_on plus turn_const).
- (2026-12-21T11:18Z) **CommonDecoder (new draft N27_1CommonDecoder.lean): one decoder per nest for every ray step, with no dependence on the conditional law.**
  - ae_decode_ray_step: if the ray read's law J is tested on (o, N), the model ⟨o.word, id, 0⟩ is valid on N and matches the bare identity launch, and G satisfies atOpening N k .bare G (the 4.6 bare opening graph, the same G that ChordalStep's RestartInt uses), then G(read) = edge J-a.s.
  - Chain: tested.1 (J ≈ model experiment), then Launch41 for model vs idLaunch bare (equivalent experiments plus a common G″), then G = G″ a.s. on the idLaunch experiment (ae_decode_idLaunch, the converse of N4_6.exists_atOpening via localField_id/segment_id), then transfer by equivalence. Measure.map of a non-AEMeasurable map is a Dirac mass in this Mathlib, so N4_1.experiment_aemeasurable is used.
  - Consequence: the step decoder is the SAME measurable G_N at chordal steps (RestartInt) and ray steps (tested). Only the read map differs: fromExit's F and additive term vs Stage.active. The countable-family Φ needs no measurable selection of decoders.
  - New nest-family condition: o.word has no marks in Ioo outer.l outer.r (heights then agree with bare), and o.model.valid N (o.word ready; id-embed conditions as in idLaunch_valid).
- (2026-12-21T11:22Z) **ArgGrid (new draft N27_1ArgGrid.lean): the measurable chartTerm read, generic part.** gridArg g w m = Σ_i circRep_{2π}(arg g(τ_{i+1}w) − arg g(τ_i w)) is jointly measurable when g is (measurable_gridArg). For any logarithm ℓ of g along [0, w], continuous there with ℓ(0) = 0, it eventually equals Im ℓ(w) (eventually_gridArg_eq, from N21_3.eventually_sum_rep_eq with r = 2π).
  - Application, still to draft: g_Q(u) = chart(u)·u/eˢ (g_Q(0) := 1) and ℓ_Q(u) = Q(chart u) (ℓ_Q(0) := 0). Similarly g_L(u) = −chart(u)²/(chart′(u)·eˢ). Re Q(chart u) = log‖chart u‖ + log‖u‖ − s is explicit (chartTerm_phase).
  - So chartTerm(F z) is a pointwise limit of measurable functions of (prefix curve, z), via HullRead's Borel chart read. chart′ is a limit of difference quotients.
  - The one remaining analytic input is continuity of τ ↦ Q(chart(τw)) at τ = 0. It follows from tendsto Q cocompact (N21_3ExtLog) and chart = recipChart⁻¹ with recipChart(0) = 0 (N21_3Sph/Cmp).
- (2026-12-21T11:24Z) **ChartRead (new draft N27_1ChartRead.lean):** Im Q(chart w) is eventually gridArg gQ w m for w ∈ puncDisc (eventually_gridArg_Q). Includes continuity of the extended log logQ on the ball; at 0 this uses tendsto_chart_zero: chart = recipChart⁻¹ → cocompact, from N21_3Cmp (recipChart holomorphic, injective, 0 at 0) and Mathlib tendsto_inv₀_nhdsNE_zero with cobounded = cocompact. The L part (gL with chart′) is the same pattern; chart′ is a measurable limit of difference quotients. Remaining for the full measurable chartTerm read: the L analogue, and joint measurability of gQ in (prefix, u) via exists_prefix_chart_read plus the capacity read.
- (2026-12-21T11:25Z) ChartRead extended: the L part (logL, gL = −chart²·(chart′)⁻¹/eˢ, exp_logL, eventually_gridArg_L) and **eventually_chartTerm_grid**: chartTerm(chart w) = a·gridArg gQ − σ·gridArg gL + b·(log‖chart w‖ + log‖w‖ − s) + b·s − π·σ for all large m. So chartTerm∘F is a pointwise limit of functions that are measurable once chart and chart′ are read measurably from the prefix. Only measurable plumbing remains: gQ/gL jointly in (prefix, u), with chart′ as a limit of difference quotients.
- (2026-12-21T11:28Z) **ChartTermMeas (new draft N27_1ChartTermMeas.lean): the measurable chartTerm read, complete at the plumbing level.** From any measurable chart read Gc: capRead (capacity as lim log‖uₙ·chart uₙ‖), derivRead (chart′ by difference quotients) and chartTermRead (the limit of the grid formula) are measurable. capRead_eq, derivRead_eq and chartTermRead_eq identify them with s, chart′ and e.chartTerm p s ∘ chart whenever Gc(c, ·) = e.inv s on the closed disc (exactly HullRead's exists_prefix_chart_read). tendsto_mul_chart: u·chart u → eˢ from recipChart′(0) = e^{−s}. With HullRead, ChartRead and ArgGrid, the prefix-dependent read of fromExit (F, windowTerm − chartTerm∘F) is now measurable in (prefix, z), up to the opening lifts. OpeningLift gives those explicitly.
- (2026-12-21T11:29Z) OpeningLift now names the explicit lifts liftF and liftDF. RayRead adds zero_mem_closure_points (realPt 0 is on the cap frontier through the flat), sameBranch_f_eq/sameBranch_df_eq (sameBranch equals the explicit lift on the closed cap, by turn_const and agreement at 0) and windowTerm_eq (closed form). With ChartTermMeas, the whole fromExit read (F, windowTerm − chartTerm∘F) is now an explicit measurable function of (prefix, opening parameters, z). No epsilon-chosen object remains in the ray read.
- (2026-12-21T11:31Z) CommonDecoder: model_valid (o.model is idLaunch o.word definitionally, so N4_6.idLaunch_valid applies given o.word.ready) and model_matches_bare. Note that forceJumpSet always contains 0, so bare.marks = {0}. The condition used: o.word ordered and no mark location in Ioo outer.l outer.r (0 included, because forceBoundaryData counts marks at 0). ae_decode_ray_step' states the uniform ray decoder with family conditions only: ready, no locations in the flat, tested. Remaining family facts: o.word.ready for the lifted single-mark word (orientation of o.inv on the circle, and ρ > −2 for the threshold), and choosing nests whose flat avoids the location (−V's image under o.inv is ≠ 0 unless the reciprocal point sits at the tip).
- (2026-12-21T11:38Z) **OpeningWord (new draft N27_1OpeningWord.lean): o.word.ready for lifted openings, the last open family condition of the ray decoder.** On the circle the opening inverse is real and explicit: o.inv(cis(w+y)) = ‖z‖·sin(y/2)/sin(arg z + y/2) (inv_cis, through the free-variable identity inv_formula, and correct even at the pole, where both sides are 0). The pivot is 2π − 2·arg z (pivot_eq; existence from poleImage_eq, uniqueness from exp_eq_exp_iff_exists_int and |Δ| < 2π). Hence gap < pivot ⇒ location ≥ 0 and pivot < gap ⇒ location ≤ 0, which is exactly the side the word assigns. word_ready covers circle words with ≤ 1 entry and weights > −2 (ordering is trivial for ≤ 1 mark per side; ThresholdCondition sums are 0 or one weight). word_ready_lifted needs o.valid and −2 < ρ (Seed.good). Remaining family condition: no mark location in Ioo outer.l outer.r (choose nests away from the single location).
- (2026-12-21T11:39Z) OpeningWord also adds location_ne_zero (gap ∈ (0,2π), off the pivot ⇒ location ≠ 0), word_locations_outside (a flat avoiding every opening location avoids every word mark) and **ae_decode_ray_lifted**: the bare 4.6 opening graph of N decodes every tested law of a valid lifted opening (−2<ρ) whose location avoids Ioo outer.l outer.r. The ray decoder now has no open family hypothesis. The nest choice is left to the cap cover: pick the first nest of the countable family with flat inside (−|ℓ|, |ℓ|) and closed cap in closedBall 0 (3R). This needs ℓ ≠ 0, i.e. X(s) ∈ (0, 2π) strictly, which holds for generated rays at s > 0 (to be cited at assembly).
- (2026-12-21T11:42Z) **TotalField (new draft N27_1TotalField.lean): the cross-world field identity, generic part.** pullAdd_add_regular: pullAdd V f b (h + regular U g) = pullAdd V f (b + g∘f) h for conformal f, continuous b and g∘f on V, and g locally integrable on U. Built on N4_6FieldCompose.pullAdd_rule; uniqueness of the push test via QuantumZipper.CA.deriv_ne_zero_of_injOn, as in pullAdd_comp. pullAdd_total: if the ray term is t + g∘F on the middle cap, the ray read equals the pure read (term t) of the total field h + regular U g. With ray_read_eq (term −Aθ − b·log‖F‖ − σφ + c), take g := the continuous-branch total correction on the slit window, so that −Aθ − b·log‖F‖ = g∘F + const there. The remaining term −σφ + c is exactly the coordField arg-lift term. So the ray read is coordField of the total field through F, up to a constant absorbed by the turn index, matching the chordal B_c.localField form.
- (2026-12-21T11:44Z) **RayTotal (new draft N27_1RayTotal.lean): ray_read_total, the ray read as the pure read of the total field.** For any continuous argument branch ψ on the field window U (with F = chart∘o.f mapping the middle cap into U and −A·ψ − b·log|·| locally integrable on U), (o.fromExit N p s x).2 = pullAdd middle F (−σ·φ + c') (x.2 + regular U (−A·ψ − b·log|·|)), where φ is a continuous lift of arg F′. Pieces: lift_shift_const (θ = ψ∘F + const by turn_const), OpeningLift.injOn_f (Möbius injectivity on H), differentiableOn_F and injOn_F (F conformal on the middle cap, using usable: z ∉ closure outer), and TotalField.pullAdd_total. **Remaining chain inputs on the ray side:** (i) a branch ψ on the 25.6 field window U (its ExitPair window) and local integrability of log|·| and ψ there; (ii) MapsTo F (middle) (points U); (iii) the coordField form −σ·φ, where φ is a lift of arg F′, which is exactly coordField's −σ·a with a = arg-lift of F′, so the read is coordField middle F φ σ (x.2 + g) shifted by the constant c'.
- (2026-12-21T11:45Z) **Scope note on RayTotal (off the critical path).** InteriorTests' exitWindow V U has 0 ∈ points V ⊆ U, so the field window contains 0 and no global continuous branch ψ exists on U. ray_read_total applies with a per-prefix branch: ψ continuous near F(middle) (for instance θ∘F⁻¹ there and 0 elsewhere, bounded and measurable, so −A·ψ − b·log|·| is locally integrable on U). Different branches change the read by a constant shift only, because pullAdd sees the field only on F(middle). The chain itself needs no field identity across worlds: Φ applies the decoder to the read computed by world-specific measurable maps (ray: pullAdd F_c with the explicit measurable term of ChartTermMeas/OpeningLift; chordal: B_c.localField). The two worlds are linked at the level of laws, since both read laws are Equivalent to o.model.experiment N k (ray: InteriorTests clause 2 ⇒ tested.1; chordal: Launch41 for B_c matching idLaunch o.word). So RayTotal documents the paper's total-field picture but is not a chain input.
- (2026-12-21T11:46Z) **Lifted-angle readout: resolved, no prefix-curve read of U needed.** Read and decoder depend on the lift of U only as follows: o.f, o.word, pivot and F need only cis(U s) and cis(V s). windowTerm's sameBranch bases a.w and a.w + π/2 shift with the lift, so lift U + 2πn shifts the read by the constant 2πn(a − χ), which the decoder is not invariant under. However, the ray world carries U as data: the conditioning record of InteriorTests is (τ, x.1.absolute τ), and PlaneRay coordinates are measurable (Lib N22_1RayMeas.measurable_rayU/rayX/rayη). Also, Lib N21_3VisibleDecode.driverAtRecord_eq reads U from the plane record by liftInc when only cis U is stored. So the opening choice ι and the term are measurable in the ray record directly. The chordal world never needs U: its read is B_c.localField, and both worlds share only the nest decoder G_N and the law link through o.model.experiment. The earlier item 'o.a's lifted angles from the prefix (tip via c.finish, winding as integer-turn index)' is closed by this route.
- (2026-12-21T11:48Z) **AdmissibleMeas (new draft N27_1AdmissibleMeas.lean): measurableSet_mapsTo.** {ω | MapsTo (F ω) K V} is measurable for compact K, open V, F ω continuous on K and pointwise measurable in ω. It equals ⋃ₙ ⋂_{z∈D} {1/(n+1) ≤ infDist (F ω z) Vᶜ} for a countable dense D ⊆ K (exists_margin and mapsTo_of_dense; the case V = univ is handled separately). This settles the measurability of the cap-admissibility condition MapsTo F (closure outer) (points V) in InteriorTests. The other admissibility conditions are algebraic or deterministic: valid and unforced via Lib N29_2 openingReady/measurableSet_openingReady, small nest deterministic, flat avoidance from the explicit location formula. So the admissible index set for each (opening code, nest) is measurable and ι := Nat.find of the first admissible pair is measurable (IndexedCover pattern, as N29_2.measurable_openingCodeIndex).
- (2026-12-21T11:49Z) **CapEnergy (new draft N27_1CapEnergy.lean): Part B cap input (a), the energy half, complete.** energy_add_le: E(f+g) ≤ 2(E f + E g) on zeroSpace (pointwise ‖D(f+g)‖² ≤ 2‖Df‖² + 2‖Dg‖², integrability by Lib N25_2.integrable_norm_fderiv_sq). tendsto_energy_combined: E(f_m + c_m•φ) → 0 when E f_m → 0 and c_m → 0 (N25_2.energy_smul). combined_mem: the combined shift lies in zsSub W. With exists_cut_seq (f_m), exists_const_shift applied to the constant 1 (fixed φ, scaled by c_m = gh_m(z)) and eventually_half_le_of_shift, the per-receiver cap bound ≥ c/2 holds eventually, given c_m = gh_m(z) → 0 and the oscillation s_m → 0 (cap geometry, O(y_m)), plus unit-scale model positivity c (input (b) = Part A positivity at the model). **Part B input (a) is now reduced to the geometric fact gh_m(z), s_m = O(y_m).**
- (2026-12-21T11:57Z) **Edge case location 0 drafted.** CommonDecoder adds ae_decode_idLaunch_word and ae_decode_ray_step_word (any fixed ready word w). OpeningWord adds:
  - ofFn_eq_singleton, word_of_lt_pivot and word_of_pivot_lt: the single-mark opening word in closed form;
  - location_zero_of_gap (gap ∈ {0, 2π} ⇒ location 0) and lifted_ρ_eq;
  - **ae_decode_ray_lifted_right0** (gap = 0, i.e. X(s) = 2π: word ⟨[], [(0,ρ)]⟩) and **ae_decode_ray_lifted_left0** (gap = 2π, i.e. X(s) = 0: word ⟨[(0,ρ)], []⟩), through idLaunch_matches.
  So each nest carries three fixed decoders (bare, right0, left0), the class is a measurable function of X(s), and the ray decoder is complete for every lifted opening with no probabilistic hypothesis on X.
- (2026-12-21T12:04Z) Added OpeningWord.exists_edge_graphs: for −2 < ρ, each nest has the three fixed graphs (bare, ⟨[],[(0,ρ)]⟩, ⟨[(0,ρ)],[]⟩) via N4_6.exists_atOpening and N4_6.ready_one, so the decoders are fixed per (nest, ρ) and independent of the stop. Self-review fixes, all to tactic robustness with no statement changes:
  - AdmissibleMeas: rintro image membership, notMem_empty, isMinOn_iff;
  - TotalField: explicit hPi g φ;
  - RayTotal: defeq have instead of simp only;
  - OpeningWord: word_eq rfl lemma, then rw/simp instead of simp-unfolding the let;
  - CapEnergy: explicit U.
- (2026-12-21T12:06Z) **(G2-class): a precise open interface in the cap chain.** Which of the three fixed graphs applies at stop n depends on X(τ_n): bare for X ∈ (0, 2π), right0 for X = 2π, left0 for X = 0. Φ n must select it from decoded data. The frozen geometricTo gives only X s ∈ Icc 0 fullTurn (Marks/PlaneGrowth); no frozen clause excludes the endpoints at stops. Closure options:
  - (i) carry X in the decoded state. The ray side reads it from e.absolute τ_n; the chordal side from the stage word. This needs Route.positive_of_corridor with a general measurable state space instead of Curve, which is mechanical since it is my own draft.
  - (ii) prove X(τ_n) ∈ (0, 2π) at fresh cap-hitting stops. This is geometric (tip fresh ⇒ the root-side and tip prime ends differ) and needs prime-end Loewner facts absent from Lib.
  Relevant observation: 4.6 receiving's reference graphs are indexed by (flared nest, integer turn) for the words Word.one s 0 v (N4_6ReceiverCharts.exists_receiver_graphs). The chordal side therefore already sits at location 0, and aligning the ray-side class with the chordal word is part of (G2). Preferred: (i). Not a MATH QUESTION; a construction choice, recorded here.
- (2026-12-21T12:06Z) (G2-class) option (i), first piece: Route.positive_of_corridor_coupled_state is the corridor transfer with the decoded state in any measurable Z (positive_of_chain is already generic). The state Curve × ℝ (prefix, force angle) then lets Φ n select bare, right0 or left0 by the angle.
- (2026-12-21T12:07Z) **Ray-step decoder, final form: OpeningWord.ae_decode_ray_select.** For a valid lifted opening (o.a = e.lifted ρ s, −2 < ρ, e.X s ∈ Icc 0 fullTurn, which geometricTo provides) the selected fixed graph selGraph G₀ G₁ G₂ (e.X s) decodes every tested ray read a.s. The flat-avoidance hypothesis is needed only for X ∈ (0, 2π). measurable_selGraph: joint measurability in (X, h). gap_lifted': gap = fullTurn − X. With the general-state corridor transfer this closes (G2-class) on the ray side, with state Curve × ℝ. The chordal side must decode the same X; this is part of the remaining (G2) alignment.
- (2026-12-21T12:08Z) **(G2-class) refinement: the force angle in the decoded state needs a transport step.** With state (prefix, X), Φ n must output X(τ_{n+1}) from (field, prefix_n, X_n), the same Borel map on both sides. Mathematically X is transported by the Loewner flow of the decoded segment, a deterministic function of (X_n, prefix_{n+1}). So option (i) needs a Borel 'force transport' Ξ with X(τ_{n+1}) = Ξ(X(τ_n), prefix_{n+1}) a.s. on both sides. Option (ii), X(τ_n) ∈ (0, 2π) at cap stops, would remove the class entirely, after which ae_decode_ray_lifted with the bare graph suffices. Both are precise construction or geometry interfaces, not gaps. Left open; ae_decode_ray_select stays the ray-side tool for either option.
- (2026-12-21T12:08Z) (P4) stops from Lib. N4_6ClosedHit.closedHit E (hits = curves meeting E, cut = c.through E) is PrefixStop.Valid for every closed E (closedHit_valid), so cap stops are first hits of the closed caps. Recursion between stops has two options:
  - (a) state = prefix. Needs c.through E_{n+1} = joinC (c.through E_n, (tail).through E_{n+1}), curve algebra via N4_6ClosedHit.through_part and N1_1Join.joinC_part;
  - (b) state = the segment list (ℕ → Curve, padded). Avoids join algebra, but needs the hull read from finitely many traces instead of one Curve (a variant of HullRead.exists_prefix_chart_read through a finite union in NonemptyCompacts).
  Prefer (a) if through_part composes directly; decide at the drafting step.
- (2026-12-21T12:11Z) **(P4)(a) curve algebra, new draft N27_1CurveSplit.lean** (imports N1_1Pass and N1_1Join, both built and S27-free):
  - ofFun_congr_I: ofFun sees only the values on [0,1];
  - run_of_mem; run_part0: (c.part 0 t).run x = c.run (t·x);
  - part_suffix_prefix: (c.part 0 t).part v 1 = c.part (t·v) t;
  - **joinC_prefix_split**: joinC (c.part 0 s, c.part s t) = c.part 0 t for 0 < s < t ≤ 1, with 0 < Lc (c.part 0 t) and c.run s ≠ c.run t (from N1_1J.joinC_part on the longer prefix, with N1_1.part_part).
  With s = firstTime E_n and t = firstTime E_{n+1} this gives cut_{n+1} = joinC (cut_n, c.part τ_n τ_{n+1}). Remaining for the recursion: identify c.part τ_n τ_{n+1} with the decoded segment, i.e. the tail through E_{n+1}, which needs firstTime of a part.
- (2026-12-21T12:12Z) (P4)(a) remaining technical lemma, stated precisely. To identify c.part τ_n τ_{n+1} with the decoded tail segment (c.part τ_n 1).through E_{n+1}, one needs the run of a suffix: (c.part v 1).run x = c.run (v + (1−v)x) on [0,1]. Lib has this only for prefixes (N1_1.rep_part, via scale_mem_CS and clock_scale). The suffix analogue needs 'an affine suffix of a constant-speed raw curve is constant speed' (clock of the shifted raw = difference of clocks; total-variation additivity), the suffix counterpart of N1_1Stop.clock_scale. With it: part_prefix_suffix, firstTime of a suffix, and the recursion cut_{n+1} = joinC (cut_n, tail.through E_{n+1}) follow by the CurveSplit pattern. Pure curve algebra; no mathematical gap.
- (2026-12-21T12:12Z) **Correction to the 12:12Z note.** The suffix run identity (c.part v 1).run x = c.run (v + (1−v)x) is false in general. Curve.clock is Σ δ_n·V_n/(1+V_n) (Curves.lean), nonlinear in the variation, so an affine suffix of a constant-speed (CS) raw curve need not be CS, and the suffix Curve's run is a reparametrisation. The recursion must therefore use reparametrisation-invariant statements:
  - (c.part τ_n 1).through E = c.part τ_n τ_{n+1} as Curves, in the quotient;
  - Lib precedent: StrongMarkovRestart (after_part, tail_eq_part, segment_eq_part, via the clock cl and phr);
  - CurveSplit.joinC_prefix_split and part_suffix_prefix, which use only prefix reps, remain valid.
  Still curve algebra, not a gap; deferred, since it needs the StrongMarkovRestart clock machinery.
- (2026-12-21T12:13Z) **(G2) alignment check: which chordal graph is common to the ray side.** A cap flat always contains 0 (Cap.valid: l < 0 < r). So:
  - the ray-side model with a single mark at ℓ ≠ 0 off the flat matches bare (CommonDecoder.model_matches_bare);
  - 4.6 receiving's reference word Word.one s 0 v has its mark at 0, inside every flat. It does not match bare, and its graphs (exists_receiver_graphs) decode only the X ∈ {0, 2π} ray class (right0/left0, after the turn index).
  Consequence for the 10:42Z plan: in the generic class the common graph is the bare restart graph. The chordal side then needs its stage word's marks off the flat at the matching stop, which is the plain 4.6 restart graph via N4_6.exists_atOpening, not the receiving one. So the chordal stops must be chosen, like the ray nests, with the chordal force-point locations outside the outer flat. Recorded as a constraint on the cap cover (P3); not a gap.
- (2026-12-21T12:13Z) CommonDecoder.idLaunch_matches_bare: the word-level form of model_matches_bare (any ordered word with no mark in the outer flat matches bare on the nest). model_matches_bare is now a one-line corollary. This is the chordal-side tool for the (G2) alignment constraint: chordal stage words with force-point marks off the flat are decoded by the same bare graph as the generic ray class.
- (2026-12-21T12:14Z) Pre-compile robustness sweep over all 46 drafts:
  - 13 closings of the form 'rw [...]' then 'rfl' became 'try rfl' (ChartRead 3, Decoder 1, Fields 1, Lands 2, Route 6). rw closes reducible-rfl goals itself, so a following rfl would error with 'no goals'.
  - 5 'field_simp' then 'ring' became 'try ring' (ChartIdent 1, OpeningLift 3, WallGap 1).
  No statement changed. C_N27_1 regenerated (85 imports, 362 axiom lines).
- (2026-12-21T12:17Z) (P4)(a) suffix lemma, Lib entry points located for when it is drafted:
  - N1_1LiftCut.after_part and StrongMarkovRestart.after_part: c.after (c.part 0 τ) = c.part τ 1 when 0 < Lc c, so the PrefixStop tail is the suffix part;
  - N15_1Back.run_ofRaw_Phi: (ofRaw p).run (Phi p t) = p t;
  - N15_1Back.firstTime_ofRaw (singleton targets), N4_3Rep.Phi_surj and Phi_mono: the clock reparametrisation Phi transports first hits.
  Plan: write the suffix c.part τ 1 as ofRaw of the raw suffix, take first hits of closed E through Phi (generalising firstTime_ofRaw from {x} to closed E), and get the prefix of ofRaw p up to Phi p t₀ as the ofRaw of the raw restriction. Deferred until b65 gives compile feedback on CurveSplit, since this is about 100 lines of reparametrisation algebra.
- (2026-12-21T12:17Z) CurveSplit.firstTime_ofRaw_set: the first hit of any set E of ofRaw p is Phi p t₀ when t₀ is the first raw hit. It mirrors the proved Lib N15_1.firstTime_ofRaw, with import N15_1Back (built, S27-free). First step of the suffix plan.
- (2026-12-21T12:20Z) CurveSplit step 2: continuous_Phi, and **part_ofRaw_Phi**: (ofRaw p).part 0 (Phi p t₀) = ofRaw (scaleRaw p t₀) when the clock of p at t₀ is positive. Proved via N6_3.ofRaw_comp_mono (built, S27-free) with ψ u = Phi p (t₀u)/Phi p t₀, plus N1_1.rep_ofRaw_Phi and N1_1.part_eq_scale. Remaining suffix steps: write c.part τ 1 as ofRaw of the raw suffix (ofFun_eq_ofRaw), get the raw first hit (closed E ⇒ min exists), and match ofRaw (scaleRaw q σ₀) with c.part τ τ' via ofFun_congr_I.
- (2026-12-21T12:22Z) **(P4)(a) stop-to-stop recursion drafted: CurveSplit.through_join.** c.through E₂ = joinC (c.through E₁, (c.after (c.through E₁)).through E₂), where:
  - τ = c.firstTime E₁, and E₂ is not met on [0, τ];
  - σ₀ is the first raw hit of E₂ by the suffix (exists_first_raw, for closed E₂);
  - nondegeneracy: positive clocks, and τ < T with c.run τ ≠ c.run T.
  Supporting lemmas:
  - suffixRaw and part_suffix_eq: c.part τ 1 = ofRaw (suffixRaw c τ);
  - firstTime_ofRaw_set and part_ofRaw_Phi: through the clock reparametrisation Phi;
  - through_suffix: (c.part τ 1).through E = c.part τ (τ + (1−τ)σ₀);
  - firstTime_eq_suffix;
  - N1_1.after_part (N1_1LiftCut, built, S27-free): PrefixStop tail = suffix part;
  - joinC_prefix_split.
  So the chain state is X(n+1) = joinC (X n, decoded segment) with the segment the tail's first-hit cut. 88 imports, 372 axiom lines.
- (2026-12-21T12:24Z) CapStep.capStepDecoderX and measurable_capStepDecoderX: the cap step with state (prefix, force angle). The decoder D : ℝ × Fld W → Curve reads the angle (OpeningWord.selGraph via measurable_selGraph), and the next angle Ξ is an explicit measurable input (the open force transport). Joint measurability proof mirrors measurable_capStepDecoder. With Route.positive_of_corridor_coupled_state, the (G2-class) chain is assembled modulo Ξ.
- (2026-12-21T12:25Z) **(G2-class) Ξ, precise form from the frozen definitions.** The frozen model has no ODE axiom for X. Marks.oldPoint is the radial boundary flow g′ = cot((g + U)/2) of old boundary angles, and coherentTo makes the cut (= fullTurn − X) stay on its side of every flowed old point. Lib derives HasDerivAt e.V (cot (X/2)) where X ∈ (0, 2π) (N21_3InteriorDerivative.hasDerivAt_force_of_interior, from coherence). So Ξ is the boundary-flow solution operator: X(τ_{n+1}) is obtained from X(τ_n) by the flow driven by U on [τ_n, τ_{n+1}]. U on that interval is the decoded segment's Loewner driver; on the ray side it is readable from records (N21_3VisibleDecode.driverAtRecord_eq), on the chordal side it is the stage driver. The open part: a Borel solution operator for the flow in (initial angle, driver path), including the boundary behaviour at X ∈ {0, 2π} (passiveTo/canonical clauses). Capped by the same alternative (ii): avoid endpoints at cap stops.
- (2026-12-21T12:26Z) **h1s map-back identity, plan (next drafting target after b65 feedback).** The decoded opening-coordinate segment is the first component of fromExit: o.toEdge N (e.inward s) = ofFun (t ↦ pt (o.inv (r.tip (exitClock·t)))). PlaneGrowth.step gives e.inv s (pt (r.tip t)) = pt (e.η (s+t)), and o.f ∘ o.inv = id on the disc, so mapping back by q ↦ e.inv s (pt (o.f (value q))) (the CapStep map-back F c through HullRead's G (c, ·) composed with o.f) gives ofFun (t ↦ pt (e.η (s + exitClock·t))). This is the plane segment between the stop s and the inner-edge exit. It equals tail.through E_{n+1} with E_{n+1} = image of the inner edge as Curves, through one monotone reparametrisation, since e.path uses the log-time clock t ↦ η(log(t/(1−t)))): N6_3.ofRaw_comp_mono plus CurveSplit.through_suffix. With through_join this yields h1s: X(n+1) = joinC (X n, mapped segment) = capStepDecoderX (…) (field, X n) a.s. under the n-th exit law (RayStep.ray_cap_step_maximal for the field read, OpeningWord.ae_decode_ray_select for the segment).
- (2026-12-21T12:30Z) **New draft N27_1MapBack.lean (map-back of decoded segments).** trace_ofRaw_subset (trace of ofRaw p ⊆ K when p stays in K; Phi_surj plus run_ofRaw_Phi). imageRaw f p hp. ofRaw_rawImage: ofRaw (rawImage f (ofRaw p)) = ofRaw (imageRaw f p hp); rawImage maps the constant-speed representative, and rep_ofRaw_Phi plus N6_3.ofRaw_comp_mono undo the clock. ofRaw_rawImage_ofFun: the same for ofFun g given a matching raw q. mapBack_tip: e.inv s (pt (o.f (o.inv (r.tip t)))) = pt (e.η (s+t)) via OpeningLift.f_inv and PlaneGrowth.step's second clause. Also OpeningLift.poleImage_ne_zero and f_inv (o.f ∘ o.inv = id off poleImage). Remaining for h1s: (i) a raw q for o.toEdge N r (continuity of the tip; diskGenerated ContinuousOn of the radial inverse, and Radial tip continuity); (ii) a K ⊆ Sph compact containing the opening-coordinate segment, with the map q ↦ e.inv s (pt (o.f (value q))) continuous on K (Extended gives ContinuousOn on closure disc; o.f maps the inner window into the disc and is continuous off star z); (iii) tip ≠ poleImage, which holds because o.inv (tip) is a finite plane point; (iv) identification with tail.through E_{n+1} through the log-time clock of e.path (N6_3.ofRaw_comp_mono).
- (2026-12-21T12:41Z) **New draft N27_1PrefixState.lean (written after b65 was submitted; not in b65's C_N27_1).** The cap chain's state invariant Inv e s c := c.trace = pt '' e.trace s ∧ c.start = pt 0 ∧ c.finish = pt (e.η s). Base: inv_prefixTo, via N23_1.prefix_trace_eq, start_ofFun/finish via N30_1PrefixParts.continuousOn_prefixParam. Step: state_step, Inv e s c → Inv e t (joinC (c, e.portion s t)) for s ≤ t. Uses trace_joinC/start_joinC/finish_joinC (an adaptation of N42_1JoinGeometry.trace_join, which is not S27-free) and the portion facts (trace = pt '' η '' Icc s t, start, finish). inv_read feeds HullRead.exists_prefix_chart_read. With MapBack.mapped_toEdge (decoded segment ↦ u ↦ pt (η(s + (T u)₊)), which equals e.portion s (s+T) on [0,1]), the chain state stays a valid prefix with the true stop chart at every cap. Remaining for h1s: the K/F construction (compact K containing the edge curve; F continuous on K), and the u ↦ (T u)₊ = T u identification on [0,1].
- (2026-12-21T12:44Z) **New draft N27_1MapBackCode.lean (not in b65): the CapStep map-back is measurable and correct.** exists_mapBack_code: for a compact K of finite closed-upper-half-plane points, there is a measurable F : Curve → C(K, Sph) with F c x = e.inv s (pt (o.f (value x))) on every valid prefix c (trace = pt '' e.trace s, run 0 = pt 0). It comes from HullRead.exists_prefix_chart_read's jointly measurable G and the Lib N4_6ChartCode.exists_continuous_code (a measurable code agreeing on every continuous fibre, so the set of valid prefixes need not be measurable). Fibre continuity on valid prefixes uses Extended of the true exterior inverse (N74_1Ray.atTip_of_generated) and the new OpeningLift.norm_f_le_one / continuousAt_f (o.f maps the closed upper half-plane into the closed disc and is continuous there). mapBack_code_portion: on a valid prefix, the cap map-back of the decoded edge curve is e.portion s (s + exitClock). With PrefixState.state_step, the chain step X(n+1) = joinC (X n, mapped segment) keeps the prefix invariant. **(G2-meas) map-back interface: CLOSED.** Remaining side conditions per cap: K ∋ edge points (bounded nest geometry), tip ≠ poleImage (finite plane points), positive edge length hL.
- (2026-12-21T12:45Z) **New draft N27_1CapStepState.lean (not in b65): the deterministic half of h1s.**
  - capStep_valid: on a valid prefix (PrefixState.Inv) whose decoder reads the true edge curve, capStepDecoder appends e.portion s (s + exitClock) and the result is valid at s + exitClock.
  - chainState e τ: the actual chain state, prefixTo (τ 0) followed by the joins of the portions between consecutive stops.
  - inv_chainState: the state is valid at every stop, for monotone stops.
  - chainState_succ: chainState (n+1) = capStepDecoder … (h, chainState n), given τ (n+1) = τ n + exitClock, the decode identity hD and the per-cap side conditions (tip ≠ poleImage, edge points in K, positive edge length).
  - The remaining (probabilistic) half of h1s is hD a.s. at each n: the cap's pullAdd read of the coordinate field at the actual state equals the field seen by OpeningWord.ae_decode_ray_select / RayStep.ray_cap_step_maximal. The chart family E c is read by HullRead and the stop-chart term by ChartTermMeas, under the n-th exit law.
- (2026-12-21T12:47Z) **New draft N27_1CapRead.lean (not in b65).** capChart Gc o c := chartRd Gc c ∘ o.f and capTerm Gc o N p c := windowTerm − chartTermRead Gc p c ∘ o.f are the prefix-only cap reads (measurable in (c, z) by ChartTermMeas). capRead_eq_fromExit: on a valid prefix (Gc (c,·) = e.inv s on the closed disc, reciprocalDisk), pullAdd N.middle.inside (capChart …) (capTerm …) h = (o.fromExit N p s (e, h)).2. It uses N4_6FieldRead.pullAdd_congr_on, chartRd_eq, chartTermRead_eq and OpeningLift.f_mem_puncDisc, given that the middle window lies in H and avoids o.z (from usable). So in CapStepState.chainState_succ, with E := capChart Gc o and g := capTerm Gc o N p, the hypothesis hD is RayStep.ray_cap_step_maximal's conclusion D (fromExit.2) = fromExit.1 (= o.toEdge N (e.inward s)) read at the actual chain state. **h1s is now reduced to the RayStep a.s. decode plus the per-cap side conditions.** Remaining open: (G2-class) Ξ / X-interior, (G2) chordal alignment for h2s, and I-e e4.
- (2026-12-21T12:49Z) (G2-class) check: Seed.flow k 0 0 has ρ = 2 − k + fullTurn·0/lam k = 2 − k, which is nonzero for k ≠ 2, so the lifted opening's force mark carries weight and its location (set by X(τ)) matters. The alternative 'zero-weight mark, X irrelevant' does not apply. Interface unchanged.
- (2026-12-21T12:50Z) Per-cap side conditions, partly discharged (drafts, not in b65):
  - OpeningLift.one_lt_norm_f: o.f maps the open lower half-plane minus z̄ outside the closed disc.
  - OpeningLift.im_inv_nonneg: o.inv maps the closed disc minus poleImage into the closed upper half-plane.
  - MapBack.tip_norm_le_one: the tip of a valid infinite-life radial path is in the closed disc (diskGenerated ContinuousOn plus BijOn, image_closure).
  - MapBack.edge_mem_upper: edge points are finite closed-upper-half-plane points.
  Hence MapBackCode's condition hKH holds for K := pt '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ R} (compact). Still open per cap: the bound ‖o.inv (tip)‖ ≤ R before the exit (nest geometry: the opening-coordinate curve stays in the closed inner window until it first hits the inner edge); tip ≠ poleImage (for t > 0, |tip| < 1 = |P|; at t = 0, tip = cis(W 0) ↔ opening point 0 ≠ ∞); and positive edge length.
- (2026-12-21T13:32Z) **New draft N27_1CapTrap.lean: per-cap side conditions (R bound; tip ≠ poleImage before the exit).**
  - mem_closure_of_isPreconnected: a continuous path in the closed upper half-plane on a preconnected parameter set, off the edge, that meets the closed cap once stays in it. It is a clopen argument in the parameter subtype. The local step (local_mem_closure) uses only the component clause IsComp (half \ edge.trace) (onSphere inside) of Cap.valid: a small half-disc off the edge meets the component and so lies in it.
  - exists_norm_le_of_pole: pole ∉ closure gives a bounded closed cap (OnePoint.hasBasis_nhds_infty).
  - tendsto_norm_inv: ‖o.inv v‖ → ∞ as v → poleImage.
  - trap / before_exit: up to and including the exit clock, the radial tip never meets the pole image. The first hitting time t1 would be approached from the left with the curve bounded in the closed cap while the norm blows up. The opening-coordinate curve also stays in the closed inner cap.
  - bound_before_exit: ∃ R, the edge points are in pt '' {0 ≤ im, ‖·‖ ≤ R}, MapBackCode's K.
  - Initial data: inv_cis_w (o.inv (cis a.w) = 0), cis_w_ne_poleImage (Im z > 0), and tip_zero (r.tip 0 = cis (r.W 0), Lib N20_2.radialTip_time_zero). For the inward radial at a stop, r.W 0 = w s, and o.a.w = w s by the lifted opening, so bound_before_exit_of_start applies.
  - **Remaining:** MapBack's hne is stated ∀ t. It must be weakened to t ≤ exitClock: edgeRaw only reads [0, exitClock], so the domain of continuous_edgeFun becomes u ∈ I. The positive edge length hL is also still open; it needs the exit to occur. Route: the radial hull approaches 0 (the Schwarz bound from deriv g 0 = eᵗ), o.inv 0 = o.z ∉ closure(inner), so by the trap the edge is hit; the curve starts at 0, which is not on the crosscut edge, so the hitting time is positive.
- (2026-12-21T13:40Z) **CapExit (new draft): positive edge length hL closed.**
  - exists_tip_lt: if the radial tips stayed outside ball 0 δ, that ball would lie in every radial domain (a component of D minus the tips). The Schwarz bound for g_t (g_t 0 = 0, |g_t' 0| = eᵗ, g_t into D; holomorphy from the univalent inverse, as in Lib N20_1.radialDomain_ne_D) would give eᵗ ≤ 1/δ for all t.
  - exit_mem: if the curve never hits the edge, the trap keeps it in the compact closed cap, so the radial tip stays in o.f(closed cap). That set is compact and misses 0, because o.f w = 0 only at w = o.z ∉ closure(inner). This contradicts exists_tip_lt. Then sInf ∈ closure of the hitting set, the curve is continuous at the exit clock (no pole there, by the trap), and the trace is closed.
  - edge_clock_pos: edgeRaw 0 = pt 0 ∉ edge (crosscut: openTrace ⊆ half, endpoints l < 0 < r), and edgeRaw 1 is on the edge, so N15_1.clock_pos_of applies.
  - **All per-cap side conditions of h1s are now drafted.** h1s remaining: the a.s. decode identity hD at each chain step (RayStep.ray_cap_step_maximal under the n-th exit law), plus the stop data: o.z ∉ closure(inner), and r.W 0 = o.a.w (the lifted opening at the stop, o.a = e.lifted ρ s, so o.a.w = −U s, against (inward s).W 0 = w s; to be matched at assembly via the frozen inward definition and CircleWord.reciprocal).
- (2026-12-21T14:03Z) **(G2-class) stop data, refined after a Lib survey.**
  - The stop opening o has o.a = e.lifted ρ s = reciprocal (−U s) (−V s) ρ; V = U + X. o.f depends only on cis(−U s). The decoder (OpeningWord) depends on X s only through its class (bare/right0/left0) and through the cap-cover choice, since the word location o.inv(cis(−V)) must avoid the outer flat.
  - **(1a) Tip angle: closable from Lib.**
    - Lib N24_5K.eta_eq_of_path: the path determines η, via RawPrefixMatch.exists_match and capacity uniqueness (N24_5Ray.exp_le_of_reciprocalDisk).
    - Lib N24_5J.U_eq_of_eta: η determines U, via the radial Loewner field of the inward chain at time 0 (step clause, DiskSol, radQ_inj).
    - Both are whole-path statements; I am writing the prefix versions (N27_1TipRead, N27_1PrefixPath).
    - The Borel reader then comes from Lib N22_1DecodedFiberRead.recovers_of_decoded_conull_fiber_unique, which turns pointwise uniqueness on a conull set into a reader. No explicit Borel construction is needed.
    - Residue: the exact real U s (not only cis) needs the normalization U 0 = fracTurn(U 0) inside the prefix, i.e. s ≥ 0. For s < 0 only cis(U s) is determined, and the integer turn must go into the 4.6-style turn index.
  - **(1b) Force angle.**
    - Frozen PlaneRay imposes no equation on X. Under the laws, ρ ≠ 0 for flow seeds (ρ = 2 − k), and X is the GoodGap solution driven by the centre innovation (Lib N22_1AbsoluteInnovationReader, N22_1TruncatedInnovationUnique). Uniqueness given the initial record plus the innovation is in Lib.
    - Still open: uniqueness of X given (U, X at the previous stop) or given the path.
    - Regime split: avoid q ≤ ρ ⇔ k ≤ 8/3. There, Lib N29_1RadialInterior.ae_injective_rayLaw_of_avoid and N23_1SimpleLift.ae_simple_lift_of_avoid give an injective ray and an interior radial tip a.s., which should yield X ∈ (0, 2π) for t > 0, i.e. option (ii).
    - For 8/3 < k < 4 the force point is hit. A plausible route at cap stops: the tip at a cap stop lies on the open inner edge or at its two fixed flat endpoints. Fixed boundary points are a.s. not hit (n23_1 last clause, radial form). So the tip is a.s. off the boundary at the stop, and X(τ) ∈ (0, 2π) there needs the link "X ∈ {0, 2π} ⇒ tip on the boundary". That link is not in the frozen definitions; candidates are coherence and GoodGap.
    - Recorded as the precise residue. Not a MATH QUESTION: this is construction, not a suspected error.

## 2026-12-21T14:17Z — (1b) force transport: reduced to the a.s. integral form
- **The interior-only argument was not enough.** The first version, ForceUnique (derivative comparison on intervals with X interior), would need X interior at every time, and that fails in the hitting regime.
- **The integral form is.** N27_1ForceUniqueAE uses V(s+t) − V(s) = cotInt (X(s+·)) t plus noCollisionTime, i.e. X interior for a.e. time only.
  - V_le_of_integral: let D = V′ − V. Take s* = sup{D ≤ 0} on [0, r]. On (s*, r] we have D > 0, so X′ > X (same U), so cot(X′/2) − cot(X/2) < 0 at a.e. time (both interior a.e.). The increment of D over [s*, r] is therefore ≤ 0. This contradicts D(r) > 0 ≥ D(s*).
  - Boundary touches X ∈ {0, 2π} cost nothing: they form a null set of times.
  - X_eq_of_prefix_integral: with TipRead.U_eq_of_prefix (s + T ≥ 0), the path up to s + T plus X(s) determines X on [s, s + T].
- **N27_1ForceReader.recovers_force (b74 candidate):** a Borel Ξ with X(S₂) = Ξ((prefix S₁, prefix S₂), X(S₁)) a.s. This uses N22_1.recovers_of_decoded_conull_fiber_unique.
  - The good set asks for: generated, PrefixRegular, normalized, S₁ ≤ S₂, 0 ≤ S₂, X and V continuous, and the integral form with noCollisionTime on [S₁, S₂].
- **What remains of (1b) is a law statement:** the integral form a.s. on the chain's stop windows. The Lib supply is in the 22.1 lane, which is a premise and not mine to duplicate:
  - N22_1.absolute_force (AbsoluteExitLaw with ρ ≠ 0 (uu p ≠ 0), centre law = volume, plus explicit radial test data a/f/g on puncPlane);
  - N22_1.modes_force_localization (martingale form);
  - N22_1.force_of_rational_horizons (horizon exhaustion);
  - N22_1.absolute_completed_gap (gives GoodGap once the integral form holds).
- **ρ = 0 (k = 2) goes another way.** Marks are passive there: PlaneRay.passiveTo makes the cut follow its old-point image. This is a separate pathwise uniqueness, not handled here.
- The regime split from 14:03Z (avoid vs hitting) is no longer needed for (1b): the integral form covers both.
