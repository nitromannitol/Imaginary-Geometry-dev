# NearTop k: decomposition into analytic inputs (C1 board, 2026-12-21T08:11:51Z)

Target (N8_2Root.NearTop): for valid w with top < 0 and c n → ∞ beyond its steps, and every ε > 0, eventually
  Near ε ε ((directWalkLaw k .left (w.changeTop (c n))).map snd) ((directWalkLaw k .left w).map snd).
Then topCore_of_near (with the exact 7.3 premise) gives TopCore, and n8_2_of_core gives 8.2.

## Top-level reduction (board: N8_2Down; audit: audits/AuditRoot82.n8_2_body_check_down)
8.2 = n8_2_of_core with:
- N73 = frozen 7.3;
- PassesMeasurable k (N1 N7_3OnePass.aemeasurable_bothPasses);
- topCore_of_near (nearTop_of_records hmeas hdown hrec), where:
  - DownGiven k u (open measurability input): Given ((passWord k .left u).field k) (upData k u) (downward arc)
    (downKernel k). Here downKernel k r = ((passWord k side rem).field k).map (downRead k r), and
    downArc_eq (rfl) shows the downward arc is downRead of (end data, noise). Board proof: downGiven_of_measurable
    derives DownGiven from N73 (fresh clause 2) and Measurable (fun z : UpData × HField => downRead k z.1 z.2), via
    given_comp_pair_ae (a.e. records through AEMeasurable.mk + RMk.given_congr) and given_congr_kernel. The remaining
    measurability premise is joint measurability of the downward reading.
  - RecordNear k (open analytic input): ∀ ε>0, eventually there is a probability coupling J of the two upward end-data
    laws and a measurable G with J Gᶜ ≤ ε/2 and Near ε (ε/2) (downKernel k l.1) (downKernel k l.2) on G.
    The kernel is the same function for both walls, so C3-C6 compare downKernel at matched end data.
- Published support for C3: IGBlueprint/Lib/N8_2Kernel.lean (namespace IGBlueprint.Lib.N8_2): kernel_uniform
  (Carathéodory kernel theorem from Leo's library + External Pommerenke Cor. 2.4).

## Assembly (generic, proved on the board: N8_2Prox.near_of_given)
- Ω = HField; P = (passWord k .left w).field k; P'_n = the same for w.changeTop (c n).
- Record F = up-pass end data (endHistory, side, remaining); observation D = downArc (bothPasses).2.
- K, K'_n: conditional laws of D given F. Their source is 7.3's second fresh clause (exact premise N73):
  noise | (endHistory, side, remaining) ~ (passWord k side remaining).field k. D is a measurable function of
  (record, noise); the retained-chart reading is N1's N7_3OnePass machinery (aemeasurable_bothPasses).
  Generic piece G1 is done on the board as N8_2Prox.given_comp_pair. From Given P F N K₀ and a jointly measurable Φ it gives
  a Markov version κ of K₀ and Given P F (Φ(F, N)) (x ↦ (κ x).map (Φ(x, ·))), via N1_1.map_pair_eq_compProd and
  Kernel.measurable_kernel_prodMk_left.
- J_n: coupling of the record laws P'_n.map F'_n and P.map F, with a measurable matched set G_n:
  - C1, fixed marked prefix coupling. The up pass of the changed wall uses passWord (changed) = the original
    left marks (the fixed marked prefix, N8_2Wall.passWord_changeTop_left) ++ [(-c n, -2 top)]. Couple launch by
    launch through the start of the last connector: given matched records, fresh fields (7.3 fresh clause 1).
    The stage laws for word and word++far mark are close in TV on fixed capacity/driver bounds
    (Girsanov as in 6.1; the Lib framework is N6_1Tilt.GirsanovSetup / densityBound_of_setup). Finite
    iteration then gives J_n(records differ before the last connector) → 0.
  - C2: the extra arc meets B(0,R) with probability O((R/c n)^a) (9.2 via N10_1.uniform_cap_estimate after
    translation; 7.3 shieldorder for protection). So the extra arc shrinks to the top in probability.
- On G_n: Near ε_n ε_n (K'_n r') (K r) with ε_n → 0 (C3-C6, the conditional down comparison):
  - C3: inverse charts converge uniformly in compactified coordinates (Jordan parametrizations, kernel convergence,
    Pommerenke 1.8/2.4). Transfer through near_map.
  - C4: drop drifts to width δ at cost O(δ) (near_of_le); common Jacobi increments (2.1); Gronwall.
  - C5: continuation through thresholds and relaunches by 8.1 word clause: N8_2Prem.N81Words k (S08 passes
    (n8_1 k hk).1). Its couplings + Align (d → 1) give near_of_coupling bounds.
  - C6: discarded hulls and inverse displacement O(δ); δ ↓ 0 after n → ∞ (eventually_near_of_approx).
- near_of_given yields Near (ε_n + J_n G_nᶜ); the δ errors go through eventually_near_of_approx.

## C1 algebra (board: N8_2Up)
- farLeft w x c = w with one more left mark. passWord_changeTop: changed up word = farLeft (original) (-b) (-2 top).
- reword_farLeft: after a stage, the restarted changed word is farLeft of the restarted original word, with the far
  mark moved by the stage; so the fixed marked prefix is transported exactly.
- sites_farLeft_left/right and cum_farLeft (cumulatives at radii below |x| are unchanged); ready_farLeft
  (the far mark keeps order and readiness, as it carries no weight at zero).
- Connectors: connectSites_farLeft (left-ray sites gain exactly the far mark), sInf_abs_insert + abs_le_of_far (the
  nearest site is unchanged while the original has one). So connect crosses to the same point x. If the original has
  no site, it completes along the ray, while the changed walk connects to the far mark (the last connector, C2).
- Open algebraic input NewRootFar k: (farLeft w xf c).atNewRoot k x = farLeft (w.atNewRoot k x) (xf - x) c for
  c ≠ 0, xf < 0, xf < x and all marks beyond xf. Reason: the heights agree on (xf, ∞) (forceBoundaryData sums q < vL);
  the jump set gains its new minimum xf, with jump sleLambda k · c, so flowLineXL/RhoL append (xf - x, c) last.
  Board proof: N8_2NewRoot.newRootFar (word_left/word_right through Finset.sort, word_far for a new minimal jump,
  heights_far_right/left, heights_const_near, jumpSet_insert). Isolated in its own module so a compile failure there
  cannot block N8_2Up.
- Invariant along the coupled walk: the changed cursor word is farLeft (original word) xf c with xf beyond all marks.
  - Kept by connect: NewRootFar gives positions shifted by -x, and xf - x < 0 ≤ the new marks.
  - Kept by restart: reword_farLeft. Order of the far force point after a stage: V .left n t ≤ V .left i t, from the
    stage's Runs (ordered force points); IGBlueprint.IsStageLaw = ∃ experiment with Runs q w and the law.
  - readiness/branch: ready_farLeft.
  Hence the coupled steps differ only through the stage laws (FarStage), until the last connector.
- Records: the record (past, w, done, chart) depends only on the stages, not on the field, so the walk coupling is
  built from stage couplings step by step (fresh clause 1). Matched records agree inside radius R, not exactly:
  G_n = {records agree inside B(0,R)}, with R → ∞ through eventually_near_of_approx. The metric fd is compactified,
  so differences outside B(0,R) are small.
- Stage-level open input: FarStage k. Couplings of stageLaw k w and stageLaw k (farLeft w (x n) c) with x n → -∞, under which
  AgreeWithin w R holds with probability → 1 for every fixed R (life, trace, driver and the forces of the common marks
  agree while the original trace stays within radius R).

## Status
- Proved on the board, not yet compiled: N8_2Prox (Near toolkit, near_of_given, weakFor_of_near), N8_2Couple, N8_2Root
  assembly, N8_2Prem (8.1 word premise), PocketTop, WalksInHalf (given measurability).
- Open analytic inputs: C1 stage level (FarStage) and its walk-level iteration, C2, C3, C4, C6. C5 comes from the 8.1 premise.
- G1 is done (given_comp_pair). The C1 algebra is done (N8_2Up). Neither is compiled yet: both are staged for b-next-82.

## Trace to named ancestors (2026-12-21T10:13:53Z, lead 09:51Z directive; all board drafts, uncompiled)
The 8.2 node row uses 2.1 2.6 6.1 7.3 8.1 9.2. The proposed S08 body (audits/AuditRoot82, n8_2_body_check_reading) needs:

| Premise in the body | Status | Named inputs |
|---|---|---|
| N73 | exact frozen n7_3 (defeq audit) | 7.3 |
| PassesMeasurable k | open | N1 board N7_3OnePass.aemeasurable_bothPasses (7.3 Lib output) |
| Φ measurable with downArc = Φ(upData, noise) a.e. | open | N1 N7_3OnePass machinery (wallChartAt code on the good event, measurable_stepCode, measurable_remCode); 7.3 |
| RecordNearK k (readKernel k Φ) | reduced, see below | |

RecordNearK ⇐ (N8_2Split.recordNear_of_match) UpMatch k M + DownMatch k K M for one measurable tolerance family M.
DownMatch ⇐ (downMatch_of_levels) measurable increasing levels: "for fixed common record", then bounded convergence (proved).

UpMatch (C1 + C2):
- C1, step algebra (proved, N8_2Lift):
  - record_stepWith_lift: an active step with common stages keeps the far lift;
  - connect_lift: a connector to an original site keeps the lift (uses N8_2NewRoot.newRootFar, proved);
  - ready_farLeft_iff: the lift has the same readiness;
  - connect_lift_last: at the last connector the original completes along the ray and the lift re-roots at the far mark.
- C1, stage level (open: FarStage, refined to CommonStage): the far force drift is O(c/|xf|) on fixed capacity and driver bounds; bounded Girsanov "as in" 6.1. The technique is the Lib Girsanov framework (N6_1Tilt.GirsanovSetup, N6_1Gir); frozen 6.1 itself does not apply, because cumulatives beyond the boxes differ.
- C1, iteration (open): the record chain record_{n+1} = step(record_n, stage_n), with stage_n | history ~ stageLaw k word_n. The inputs are 7.3 fresh clause 1 and Sampler (N42_1Sampler.sampler_given), plus exhaustion: the original's finitely many killed stages have compact traces.
- C2 (proved modulo LastWord facts, N8_2Cap + N8_2FarCum):
  - the extra arc meets B(0,R) with probability ≤ C (R/X)^a → 0 (n9_2 = N92, audited);
  - its word v is Protected (protected_far) given the original last-connector word's facts:
    - (i) left cumulatives ≤ -2-avoid k: "final totals -2-w" (2.6);
    - (ii) right cumulatives ≥ avoid k: "t along the middle" (7.3 shieldorder);
    - (iii) changed left total in (-2,B]: "left weight -2+w".

DownMatch (C3-C6, open):
- C3: inverse strip charts converge uniformly (Pommerenke 1.8/2.4; published Lib N8_2Kernel.kernel_uniform).
- C4: drop drifts to width δ at cost O(δ) (Girsanov as in 6.1), common Jacobi increments (2.1), Gronwall.
- C5: continuation through thresholds and relaunches (8.1 word clause = N8_2Prem.N81Words, audited).
- C6: hull displacement O(δ) (elementary Loewner estimate).
- 10:17Z: N8_2FarCum.protected_far_last.
  - At the last connector, E = ∅ forces all left weight of the ordered original word to sit at the root (cum_left_const).
  - C2's word facts therefore reduce to three scalar conditions on the original last-connector word:
    - (a) left weight at 0 ≤ -2-avoid k;
    - (b) right cumulatives ≥ avoid k;
    - (c) left weight + c ∈ (-2, B].
  - IG: "final totals -2-w, t" (2.6 forced threshold; 7.3 shieldorder). With c = -2·top = 2w: (a) is -2-w ≤ -k/2, true for k ≤ 4; (c) is -2+w > -2.
- 10:26Z:
  - **N8_2Chain (new):**
    - cursor_succ_of_ready: a live ready step = N8_2Lift.stepWith with the sampled stage;
    - stage_given: under 7.3 fresh clause 1, on {live at n, word ready} the sampled stage has conditional law stageLaw k word given (prior, history n, word). Proof: N42_1Sampler.sampler_given + N15_6.coupled_fst + N14_1.given_fst + N37_3Kl.given_restrictK.
    - So the upward record chain is driven by the universal stage kernel, and C1's iteration needs no further 7.3 input.
  - **N8_2Split additions:**
    - near_of_given_tv;
    - RecordNearTV / nearTop_of_recordsTV: NearTop from DownGivenK + RecordNearTV for an everywhere measurable probability kernel K.
    - The coupling need only couple a law within ε/4 in total variation of the changed record law. That law is the original records + the far lift + the extra-arc kernel, and the TV bound is exactly the Girsanov output (FarStage), so no maximal coupling or gluing is needed.
    - Open for K = readKernel k Φ: Measurable (readKernel k Φ) and probability of each Word.field k (gffLaw; N25_2.isProbabilityMeasure_gffLaw needs local integrability of the mean).
- 10:37Z: **N8_2TV (new)**, the total-variation toolkit for C1:
  - TVLe;
  - tvLe_of_coupling, tvLe_of_agree/agree' (observables of coupled laws, outer measure of the bad set);
  - tvLe_map, tvLe_bind (mixtures: mixing error + averaged kernel error);
  - near_of_tvLe;
  - **farStage_tv**: N8_2Up.FarStage ⇒ every stage observable that reads only data agreeing within R (AgreeWithin) has changed law within δ n → 0 of the original in TV.

  C1 induction plan:
  - law(history_{n+1}) = law(history_n).bind(stage kernel ∘ stepWith), from N8_2Chain.stage_given + N8_2Prox.map_eq_bind_of_given/given_comp_pair;
  - the far lift commutes with steps on agreeing stages (N8_2Lift.record_stepWith_lift / connect_lift);
  - tvLe_bind + farStage_tv per step; finitely many steps a.s. (7.3 good: terminating passes);
  - the extra arc is handled by C2 (protected_far_last + tendsto_meet_ball).

  Remaining open in C1:
  - the observable O must read the record step only through data agreeing within R: the exit from B(0,R) needs a cutoff (stopping the comparison at the first exit; after exit the IG argument uses the cap estimate);
  - measurable kernels for tvLe_bind (Markov versions from given_comp_pair).
- 10:39Z: **IG alignment of C1** (IG.tex 3254-3279, re-read):
  - "each original upward launch has final totals -2-w, t, so Lemma outercluster [2.6] forces finite threshold ... after finitely many connectors the walk follows the final nonpositive stretch to the top. Couple through the start of that last connector."
  - So every original stage before the last connector has life < ⊤ and a compact hull. N8_2TV.farStage_tv_on reads the step on G = {life < ⊤, trace in B(0,R)}: cost δ n (FarStage) + stageLaw k w Gᶜ (exhaustion, → 0 as R → ∞; needs 2.6 for life < ⊤ a.s.).
  - The last connector is N8_2Lift.connect_lift_last: the original completes along the ray, the lift launches the extra arc from the far mark.
  - The extra arc is C2: protected_far_last ("left weight -2+w", "cumulatives -ū ≥ 0 up to zero, then t along the middle by shieldorder") + tendsto_meet_ball ("O((R/X_n)^a) by variableprotected after translation", n9_2).
  - "Resume by each conditional law given its matched record" = N8_2Prox.near_of_given / N8_2Split.near_of_given_tv.
- 10:39Z: **Measurable chain state for the C1 induction = N1's coded cursor** (board2/n1/n7_3_drafts/N7_3Geometry.lean, uncompiled, N1's reserved file; referenced only):
  - CodedCursor := C(K,Sph) × Word × Bool × Curve;
  - stepCode k s : CodedCursor × HField → CodedCursor × HField, with measurable_stepCode;
  - stepCode_matches_cursor: iterated stepCode = Pass.cursor n under CursorGeom.
  - The far lift on codes is (F, w, done, past) ↦ (F, farLeft w xf c, done, past). N8_2Lift.record_stepWith_lift / connect_lift are the two branches of stepCode, with the active branch under CommonStage.
  - So the C1 induction runs as: law(code_{n+1}) = bind over law(code_n) of the stage kernel pushed through stepCode, with N8_2TV.tvLe_bind + farStage_tv_on at each step.
- 10:41Z: **Traced missing input N8_2TV.LeftFiniteLife k** (exhaustion side of farStage_tv_on).
  - IG: "outercluster forces finite threshold, since swallowing the last left mark itself kills".
  - Frozen n2_6 (S02Path:70) and Lib N5_2.ae_finite_life_of_right_total (N5_2PocketDeath:21, S08-free) are right-sided. n2_6_of_left (N2_6Glue) is still the right-mark statement, with a left mark present.
  - The left pass needs the exact mirror. It follows from the right-sided statement and a reflection symmetry of stage laws, stageLaw q (w reflected) = (stageLaw q w).map (reflect: z ↦ -z̄, sides exchanged). That symmetry is not in Lib (searched: no Stage/Word mirror or reflect with stageLaw).
  - Natural proof route: uniqueness in n2_1 (∃! IsDrivingLaw) + reflection equivariance of Evolves.
  - This is a formalization gap, not a suspected math error.
  - Without it, 7.3's Pass.good still gives termination (finitely many steps), but not life < ⊤ for each original launch.

## Consolidated open-premise table (2026-12-21T10:41:59Z) for the proposed body n8_2_body_check_readingTV
Status legend: PROVED-B = board draft, uncompiled, no sorry. OPEN = named premise. ANC = frozen ancestor used exactly.

| # | Premise / step | Status | Lean name | Named inputs (ancestors / other lanes) |
|---|---|---|---|---|
| 1 | 7.3 conclusion | ANC | N8_2Half.N73 (= n7_3, audited defeq) | 7.3 |
| 2 | passes a.e. measurable | OPEN (other lane) | N8_2Root.PassesMeasurable | N1 N7_3OnePass.aemeasurable_bothPasses (exact type match) |
| 3 | down arc = Φ(end data, noise) a.e. | OPEN (other lane) | hae in nearTop_of_readingTV | N1 wallChartAt code on good events (N7_3OnePass, N7_3Pocket) |
| 4 | readKernel k Φ measurable | OPEN | hKm | word field kernel measurable in (side, remaining); N1 measurable_remCode |
| 5 | NearTop ⇐ 2-4 + RecordNearTV | PROVED-B | N8_2Split.nearTop_of_readingTV | |
| 6 | RecordNearTV ⇐ TV of up records + DownMatch | PARTLY PROVED-B | near_of_given_tv, recordNear_of_match, downMatch_of_levels | |
| 7 | stage law along the pass | PROVED-B | N8_2Chain.stage_given | 7.3 fresh clause 1, Sampler |
| 8 | step algebra of the far lift | PROVED-B | N8_2Lift.* , N8_2NewRoot.newRootFar | |
| 9 | per-step TV from FarStage on good set | PROVED-B | N8_2TV.farStage_tv_on | |
| 10 | FarStage (Girsanov, far drift) | OPEN | N8_2Up.FarStage | IG: bounded Girsanov "as in" 6.1; Lib N6_1Tilt framework (frozen 6.1 not directly applicable) |
| 11 | finite threshold of original left launches | OPEN | N8_2TV.LeftFiniteLife | 2.6 (right-sided) + reflection symmetry of stage laws (not in Lib) |
| 12 | chain composition (finite iteration) | OPEN (toolkit PROVED-B) | N8_2TV.tvLe_bind/map | measurable chain = N1 CodedCursor/stepCode |
| 13 | extra arc misses B(0,R) | PROVED-B modulo 14 | N8_2Cap.tendsto_meet_ball + N8_2FarCum.protected_far_last | 9.2 (n9_2 = N92, audited) |
| 14 | last-connector word facts | OPEN | hypotheses of protected_far_last | 2.6 ("final totals -2-w"), 7.3 shieldorder ("t along the middle") |
| 15 | DownMatch C3: inverse charts converge | OPEN (support in Lib) | | Pommerenke 1.8/2.4; Lib N8_2Kernel.kernel_uniform |
| 16 | DownMatch C4: drifts and Jacobi increments | OPEN | | Girsanov as in 6.1; 2.1 |
| 17 | DownMatch C5: thresholds and relaunches | OPEN (audited input) | N8_2Prem.N81Words | 8.1 |
| 18 | DownMatch C6: hull displacement O(δ) | OPEN | | elementary Loewner estimate |
- 10:47Z: **N8_2Totals (new, name checked free, S08-free)**: discharges C2 word facts (a) and (c) (table row 14) down to the wall:
  - total_atNewRoot: re-rooting keeps totals (heights far out; via N8_2Heights);
  - total_step, total_cursor: totals are constant along the pass, assuming connector words are ordered;
  - cum_left_zero_of_last: at the last connector the left weight at the root = left total;
  - total_passWord_left: (passWord k .left u).total .left = -2 + u.top (valid wall; IG "final totals -2-w");
  - last_facts, protected_at_last: with c = -2·top (passWord_changeTop) and B = -2 - top, the far word at the last connector is N8_2Cap.Protected given only hmid.
  - Row 14 now = hmid only (right cumulatives of the last-connector word ≥ avoid k; IG "t along the middle", 7.3 shieldorder) + ordered cursor words (a.s. on good passes).
- Row 14 trace: protected_at_last_of_ok takes `hok : ∀ n, ordered ∧ ∀ r ≥ 0, avoid k ≤ cum .right r`. This is exactly N1's `PassWordOK k .left` unfolded (board2/n1/n7_3_drafts/N7_3Base.lean:599). N1 proves it a.s. along a pass:
  - `CursorGeom.word_ok` (N7_3Geometry:847);
  - `cursorGeom_beginPass` (:995);
  - `ae_step_geom_and_count` (N7_3OnePass:1469);
  - `connect_ok` (N7_3Base:694) and `reword_ok` (:1068).
  So row 14 = an N1 7.3 export (uncompiled, N1-reserved; not imported, so that board files stay independent).

## Row 11 (LeftFiniteLife): precise trace and the two routes
IG 8.2 (IG.tex 3260-3264): "Each original upward launch has final totals -2-w, t, so Lemma outercluster forces finite threshold, since swallowing the last left mark itself kills". This applies 2.6 (lem:outercluster) **with sides exchanged**: left total -2-w < q/2-2 and right total t = q/2-2 > -2. The leftmost mark is swallowed, unless a threshold comes first, and that swallowing is itself a threshold since the left total is ≤ -2.

The Lean statement is narrower:
- frozen `IGBlueprint.n2_6` (S02Path:70) and `Lib.N2_6.n2_6_full` speak only of the greatest right site;
- `n2_6_of_left` is the right statement in the case where the word has a left mark;
- Lib has no stage-law reflection (searched Lib + board2 for mirror/swap/reflect of Word/Stage/stageLaw).

Exact missing input:

    ∀ q > 0, ∀ ready w, ∀ x least left site, total left < avoid q, -2 < total right →
      ∀ᵐ a ∂stageLaw q w, x = 0 ∨ (∃ t, a.swallows x t) ∨ (a.life < ⊤ ∧ a.exposed x a.life.toNNReal)

That is 2.6 mirrored. Adding "swallowing the leftmost mark with left total ≤ -2 is a threshold" then gives `N8_2TV.LeftFiniteLife`.

Formalization routes (a lead/advisor decision; no frozen change needed in either):
- (R1) **Stage-law reflection.** `Word.mirror` (sides exchanged, positions negated); `Stage.mirror` (W ↦ -W, V s i ↦ -V s.opp i, η ↦ -conj η, same life).
  - Prove `Runs q w P X → Runs q w.mirror P (mirror ∘ X)`. This needs the mirror covariance of Leo's `IsIntegratedSLEEvolution` (B ↦ -B), `IsGeneratingTrace`, frozen and transports (IsLeftForceImage ↔ IsRightForceImage).
  - n2_3 uniqueness (`∃! ν, IsStageLaw q w ν`, S02Field:92) then gives `stageLaw q w.mirror = (stageLaw q w).map mirror`.
  - Plus `exposed (mirror a) (-x) t ↔ exposed a x t` (QuantumZipper forward solutions under z ↦ -conj z).
  - Reusable for every later left-sided use of 2.x (IG uses outercluster symmetrically at 2008, 2323, 3262, 4072).
- (R2) Mirror the 22 N2_6* Lib modules (≈4.3k lines) side by side.

R1 is preferred: it is smaller and reusable. Neither route fits this board session while LQ is blocked: blind drafting of ≥1.5k lines with no compiler is unsafe. Recorded as MATH QUESTION C1-Q82-MIRROR on STATUS.
- 10:54Z: **Row 4 → PROVED-B modulo N1 exports**: N8_2ReadMeas.measurable_readKernel (new module, name checked free, S08-free).
  - Premises are exactly three N1 7.3 statements (board2/n1/n7_3_drafts/N7_3Base.lean):
    - measurable_passWord_joint (:2104);
    - measurable_word_field (:1514);
    - isProbabilityMeasure_word_field (:120, every word, 0<k).
  - Generic part: measurable_map_section (Mathlib Kernel.measurable_kernel_prodMk_left on a Markov kernel).
- 10:56Z: **Row 6 split (N8_2Match, new, name checked free, S08-free).**
  - recordNearTV_of_match: RecordNearTV ⇐ UpMatchTV (C1+C2, TV form) + DownMatch (C3-C6) + K a probability kernel.
  - upMatchTV_of_lift: UpMatchTV ⇐ a measurable lift Ψ of original records with TV(changed law, Ψ_* original) ≤ ε and original mass of {(Ψ l, l) ∉ M ρ} ≤ ε. This is IG's construction.
  - isProbabilityMeasure_readKernel: from N1's isProbabilityMeasure_word_field.
  - nearTop_of_matchTV: the full NearTop assembly.
  - Audit body AuditRoot82.n8_2_body_check_matchTV: premises are only
    - hmeas (N1);
    - hword (N1's three word facts);
    - hread = a.e. reading Φ (N1) + measurable tolerance family + UpMatchTV + DownMatch.
  - Remaining analytic rows: 10, 11, 12 (all inside UpMatchTV via the lift Ψ) and 15-18 (inside DownMatch).
- **Row 11 → PROVED-B (N8_2Mirror, new, S08-free). C1-Q82-MIRROR is resolved by existing Lib (route R1 was already there).**
  - Ingredients:
    - `N15_3.isStageLaw_swap` (IsStageLaw q w ν → IsStageLaw q w.swap (ν.map N1_1.reflStage); reflStage keeps life);
    - `N2_3.isStageLaw_unique`;
    - `N5_4.swap_ready`, `N5_4.cum_swap`, `N15_3.xR_swap`, `N5_2.eventually_cum_total`.
  - Results:
    - `stageLaw_swap : stageLaw q w.swap = (stageLaw q w).map reflStage`;
    - `leftFiniteLife : ∀ q > 0, N8_2TV.LeftFiniteLife q`, via `N5_2.ae_finite_life_of_right_total` on w.swap.
  - My 10:53Z search missed these: it looked for mirror/swap names of Stage and stageLaw, but the Lib names are reflStage and isStageLaw_swap.
- Row 12 generic part: N8_2Iter.tvLe_chain (finite iteration of TV step bounds over chainLaw) and tvLe_chain_bounded.

## Consolidated open-premise table v2 (2026-12-21T11:05:31Z) for the audit body n8_2_body_check_matchTV
Legend:
- PROVED-B = board draft, uncompiled, no sorry.
- OPEN = named premise.
- ANC = frozen ancestor used exactly.
- N1-EXPORT = exact statement in N1's uncompiled 7.3 drafts.

| # | Premise / step | Status | Lean name | Named inputs |
|---|---|---|---|---|
| 1 | 7.3 conclusion | ANC | N8_2Half.N73 (= n7_3) | 7.3 |
| 2 | passes a.e. measurable | N1-EXPORT | hmeas | N7_3OnePass.aemeasurable_bothPasses |
| 3 | down arc = Φ(end data, noise) a.e. | OPEN (N1 lane) | hread.hae | N1 wall chart code on good events |
| 4 | readKernel measurable | PROVED-B ⇐ N1-EXPORT | N8_2ReadMeas.measurable_readKernel | measurable_passWord_joint, measurable_word_field, isProbabilityMeasure_word_field |
| 5 | NearTop ⇐ 2-4 + RecordNearTV | PROVED-B | N8_2Split.nearTop_of_readingTV | |
| 6 | RecordNearTV ⇐ UpMatchTV + DownMatch | PROVED-B | N8_2Match.recordNearTV_of_match, nearTop_of_matchTV | |
| 6a | UpMatchTV ⇐ kernel lift Ψ (TV + matched mass) | PROVED-B | N8_2Match.upMatchTV_of_kernelLift (also deterministic upMatchTV_of_lift) | |
| 7 | stage law along the pass | PROVED-B | N8_2Chain.stage_given | 7.3 fresh clause 1 |
| 8 | step algebra of the far lift | PROVED-B | N8_2Lift.*, N8_2NewRoot.newRootFar | |
| 9 | per-step TV from FarStage on good set | PROVED-B | N8_2TV.farStage_tv_on | |
| 10 | FarStage (Girsanov, far drift) | OPEN | N8_2Up.FarStage | bounded Girsanov as in 6.1 (frozen n6_1 not applicable: totals differ outside boxes; n8_1 Moving keeps mark count) |
| 11 | finite threshold, original left launches | PROVED-B | N8_2Mirror.leftFiniteLife | Lib N15_3.isStageLaw_swap + N2_3.isStageLaw_unique + N5_2.ae_finite_life_of_right_total |
| 12 | chain composition | PARTLY PROVED-B | N8_2Iter.tvLe_chain(_bounded), N8_2TV.tvLe_bind | OPEN: Markov representation of the pass (N1 CodedCursor/stepCode) + construction of Ψ |
| 13 | extra arc misses B(0,R) | PROVED-B ⇐ 14 | N8_2Cap.tendsto_meet_ball, N8_2Totals.protected_at_last_of_ok | 9.2 (audited) |
| 14 | last-connector word facts | PROVED-B ⇐ N1-EXPORT | N8_2Totals (totals invariance, total_passWord_left, last_facts) | hok = PassWordOK along the pass (CursorGeom.word_ok) |
| 15 | DownMatch C3: inverse charts converge | OPEN | | Pommerenke 1.8/2.4; Lib N8_2Kernel.kernel_uniform |
| 16 | DownMatch C4: drifts and Jacobi increments | OPEN | | Girsanov as in 6.1; 2.1 |
| 17 | DownMatch C5: thresholds and relaunches | OPEN (audited input) | N8_2Prem.N81Words | 8.1 |
| 18 | DownMatch C6: hull displacement O(δ) | OPEN | | elementary Loewner estimate |

Genuinely open analytic rows:
- 10 (FarStage);
- 12 (pass Markov representation + Ψ);
- 15-18 (DownMatch);
- 3 (N1).
Every other row is PROVED-B or an exact N1 export.
- 11:10Z: **Row 12, Markov representation (generic) → PROVED-B (N8_2Markov, new, S08-free).**
  - compProd_map_eq_bind and map_step_of_given: one fresh step is a bind against a Markov version of the Given kernel (via Lib N1_1.map_pair_eq_compProd).
  - stopKernel / map_stop_step: identity on finished states.
  - map_iterate_of_given: a stopped fresh-input process has law = N8_2Iter.chainLaw of stop kernels.
  - With N8_2Iter.tvLe_chain, the TV comparison of two such chains is a sum of expected step costs.
  - Remaining for row 12:
    - instantiation on the coded cursor state: N1 CodedCursor/stepCode/measurable_stepCode/stepCode_matches_cursor; 7.3 fresh clause 1 gives hg; done = Bool field;
    - the kernel lift Ψ (the lifted original chain vs the changed chain, step costs = FarStage on good set, row 9/10).

## Row 10 (FarStage) — precise reduction plan to Lib's 6.1 Girsanov machinery (11:12Z)
- Lib template (S08-free, verified):
  - `N6_1Gir.girsanov_energy`: a progressive drift θ with energy ∫θ² ≤ b gives a density Z > 0 with E Z² ≤ e^b, and B + ∫θ is Brownian under Z·P;
  - `N6_1Tilt.GirsanovSetup` / `densityBound_of_setup` → TV bound.
- Plan (mirrors N6_1Input/N6_1Setup with the far mark in place of the boxes):
  1. Ω = an evolution of the original word w (N6_1Law.chordal_eq_of_evolves gives the law). f = the stage stopped at the first exit of the closed ball B(0,R). Write stopR; its measurability is the main technical lemma.
  2. Drift θ = c/(W − V_far)/√q up to the exit, 0 after. While η ⊆ B(0,R), the far force point satisfies |W − V_far| ≥ |x_n| − 2R (hull containment / driver bound, as in N6_1Input.vpath_beyond). The capacity time to exit is ≤ R²/2. So the energy is e_n ≤ c²R²/(2q(|x_n| − 2R)²) → 0.
  3. Under the tilt, the driver with V_far is a local path of farLeft w x_n c up to the exit (as N6_1Input.vpath_beyond), so the stopped changed law = (Z·P).map f.
  4. densityBound_of_tilt: TV(stopped changed, stopped original) ≤ g(e_n) → 0. This is FarStageTV. It suffices for farStage_tv/farStage_tv_on, whose observables only read the stage within R. Replace the coupling form of N8_2Up.FarStage by FarStageTV, plus `tvLe_map` for observables factoring through stopR.
- Size estimate: comparable to N6_1Input + N6_1Setup (~500 lines). Not drafted blind; it needs compile feedback.
- Row 10 pointers in Leo's library (ig/interacting_sle, read-only), for whoever drafts FarStageTV with compile feedback:
  - `IsIntegratedSLEEvolution.dropZero` (Spec/Sec4/ZeroMarks.lean:362): dropping zero-weight marks;
  - change of measure in SLE8/ChangeOfMeasure/{Core,Tilt}.lean and the Spec/Sec4 Aux21*/Aux25* Girsanov inputs;
  - `exists_abs_driver_le` (Spec/Exist/StagedLaw2Real.lean:64);
  - hcap monotonicity (`hcapHit_mono`, Spec/Sec7/Lemma71JRule.lean:49).
  - Lib 6.1 analogues to copy the structure from: N6_1Setup.girsanovSetup (tilt of an evolution of w, drift cut off at the local stop), N6_1Energy (energy identity), N6_1Ball (alive discs).

## Row 18 (DownMatch C6, hull displacement O(δ)) — reduced to Leo's library (11:17Z)
- New board module N8_2Hull.lean (uncompiled; imports only QuantumZipper.Proofs.Zipper.B5LocDet, so S07/S08/S09-free):
  - sqrt_le_quarter;
  - fwdHull_subset_small: driver in [-δ,δ] and 0 < t ≤ δ²/16 ⇒ hull ⊆ closedBall 0 (2δ), via QuantumZipper.CaraR.fwdHull_subset_closedBall (Lawler 4.12);
  - norm_fwdMapInv_sub_small: under the same hypotheses with W 0 = 0, ‖f_t⁻¹ u − u‖ ≤ 8δ on ℍ, via QuantumZipper.B5.norm_fwdMapInv_sub_le (6M + 6√t).
- Remaining for row 18: the boundary extension ("continuous extension at the boundary"). Lib N6_3Reg.regC / tendsto_regC already passes Leo's bound to the boundary chart uzChart by uniform limits, so the same limit argument applies. Not separately drafted.
- Status: row 18 core = PROVED-B (pending compile), modulo the boundary-extension transfer.

## Rows 15 and 16, traces (11:18Z)
- Row 15 (C3, inverse strip charts converge):
  - The core is published: Lib N8_2Kernel.kernel_uniform = Carathéodory (Leo QuantumZipper.CA.Kernel.caratheodory_kernel_theorem) + Pommerenke Cor 2.4 (named External IGBlueprint.External.Pommerenke.cor_2_4, already registered).
  - Remaining instantiation, for the strip-chart domains in bounded disk coordinates of S_0:
    - (15a) KernelConvergesTo (winding number; the Jordan boundaries can be parametrized uniformly close, matching off the shrinking top cap);
    - (15b) UnifLocConn of the complements (injectivity of the limiting parametrization; replace a segment between first and last hits by a small arc);
    - (15c) renormalization from the interior point to three accesses (converging marks have converging preimages).
  - All three are geometric facts on the specific random domains, in probability. No further named ancestor.
- Row 16 (C4, drop drifts until width δ, common Jacobi increments):
  - Girsanov drop at cost O(δ): same Lib framework as row 10 (N6_1Gir.girsanov_energy). The energy is bounded because the other forces stay clear while the driver stays in [-δ,δ] for time ≤ δ²/16.
  - Common Jacobi increments: node 2.1 (lem:chordalforces, IGBlueprint.n2_1) is strict.
  - Remaining analysis: the e^{-(l+r+4)(s-s_n)} contraction from stationary entrance, dominated convergence, Gronwall.
- Row 17 (C5): 8.1 word clause, audited input N8_2Prem.N81Words (N1 claims n8_1_strict).
- Row 18 (C6): N8_2Hull (above).
- Row 10 energy inputs, refined (11:32Z):
  - (a) Driver bound while the hull stays in B(0,R): use Leo's InteractingSLE.norm_fwdMap_sub_self_le (Foundations/Loewner/Capacity.lean:139; ‖f_s(z) − z‖ ≤ 24M + 8√t off K_t) together with CaraR.fwdHull_subset_closedBall.
  - (b) Gap to a far left force point is elementary: V' = 2/(V − W) < 0 while V < W, so V is decreasing from x_n. With W ≥ −M this gives W − V ≥ |x_n| − M > 0 throughout, so no capacity argument is needed for the far mark.
  - (c) The drift is θ = (far weight term)/(√q (W − V_far)), so |θ| ≤ C|c|/(√q(|x_n| − M)). With exit time T ≤ R²/2, energy ≤ C²c²R²/(2q(|x_n| − M)²) → 0.
  - The only representation-dependent step is (b)'s monotonicity from the integrated force equation (IsIntegratedSLEPath form). Everything else is arithmetic once GirsanovSetup is instantiated as in N6_1Setup.girsanovSetup.
- Row 10 (b)-(c) PROVED-B (11:51Z), board module N8_2FarGap (27th staged module, pending compile):
  - vL_le_start / start_le_vR: from the frozen IsIntegratedSLEPath conjuncts vL_le_w + vL_eq (resp. w_le_vR + vR_eq), the integrand 2/(v-w) has a fixed sign, so far marks never move toward the driver. No integrability needed (interval integral of a signed function).
  - gapL_ge / gapR_ge: |w t| <= M gives gap >= |x| - M.
  - abs_driftL_le / abs_driftR_le: removal drift rho/(sqrt a (w - v)) is bounded by |rho| / (sqrt a (|x| - M)).
  - eAcc_le_of_bound / eCut_eq_of_bound: with Lib N6_1Prog's energy cut, the cut drift equals the true drift up to t whenever t K^2 <= e, so N6_1Gir.girsanov_energy applies with second moment <= exp e and e = t |rho|^2 / (a (|x| - M)^2) -> 0.
  - Remaining for row 10: (a) the driver bound up to the exit of B(0,R) (Leo norm_fwdMap_sub_self_le + N8_2Hull), and the GirsanovSetup instantiation mirroring N6_1Setup.girsanovSetup with the far mark dropped (needs the SDE-level IsIntegratedSLEEvolution plumbing; precise trace kept above).
- Row 10 (a) PROVED-B (11:53Z), same module N8_2FarGap:
  - driver_time_of_hull: hull in closedBall 0 R gives 2 tau <= R^2 (Leo QuantumZipper.TipXE.two_mul_le_sq_of_fwdHull_subset, olean built, no sorry in file) and |W s| <= 7R on [0,tau] (Leo InteractingSLE.ZhanGT4.abs_driver_sub_le, centre 0; olean built, no sorry in file).
  - far_drift_energy: before the hull leaves closedBall 0 R, the accumulated energy of removing a far left mark (xL i < -7R) is <= (R^2/2)(|rho|/(sqrt a (|xL i| - 7R)))^2 -> 0. With eCut_eq_of_bound the energy cut does not act there, so N6_1Gir.girsanov_energy gives a density with second moment <= exp of that bound.
  - Row 10 now reduces to the SDE-level instantiation only: GirsanovSetup for the word with the far mark dropped (mirror N6_1Setup.girsanovSetup: driver evolution, thDrift := removal drift, LocalExt stop at hull exit of closedBall 0 R), plus TV <= sqrt(exp e - 1) from the second-moment bound (as in N6_1Tilt.densityBound_of_setup). Both are existing 6.1 patterns, so no new analytic input remains in row 10.
- Row 10 glue PROVED-B (11:58Z), board module N8_2DensCoup (28th staged): exists_coupling_of_density — a density nu = mu.withDensity rho (int rho = 1) and a measurable reflexive relation r give a Coupling J of mu and nu with J {not r} <= int (1 - rho) dmu (diagonal common part min(rho,1) mu plus normalized product of the excesses). AgreeWithin w R is reflexive, so this turns the Girsanov density of the stopped stage into the coupling FarStage asks for.
  - Remaining glue: (i) int (1 - rho) dmu <= sqrt(int rho^2 - 1) (via Lib N6_1.tv_weight_le on the set {rho < 1}); (ii) lifting a coupling of the stages stopped at the hull exit of closedBall 0 R to a coupling of full stages (disintegration along the stopping map, as in N8_2Markov.map_step_of_given), with AgreeWithin depending only on the stopped stage.
- Row 10 precise trace (12:01Z), after checking whether frozen n6_1 applies directly: it does NOT. Boxes.comparison (Ends.lean:30) requires equal cumulatives at every real point outside bounded boxes around the marks, and adding a far mark of weight c shifts the cumulative beyond it by c. Boxes.stopped stops at box entry, not at the exit of closedBall 0 R. So FarStage needs its own instance of the 6.1 splice. Named ancestors, each existing and verified in Lib unless marked board:
  1. Uniqueness in law of the stopped evolution: N6_1Law.chordal_eq_of_evolves / stopped_eq_map (through strict N2_1.law_eq), restated for the hull-exit stop in place of Boxes.stopped.
  2. Splice of tilted-then-restarted evolution: N6_1Input (Win, VLin, VRin, stopIn, adaptedBefore_*), N6_1Setup.sample_v / girsanovSetup pattern, with the stopping time tau_R = first time the hull leaves closedBall 0 R (N6_1Thru/N6_1Stop analogues).
  3. Drift and energy: board N8_2FarGap (vL_le_start, abs_driftL_le, driver_time_of_hull, far_drift_energy, eCut_eq_of_bound) + Lib N6_1Prog.eCut + N6_1Gir.girsanov_energy.
  4. Density to coupling: board N8_2DensCoup.exists_coupling_of_weight (disagreement mass <= sqrt(int rho^2 - 1) <= sqrt(exp e_n - 1) -> 0).
  5. Stopped to full stages: disintegration lifting along the tau_R-stopping map (Mathlib Measure.condKernel; pattern of board N8_2Markov.map_step_of_given); AgreeWithin w R depends only on the tau_R-stopped stage.
  Items 1, 2 and 5 are the remaining work. They are mechanical ports of verified 6.1 / 6.3 infrastructure, with no new analytic input. Estimate: node-sized (6.1 splice ~ N6_1Input + N6_1Setup + N6_1Stop/Thru).
- Row 16 energy piece PROVED-B (12:03Z), in N8_2FarGap: drift_energyL_le / drift_energyR_le — with |w| <= M on [0,t] and a mark beyond M, the removal drift has eAcc <= t (|rho| / (sqrt a (gap)))^2. With t <= delta^2/16, M = delta (N8_2Hull window) and marks at fixed distance d > delta, this is O(delta^2), so N6_1Gir.girsanov_energy + N8_2DensCoup give disagreement O(delta). Row 16 remainder: the same splice/uniqueness port as row 10 items 1-2, plus the strict 2.1 Jacobi increments and the contraction/Gronwall analysis.
- Row 10 trace refined (12:07Z):
  - Item 1 (identify the image laws): Lib N2_3Stage.isStageLaw_unique (+ Classical.epsilon_spec as in N6_1Law), so P.map X = stageLaw k w for any Runs X. DISCHARGED by a named Lib ancestor.
  - Item 5 (stopped to full stages) REMOVED: board N8_2DensCoup.exists_coupling_of_tilt pulls the density coupling back to the probability space Omega. With X ~ stageLaw w under P and Y ~ stageLaw (farLeft ..) under Q = weight P Z, and (X,Y) a.s. in a measurable good set G of AgreeWithin pairs, the image laws are coupled with mass off AgreeWithin <= sqrt(int Z^2 - 1). This needs no disintegration (Stage is not standard Borel). tendsto_bad_of_energy then gives FarStage's limit from e_n -> 0.
  - New small item 5': a measurable G. Since Drive/Stage observe decide(Continuous ...), G := {both continuous} ∩ {AgreeWithin w R} is measurable via the rational-time reduction (continuity + density of Q≥0 + separate end-of-life clause). Drafting as board N8_2AgreeMeas.
  - Item 2 (the splice) is the only analytic remainder: on one space, X Runs w under P; Y Runs (farLeft w x c) under Q = weight P Z, with Y = X up to the exit of closedBall 0 R (so (X,Y) in G a.s.); Z the 6.1 density with energy e_n from N8_2FarGap.far_drift_energy. Pattern: N6_1Setup.girsanovSetup + N6_1Input splice + LocalExt stop.
- Row 10 item 5' PROVED-B (12:13Z), board N8_2AgreeMeas (name checked free; staged as module 29):
  - agreeWithin_iff: on continuous stages, AgreeWithin <-> rational form + end-of-life clause (density of rt = toNNReal o Rat.cast, closed agreement set).
  - measurableSet_agree: {Cont p.1 ∧ Cont p.2 ∧ AgreeWithin w R p.1 p.2} is measurable (Drive/Stage observe decide(Continuous ...); same Classical instance as Chordal.lean).
  - exists_agree_coupling, exists_coupling_of_tiltData, farStage_of_tiltData: **N8_2Up.FarStage k follows from TiltData** (one tilted splice per far mark: X ~ stageLaw k w under P, Y ~ stageLaw k (farLeft ..) under weight P rho, int rho^2 <= exp (e n), e n -> 0, a.s. continuous and AgreeWithin).
  - Row 10 is now reduced to exactly one named analytic premise, TiltData, the 6.1-pattern splice. Its energy is bounded by N8_2FarGap.far_drift_energy, and the laws are identified by N2_3Stage.isStageLaw_unique.
- TiltData trace (12:15Z): a step-by-step port of Lib N6_1Setup.girsanovSetup (lines 90-253), with v := farLeft w (x n) c:
  1. w-evolution and its stage: exists_isIntegratedSLEEvolution, Assembly3.exists_good_modification, evolves_driveOf, measurable_driveOf, traceStep (all used verbatim in N6_1Setup).
  2. Removal drift: theta = rho_far / (sqrt q (W - V_far)), with V_far the left force image of x_n (InteractingSLE.IsLeftForceImage). It is progressive and Riemann regular (thDrift_props pattern). The energy cut uses Lib N6_1Prog.eCut, and on the window the energy is <= e_n by board N8_2FarGap.far_drift_energy + eCut_eq_of_bound.
  3. Stop: LocalExt.localStop r G with r > 7R (driver bound in the window, N8_2FarGap.driver_time_of_hull). isStoppingTime_localStop, localStop_pos, localStop_lt and localStop_of_mem are as in N6_1Setup.
  4. Tilt: N6_1Gir.girsanov_energy gives Z, int Z^2 <= exp e_n, and girsanovProcess B theta Brownian under Q.
  5. v-evolution under Q: Assembly3.isIntegratedSLEEvolution_contClosed on (Win, VLin, VRin) (N6_1Input) with the sample_v analogue, then driveOf / traceStep. Before Tn the two agree through concatAt_of_lt (the hPair.ag block).
  6. Laws: P.map X = stageLaw q w and Q.map Y = stageLaw q v by Lib N2_3Stage.isStageLaw_unique (Runs from evolves_driveOf + traceStep).
  7. Continuity a.s.: continuous_driveOf, hηc (traceStep).
  Two sub-items are NOT in 6.1, because 6.1 compares paths stopped at box entry while FarStage compares full stages within a radius:
  (T) Trace agreement before Tn: the generated trace is determined by the driver up to t. This is the IsGeneratingTrace uniqueness used inside N6_1 Pair.through_eq; it needs to be extracted.
  (L) The end-of-life clause of AgreeWithin: when the w-trace stays within R up to its life, the v-life must be equal. Both die at the same threshold event, because cumulatives nearer than the far mark agree (board N8_2Up.cum_farLeft) and the far force point stays beyond the window (N8_2FarGap.vL_le_start).
  Option, recorded and not taken: drop the end-of-life clause from AgreeWithin. Consumers (N8_2TV.farStage_tv/_on) need O invariant under AgreeWithin; dropping it would require re-checking O in RecordNear. So (L) stays as part of TiltData.
- TiltData (T) DISCHARGED (12:16Z): board N8_2AgreeMeas.eta_eq_of_W_eq from Leo InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace + traceAt_congr (LPTrace.lean, olean built, no sorry). At t = life, use the generated freeze clause + continuity. Remaining new sub-item: only (L).
- TiltData (L) split (12:20Z):
  - (L1) PROVED-B: N8_2FarGap.thresholdCondition_castSucc_iff. ForceWord.ThresholdCondition sums the weights of the force points equal to the driver, so an outermost left point away from the driver (vL_le_start + |W| <= 7R < -x_n) leaves it unchanged. Hence for v = farLeft w x c, the v-threshold equals the w-threshold at every state in the window. The word-level Fin cast (farLeft left list = w.left ++ [(x,c)], length via List.length_append) is the same bookkeeping as N8_2Up.reword_farLeft.
  - (L2) open construction point: the 6.1 splice stops at LocalExt.localStop, which is < life on G, and continues with a fresh v-evolution. AgreeWithin's end-of-life clause needs Y = X up to the w-life whenever the w-trace stays within R until it dies. So the stop must be min(tau_R, zeta): when zeta <= tau_R, the tilted X with V_far appended is itself the v-path up to zeta (threshold by L1), with no continuation. This needs a variant of InteractingSLE Assembly3.isIntegratedSLEEvolution_contClosed that allows the stop to equal the lifetime. Named for Leo-library review; not drafted.
  - No consumer outside N8_2TV uses AgreeWithin yet. farStage_tv_on's good set G (finite life, trace within R) shows the record reads the launch end, so the clause is kept.
- (L2) corrected (12:21Z): no new Leo variant is needed. contClosed requires GoodWord at the stop, i.e. no threshold (Assembly2Life.GoodWord), so stopping exactly at a threshold death is impossible. Instead:
  - Keep the 6.1 splice stop Tn = min(localStop, hull-exit) < life, but keep the removal drift theta active until min(tau_R, zeta_X). Its energy is still <= (R^2/2) K^2 by far_drift_energy.
  - (L2a) pathwise: on [0, min(tau_R, zeta_X)) the w-drive of X with V_far appended solves the v-equations driven by Btilde = girsanovProcess B theta (the sample_v analogue for farLeft; marks unchanged, the far point solves its own Loewner ODE). On {zeta_X <= tau_R} it is a full v-path, because the not_threshold and threshold clauses transfer by (L1) since V_far never meets W.
  - (L2b) Leo InteractingSLE.IsIntegratedSLEPath.eq_of_agree_of_separated (Assembly2Pathwise.lean:88, built, no sorry): two v-paths driven by Btilde that agree before sigma = Tn > 0 (concatAt_of_lt), the first separated at sigma (vL_lt_vR_of_pos), have equal lifetimes and coincide. So on {zeta_X <= tau_R}, Y = X (with V_far) up to and including the lifetime. On the rest, agreement before tau_R uses the up-to version of the same uniqueness (Assembly2UpTo.eq_of_leftGroup / eq_of_rightGroup family).
  - So TiltData's remaining new content is (L2a), a pathwise ODE bookkeeping lemma that mirrors N6_1 sample_v. Everything else has named ancestors.

## Open-premise table v3 delta (2026-12-21T12:22:02Z), row 10 only
| # | Premise / step | Status | Lean name | Named inputs |
|---|---|---|---|---|
| 10 | FarStage | PROVED-B ⇐ 10T | N8_2AgreeMeas.farStage_of_tiltData | N8_2DensCoup (density→coupling, tilt pullback, energy limits), measurableSet_agree |
| 10T | TiltData (one tilted splice per far mark) | OPEN, traced | N8_2AgreeMeas.TiltData | see the items below |
| 10T.1 | w-evolution + stage | ANC/Lib | N6_1Setup pattern | exists_isIntegratedSLEEvolution, Assembly3.exists_good_modification, evolves_driveOf, traceStep |
| 10T.2 | removal-drift energy <= e_n -> 0 | PROVED-B | N8_2FarGap.far_drift_energy, drift_energyL_le, eCut_eq_of_bound | N6_1Prog.eCut |
| 10T.3 | tilt density, int Z^2 <= exp e_n | Lib | N6_1Gir.girsanov_energy | |
| 10T.4 | v-evolution under Q (splice) | ANC (Leo) | Assembly3.isIntegratedSLEEvolution_contClosed | N6_1Input Win/VLin/VRin, LocalExt.localStop |
| 10T.5 | laws identified | Lib | N2_3Stage.isStageLaw_unique | |
| 10T.6 | traces agree | PROVED-B | N8_2AgreeMeas.eta_eq_of_W_eq | LP.traceAt_eq_of_isGeneratingTrace, traceAt_congr |
| 10T.7 | thresholds agree | PROVED-B | N8_2FarGap.thresholdCondition_castSucc_iff | |
| 10T.8 | same life when dying within R | ANC (Leo) | IsIntegratedSLEPath.eq_of_agree_of_separated | vL_lt_vR_of_pos |
| 10T.9 | (L2a) X with V_far is a v-path for Btilde up to min(tau_R, zeta) | OPEN (new, pathwise) | — | N6_1 sample_v analogue; Loewner ODE for V_far; order kept |
Row 10 therefore has one genuinely new pathwise lemma (10T.9) plus the assembly of 10T.1-10T.8 into TiltData (port of N6_1Setup lines 90-253).
- 10T.9 PROVED-B (12:26Z), board N8_2FarPath (name checked free; staged as module 30):
  - vpath_of_thr is Lib N6_1Path.vpath with its two box-comparison uses (v ordered; thr_iff) turned into explicit premises. It was generated programmatically from the verified Lib proof. One edit: simp only [hgdef, realDriver_coe] at hT, because set g also rewrites the new premise.
  - thr_farLeft_iff: list-sum bookkeeping as in N8_2Up.thresholdSum_append.
  - limg_le_start: from N6_1.limg_eq + Leo le_rightImg.
  - vpath_farLeft: the w-path with geometric images plus a far left mark left of the driver gives the farLeft path driven by btil q w (farLeft ..). Inputs: ready_farLeft for the order; the window bound x < W from driver_time_of_hull (|W| <= 7R < -x_n).
  - Row 10 now has **no new pathwise lemma open**. TiltData = assembly of 10T.1-10T.9, a port of N6_1Setup.girsanovSetup lines 90-253 with: L.union-avoidance -> hull in closedBall R; vpath -> vpath_farLeft; stopped_eq_map -> isStageLaw_unique; and the post-Tn uniqueness of 10T.8.
- 10T.2 in the 6.1 form PROVED-B (12:29Z), board N8_2FarDrift (name checked free; staged as module 31):
  - drift_thDrift_eq_of_energy is Lib N6_1Theta.drift_thDrift_eq with energy_le, its only box-comparison use, made a premise. It was generated from the verified Lib proof; the constant e*q replaces 4 K massTot^2 delta^2.
  - wdrift_sub_farLeft: the far-mark drift difference is -(c (g - limg g x)^-1). The proof uses msum_append_single via N8_2Wall.sum_get.
  - farLeft_energy_le: with gap >= d on (0, t], energy <= t (c/d)^2.
  - So TiltData uses Lib thDrift q w (farLeft ..) X e_n verbatim, with thDrift_props (progressive, regular, quadInt <= e_n), and the cut is inactive in the window. e_n := (R^2/2)(c/d_n)^2/q with d_n = -7R - x_n -> infinity.
- Bridge (H) PROVED-B (12:31Z), in N8_2FarPath:
  - Need: AgreeWithin bounds the trace (‖η u‖ <= R), but the window estimates need the hull in closedBall R.
  - hull_subset_closedBall mirrors the end of Lib N37_3Cross.hull_subset_closure_cap, using Lib N15_3P.isPreconnected_farReg (file N15_3Good). N37_3Cross itself is NOT importable by 8.2 modules: it reaches IGBlueprint.S08 via Bridges -> StripFactor -> Labels -> CutRecords -> S10End -> Story -> S10Last.
  - window_bounds gives 2t <= R^2 and |W| <= 7R in the window.
  - TiltData inputs are now complete: window -> (H) -> window_bounds -> gap d_n = -7R - x_n -> farLeft_energy_le -> drift_thDrift_eq_of_energy (cut inactive) -> vpath_farLeft (hfar from |W| <= 7R < -x_n) -> contClosed splice -> eq_of_agree_of_separated after Tn -> AgreeWithin a.s. -> farStage_of_tiltData.
- 10T.8 CORRECTED and PROVED-B (12:40Z), board N8_2FarUnique (name checked free; staged as module 32; imports only Leo Sec2 Assembly2UpTo/Pathwise/Shift, oleans built, 0 sorry):
  - Correction: Leo's eq_of_agree_of_separated compares two FULL solutions. X with V_far is only a LOCAL v-solution (IsSLEPathUpTo up to min(tau_R, zeta_X)), so it does not apply as stated at 12:21Z.
  - Hybrid lemmas in Leo's generic setting:
    - agree_at;
    - agree_of_agree_before (U1): restart by IsSLEPathUpTo.shift, then UpTo.agree_of_lt_min;
    - not_lifetime_eq (U2): as not_lifetime_eq_of_agree with a local second solution;
    - not_threshold_of_agree (U3).
  - Use in TiltData, on a.e. omega:
    - U1 with sigma = Tn gives Y = X+V_far before min(zeta_Y, tau_R, zeta_X).
    - U2 rules out zeta_Y < min(tau_R, zeta_X).
    - On {zeta_X <= tau_R, zeta_X < zeta_Y}: X's w-path threshold_of_tendsto at zeta_X with limit (W, images) at zeta_X (images are continuous everywhere), then thr_farLeft_iff (far image < x_n < -7R <= W), then U3 applied to Y gives a contradiction. Hence zeta_Y = zeta_X there.
  - The remaining farLeft-specific glue for that last step (the images at zeta_X as the limit) is part of the TiltData assembly.
- Row 10 reduced to FarSetup, PROVED-B (12:50Z), board N8_2FarTilt (name checked free; module 33; extraction-free):
  - map_eq_stageLaw: a run's law is stageLaw k w (the exists_isStageLaw_of_traceStep witness + isStageLaw_unique).
  - FarSetup k w v R e: the exact analogue of Lib N6_1Tilt.GirsanovSetup, quantified over every density Z under which girsanovProcess B theta is Brownian. Its conclusion is a v-run Y with (weight P Z).map Y = stageLaw k v and AgreeWithin under weight P Z.
  - tiltData_of_setup goes through N6_1.girsanov_energy (as densityBound_of_setup). Agreement under weight P Z transfers to P by withDensity_absolutelyContinuous' (Z > 0 a.e.).
  - farStage_of_farSetup: N8_2Up.FarStage k from far-mark setups with e_n -> 0.
  - So row 10 = FarSetup (farLeft) = port of N6_1Setup.girsanovSetup.
- FarSetup pathwise part 1, PROVED-B (12:54Z), board N8_2FarAgree (name free; module 34):
  - vpath_far = geom_path + vpath_farLeft, as Lib vpath_beyond.
  - zpath_beyond: given a window at t (driver >= y >= x+d+1 on [0,t], t < life) and b' = btil while the driver is >= x+d up to time t+1, the far image path is a local v-solution driven by b' up to some sigma > t (delta from continuity of the driver at t).
  - Remaining FarSetup content:
    - (P) the pathwise AgreeWithin lemma: splice agreement before Tn + zpath_beyond + U1/U2/U3 + eta_eq_of_W_eq + the word bookkeeping (farLeft marks i < |w.left| read w's marks);
    - (M) the measure-level port of girsanovSetup with Tn := min(localStop r G, 1). Energy before Tn <= (c/(-r/4-x))^2. The seed radius r must also work for farLeft (x far).
- (P) PROVED-B (13:00Z), N8_2FarAgree.agreeWithin_far: pathwise AgreeWithin w R a b for v = farLeft w x c. Hypotheses:
  - the reference sample a: generated, continuous W/eta/V, w-path driven by B, seeds;
  - the tilted sample b: generated, continuous, v-path driven by B';
  - the splice before T > 0: b = v-images of a; T < a.life; driver >= x+d+1 on [0,T];
  - B' = btil while the driver is >= x+d up to time Tmax >= max(T+1, R^2/2+1);
  - x + d + 1 <= -7R; v ordered and ready.
  Proof:
  - T < b.life by U2 on the splice.
  - For a window time s < life: s < T comes from the splice directly; for s >= T, zpath_beyond at s, U2 (the horizon <= b.life) and U1 (agreement before the horizon).
  - V-clause bookkeeping: farLeft mark i < |w.left| has xL = w.xL (List.getElem_append_left); the right marks are equal.
  - eta by eta_eq_of_W_eq.
  - At t = a.life (a window time):
    - b.life >= t from the agreement before t;
    - b.life <= t, else w's threshold_of_tendsto at t (images continuous) -> thr_farLeft_iff (limg x <= x < x+d+1 <= W t, by closure from before t) -> contradicts U3 for b.
  - Values at t by continuity (eq_at_of_before).
  Remaining for row 10: (M) only, the measure-level port of girsanovSetup producing these hypotheses a.e.
- (M) DRAFTED (13:12Z), N8_2FarSetup.farSetup: FarSetup q w (farLeft w x c) R ((R^2/2+2)(c/d)^2/q) for ready w and farLeft, x <= 0, d >= 1, R > 0, x+d+1 <= -7R. It is a line-for-line port of Lib N6_1Setup.girsanovSetup:
  - stop: Tn = min(localStop r, 1); r seeds w and v with r/4 <= 7R;
  - Girsanov process = btil while the driver is >= x+d up to time R^2/2+2 (drift_thDrift_eq_of_energy + farLeft_energy_le + limg_le_start);
  - sample: sample_far; v-evolution: Assembly3.isIntegratedSLEEvolution_contClosed;
  - agreement: agreeWithin_far with T = Tn and Tmax = R^2/2+2.
- Row 10 CLOSED modulo compilation: N8_2FarSetup.farStage : FarStage q (q > 0), via N8_2FarTilt.farStage_of_farSetup_eventually (product coupling for the finitely many near marks), R' = max R 1, d_n = -x_n/2, e_n -> 0. No named missing input remains on row 10.
- Rows 15-18 reduced (13:31Z), new board module N8_2DownCouple (module 36, name checked free; imports N8_2Split; in 8.2/stage-next2.sh with the extraction-dependent group):
  - near_map_of_coupling (PROVED-B): a coupling J of mu and nu gives Near rho (J {rho <= dist (f p.1) (g p.2)}) (mu.map f) (nu.map g). Only J's outer measure is used, so the bad set need not be measurable.
  - DownCouple k Phi M (the single named premise for rows 15-18): for every eps, a tolerance rho and a measurable A (upLaw mass of A^c <= eps) such that every matched l in M rho with l.2 in A carries a coupling of the two downward noise fields (passWord of l.1 vs l.2), under which Phi(l.1, .) and Phi(l.2, .) are eps-close except on mass eps.
  - downMatch_of_couple (PROVED-B): DownCouple k Phi M -> DownMatch k (readKernel k Phi) M.
  - Hence N8_2Match.nearTop_of_matchTV needs, for one common matched family M:
    - UpMatchTV k M (rows 12-14);
    - DownCouple k Phi M (rows 15-18: C3 chart convergence, C4 Girsanov drop of the extra top mark, as in row 10, C5 thresholds from 8.1, C6 hull displacement from N8_2Hull);
    - N1's reading inputs (rows 2-4).
- Rows 15-18 reduced to local estimates (13:55Z). New board module N8_2DownArc (module 37; name checked free; imports N8_2Split, N8_2TV; DEP group, 8.2/stage-next2.sh):
  - downRead_eq (rfl): downRead k r = (arcRead k side rem ·).map (incident chart ∘ exchange). arcRead is the Pass.arc of the transformed noise; arcLaw k s u is its law under (passWord k s u).field k.
  - readKernel_eq: a reading Phi(r,y) = F r (arcRead … y), with F r measurable and arcRead a.e.-measurable, has readKernel k Phi r = (arcLaw …).map (F r). This is the kernel form consumed by N8_2Match.nearTop_of_matchTV / AuditRoot82.n8_2_body_check_matchTV.
  - near_map_self, near_of_trunc (generic, PROVED-B): (a) + (b) + (c) give Near (4 rho) (sum of the four masses) between the read laws, where:
    - (a) TV of the truncated laws;
    - (b) truncation displacement of each reading;
    - (c) closeness of the two readings of one truncated arc.
  - DownArc k F M: the single named premise for rows 15-18, with every bound at eps/4:
    - (a) = rows 16/17: C4 drift removal by Girsanov up to the ball exit, as in row 10's FarSetup; C5 thresholds, 8.1 word clause.
    - (b) = row 18: C6 hull displacement / transience after the exit; core in N8_2Hull.
    - (c) = row 15: C3 chart convergence on one truncated arc; Lib N8_2Kernel.kernel_uniform.
  - downMatch_of_arc (PROVED-B): DownArc k F M → DownMatch k (readKernel k Phi) M.
  - Why truncation is needed: with a far force point, the full-curve arc laws are in general not close in TV. The Girsanov density martingale does not converge to 1 globally, which is why row 10 also stops at the exit of B(0,R). So DownCouple's whole-noise coupling is not the route; DownArc replaces it as the target for rows 15-18.
- 13:58Z N8_2DownArc gains dist_map_map_le (PROVED-B, deterministic part of row 15): charts continuous on a compact K ⊇ trace and r-close on K read the curve r-close. Proof: N17_2Chart.map_eq, CurveBorel.dist_ofRaw, matchCost ≤ mc at the identity matching.
  - So (c) ⇐ truncated arcs stay in a compact K (true by construction for exit-of-ball truncation, in compactified coordinates) + C3 uniform chart convergence on K (Lib N8_2Kernel.kernel_uniform, Pommerenke 1.8/2.4).
- Structure note: input (a) of DownArc is the down-pass instance of the up-pass comparison. The down pass is a Pass, so its truncated arc law is the chain law of its stages: N8_2Markov.map_iterate_of_given + N8_2Chain.stage_given (7.3 fresh clause 1).
  - The per-step TV is FarStage (row 10: farStage, compiled pending), via N8_2TV.farStage_tv_on; the iteration is N8_2Iter.tvLe_chain_bounded.
  - Hence (a) and row 12 share one open piece: the concrete cursor Markov representation of a pass (N1 CodedCursor/stepCode). No separate analytic input is needed for (a) beyond C5 (8.1 word clause, audited premise N8_2Prem.N81Words).
- 14:02Z Row 12 / DownArc (a), shared open piece, traced to N1's drafts (board2/n1/n7_3_drafts/N7_3Geometry.lean, unverified, N1 lane):
  - CodedCursor; stepCode k s (Borel step on CodedCursor × HField); measurable_stepCode;
  - stepCode_matches_cursor: iterated stepCode = Pass.cursor n (record, word, done, past, field), on CursorGeom + regular steps.
  - With my N8_2Markov.map_iterate_of_given (fresh-input process ⇒ chainLaw of stop kernels) and N8_2Chain.stage_given (7.3 fresh clause 1), this makes the arc law of any pass a chainLaw.
  - Then N8_2Iter.tvLe_chain_bounded + N8_2TV.farStage_tv_on + N8_2FarSetup.farStage give the step-sum TV bound.
  - What remains after N1 exports: the state lift Ψ between the changed and original chains (N8_2Lift algebra, PROVED-B) and the a.s. CursorGeom/regularity events (N1).
- 14:04Z Row 15 in mass form: N8_2DownArc.measure_far_eq_zero (PROVED-B, pending compile). If every truncated trace lies in a compact K where the two chart readings are continuous and r0-close with r0 < eps/4, then DownArc (c) holds with mass 0.
  - So row 15 = uniform closeness on K of the incident charts of matched end histories.
  - The Lib source is N8_2Kernel.kernel_uniform: kernel convergence + UnifLocConn of the complements ⇒ TendstoUniformlyOn of the normalized maps (Pommerenke 1.8/2.4).
  - The genuinely open hypothesis for row 15 is UnifLocConn of the pocket complements along matched sequences (the up arcs), plus the normalization/compactification transfer to the half-plane charts. Neither is in the Lib.
- 14:05Z Row 18 / DownArc (b), plan for the deterministic part, using the stopped curve T γ = (γ.part 0 τ).join (Curve.const (γ.run τ)):
  - Lib N1_1Join.join_part: γ = (γ.part 0 τ).join (γ.part τ 1) for τ ∈ (0,1) and nondegenerate γ.
  - Lib CurveMeasCore.dist_join_le (the join is 1-Lipschitz for the max metric) gives dist γ (T γ) ≤ dist (γ.part τ 1) (const (γ.run τ)).
  - N8_2DownArc.dist_map_map_le, with a constant map, bounds the latter by the tail's sdist-deviation from the exit point.
  - Open for (b): measurability of an exit-time truncation T, and the transience estimate (after the exit of B(0,R) the arc stays near infinity with high probability; 9.2-type, as in row 13's N8_2Cap).
- 14:06Z Row 18 deterministic part drafted: N8_2DownArc.stopAt / dist_stopAt_le. For τ ∈ (0,1), a nondegenerate c with c.run τ ≠ c.run 1, and a tail trace in a compact K within sdist r of c.run τ, dist c (stopAt c τ) ≤ r.
  - Proof: N1_1J.join_part, CurveMeas.dist_join_le, dist_map_map_le with id vs the constant map.
  - Compiles in the next DEP iteration (after b-1221-1400). Imports added: N17_2Big, N1_1Join, N1_1Mirror, CurveMeasCore (closure S07–S09 clean).
