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
