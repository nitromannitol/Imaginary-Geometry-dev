# Node 8.2 (lem:inwardshieldlimit): C1 plan, board-only drafts (exclusive per lead PLAN 06:09Z)

## Frozen statement (IGBlueprint/S08.lean:64, unchanged)
    theorem n8_2 (k) (hk : ordinary k) (M : Curve) (hm : Middle M) (u : Wall) (hu : u.valid)
        (h : u.top < 0) (b : ℕ → ℝ) (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n)
        (hb : Tendsto b atTop atTop) :
        u.shieldLimit (fun n => u.changeTop (b n)) k .left M
That is, WeakFor Curve.fd atTop (n ↦ shieldLaw k .left (u.changeTop (b n)) M) (shieldLaw k .left u M).
The statement checks against IG.tex 3248-3256: position b n → ∞ is the top in strip coordinates, and
the step -2·top turns the last displacement -w into +w (new top = -u.top, proved: changeTop_top).
There is no bottom condition.

## Inputs (nodes.tsv: 2.1 2.6 6.1 7.3 8.1 9.2)
- Proven frozen: n2_1, n2_6 (S02Path), n6_1 (S06), n9_2 (S09). Use them directly.
- Open, owned by N1: n7_3 (S07:35) and n8_1 (S08:51). Use their exact frozen statements as explicit premises
  h73 and h81 of the conditional root (Ahmed downstream rule).
- External: Pommerenke Thm 1.8 / Cor 2.4. These are already in main: Lib/N8_2Kernel (kernel_uniform,
  pommerenkeCor24), Leo's caratheodory_kernel_theorem, External.Pommerenke.cor_2_4.
- Note: 8.1's wall clause needs `u.moving v`, which fixes the number of steps. changeTop adds a step, so 8.1
  is used only inside the proof (the finitewalk continuation after the cut), not as the conclusion.

## Lean decomposition (modules N8_2*, names checked free in tree/main/all team branches)
A. N8_2Wall (drafted here): changeTop algebra.
   - sum_get, top_eq, val_eq, prior_eq, changeTop_top, val_changeTop, prior_changeTop, val_sub_prior_at_top.
   - passWord_changeTop_left: the left pass word gains exactly the extra left mark (-b, -2·top), the
     active ray from -X_n with left weight -2+w.
   - Next: changeTop_valid, inSide_changeTop.
B. N8_2Shield (drafted): reduction to the downward walk marginal.
   - continuous_of_fd and weakFor_map: Curve.fd is the dist of the MetricSpace Curve instance, and the Borel σ-algebra
     is the Curve σ-algebra (CurveBorel). So WeakFor fd is bounded-continuous convergence and transfers through
     continuous maps (integral_map).
   - The pocket chart is continuous only on closure half (pole below), so Continuous chart is false in general.
     The reading uses N6_3.foldChart chart (N6_3.continuous_foldChart from ContinuousOn on closure half), which
     agrees with the chart on curves in closure half (N17_2Chart.map_congr, N6_3.foldChart_of_mem).
   - shieldLaw_eq: shieldLaw = map readDown (map snd (directWalkLaw k s (u.inSide p))), given
     ∀ᵐ ab, InHalf ab (Measure.map_congr, then map_map).
   - shieldLimit_of_walks: 8.2 follows from WeakFor of the downward marginals in pocket coordinates, plus
     ContinuousOn of the incident chart and a.e. InHalf for u and every v n.
   Still to discharge:
   - ContinuousOn (incident M (-1)).chart (closure half), from Middle M via incident_spec/IncSpec and
     ofChord.StripChart.
   - a.e. InHalf, from h73 clause 3: the up and down passes are good, so their arcs are half-chords; the downArc is
     the retained chart image.
   - inSide_changeTop and |p.realInv (-b n)| → ∞ (boundary homeomorphism at the top).
C. Core (analytic, IG.tex 3263-3374): for valid w with top < 0 and c_n → ∞,
   (directWalkLaw k .left (w.changeTop c_n)).map shield' → (directWalkLaw k .left w).map shield' (WeakFor fd).
   C1 upward coupling to the start of the last connector. This uses outercluster (forced finite threshold) and
      bounded Girsanov (shiftmarks, inside 6.1/8.1 machinery). Records match with probability → 1.
   C2 the extra arc shrinks to the top in probability: O((R/X_n)^a), from n9_2 (variableprotected) after
      translation, with shieldorder for the cumulative protection.
   C3 downward chart convergence in probability: Jordan parametrizations, kernel convergence plus uniform local
      connectivity, then N8_2Kernel.kernel_uniform, then three-access normalization.
   C4 near-zero comparison: drop drifts to width δ at cost O(δ) (Girsanov); common Jacobi increments
      (chordalforces); dominated convergence; Gronwall.
   C5 continuation through thresholds and relaunches by h81 (finitewalk).
   C6 discarded hulls O(δ); inverse displacement O(δ); then δ ↓ 0 after n → ∞.
   h73 (7.3) supplies Sampler sampleStage, IsProbabilityMeasure of the pass field, goodness of up and down
   passes, freshness (fresh Dirichlet noise at each launch), and buffered walks being safe, i.e. everything that
   makes the conditional "resume by each conditional law given its matched record" legitimate.
D. N8_2Root: n8_2_of (h73 : <exact frozen n7_3 statement ∀ k s u>) (h81 : <exact frozen n8_1 statement ∀ k>) :
   <exact frozen n8_2 statement>, assembled from A-C.

## Exact S08 body patch (for lead integration; C1 does not edit S08), valid once D compiles
Import constraints. The lead's static audit of candidate63ae found 06:45Z; I re-verified on my tree:
- S06, S07 and S09 all have S08 in their import closure, so S08 can import none of them. The cycle path for S07 is
  S07 → S03 → integrated S03 proof (Lib.N3_2Left … N6_6Pocket, N15_6Q/P, Arms, Bridges, StripFactor, Labels,
  CutRecords, S10End, Story, S10Last) → S08.
- Lib-level strict substitutes with S08-free closures:
  - 6.1: `obtain ⟨K, -, hK⟩ := Lib.Koebe.norm_ratio_sub_one_le; Lib.N6_1.n6_1_of_distortion q hq hK`
    (N6_1Final: 1177 modules; Koebe: 1; neither contains S08).
  - 9.2: `Lib.N10_1.uniform_cap_estimate k (avoid k) (avoid k) hk (by unfold avoid; linarith [hk.1])`
    (N10_1MarkedTail: 1347 modules, no S08).
  - 2.1/2.6: S02Path's closure (1234 modules) excludes S08, so its roots, or Lib.N2_1/Lib.N2_6, can be used directly.
  - 8.1: same file, usable directly once proven.
  - 7.3: needs N1's Lib-level (conditional) 7.3 theorem with an S08-free closure (lead requested it from N1).
- Every N8_2* module must keep an S08-free closure. N8_2Wall, N8_2Shield and N8_2Kernel are verified free of
  S03/S07/S08.
Body:
    import IGBlueprint.Lib.N8_2Root      -- additive; N8_2Root imports N6_1Final, Koebe, N10_1MarkedTail
    import IGBlueprint.Lib.<N1 7.3 Lib root>
    theorem n8_2 ... := by
      exact Lib.N8_2Root.n8_2_of (<N1 Lib 7.3 theorem>) (fun k hk => n8_1 k hk) k hk M hm u hu h b hc hb
N8_2Root discharges 6.1 and 9.2 internally through the Lib proofs above, so only 7.3 and 8.1 remain premises.
Until N1's 7.3 is available, the root stays conditional at Lib level (N8_2Root.n8_2_of with h73 explicit).

## Honest status (updated; superseded entries kept below for the record)
Board drafts (none compiled yet, no sorry, all with intended closures free of S08):
- N8_2Wall: changeTop algebra, passWord_changeTop_left, top_inSide, inSide_changeTop, changeTop_valid.
- N8_2Couple: generic Polish-space coupling ⇒ WeakFor (weakFor_of_coupling, weakFor_of_coupling_approx,
  weakFor_fd_of_coupling_approx).
- N8_2Shield: weakFor_map, shieldLaw_eq (via foldChart), shieldLimit_of_walks.
- N8_2Half: N73 (exact frozen 7.3 statement as a Prop); walksInHalf_of_n73.
- N8_2PocketTop: strictMonoOn_Iio_or, pocketTop_of_boundary, boundary_of_middle, pocketTop_of_middle.
- N8_2Pocket: realPt_sign_notMem_trace, continuousOn_incident, incident_ispec, incident_side_left. Needs the
  approved N6_6PocketSpec/N15_6Cut extraction (extraction/).
- N8_2Root:
  - n8_2_of_parts;
  - pocketTop (PocketTop discharged);
  - topCore_of_coupled (CoupledTop ⇒ TopCore);
  - n8_2_of_core (h73 : N73) k hk (hmeas : PassesMeasurable k) (hcore : TopCore k) M hm u hu h b hc hb.
  The conclusion is the unfolded body of S08's Wall.shieldLimit (Lib cannot import S08); the S08 `exact` closes by defeq.
Remaining open:
  - NearTop k (one-sided Lévy–Prokhorov form; topCore_of_near via N8_2Prox; mixture-stable by near_bind) or
    CoupledTop k: the analytic content C1–C6 (IG.tex 3263-3374), from the exact 7.3/8.1 premises with 2.1, 2.6,
    6.1 and 9.2 (proved).
  - PassesMeasurable k: AEMeasurable bothPasses. Lead 08:05Z: discharged by N1's board draft
    N7_3OnePass.aemeasurable_bothPasses hk hw once verified; explicit premise until then.
  - 8.1 word clause: N8_2Prem.N81Words k (unfolded word-for-word; S08 passes (n8_1 k hk).1; audits/AuditN81Words.lean checks it).
S08 body (lead integration, once both are available):
  exact Lib.N8_2Root.n8_2_of_core <N1 Lib 7.3 as N73> k hk <PassesMeasurable source> <TopCore> M hm u hu h b hc hb
No MATH QUESTION: the statement matches IG.tex.

## PocketTop: exact route (next independent piece; all helper modules S08-free)
Let p := incident M Side.left.sign for a middle arc M. Then p.side = .left (N8_2Pocket.incident_side_left).
- PT1 (pocket ends): p.first = 0 ∧ p.last = 1, hence chart (pt 0) = pt 0 and chart pole = pole (StripChart ends).
  Template: N15_6Q.Land.last_eq (same argument with the chord ending at pole instead of realPt y). N15_6Q reaches S08,
  so the argument is re-proved, not imported. It uses the chart as a homeomorphism of compact closure half onto its
  image (ContinuousOn plus InjOn from StripChart), with the bank on the right side and the base on the left
  physical ray. N3_2FullBranch.map_branch consumes exactly (first = 0 ∧ last = 1) and is S08-free.
- PT2 (boundary order): t ↦ chart (realPt t) maps Iio 0 into the base ⊆ realPt '' Iio 0, injectively and
  continuously, fixing -1 (IncSpec). With the ends from PT1 it is a strictly increasing bijection of Iio 0, by IVT
  plus injectivity; Mathlib's Continuous.strictMono_of_inj pattern on intervals.
- PT3: N6_6.realInv_of_chart (S08-free) inverts it. So r ↦ |realInv (-r)| is strictly increasing and positive on
  (0, ∞), and tends to ∞ because chart pole = pole and the map is a homeomorphism at the end. That is PocketTop M.

## PocketTop: refined route (replaces PT1-PT3; no pocket-end lemma needed)
Let p := incident M (-1) for a middle arc M, φ-data from IncSpec/ofChord. Then p.side = .left (incident_side_left),
base = bank chart .left = chart '' (realPt '' Iio 0) (Pockets.base, Geometry.bank), and base ⊆ left.physicalRay =
realPt '' Iio 0 (ofChord clause 6).
- R1 (boundary function): for u < 0, chart (realPt u) = realPt (φ u) with φ u < 0, where
  φ u := (value (chart (realPt u))).re. φ is continuous on Iio 0 (chart ContinuousOn closure half, and realPt maps
  into closure half) and injective there (chart InjOn closure half, from StripChart). φ (-1) = -1 (IncSpec clause 3).
- R2 (monotone): a continuous injective real function on the interval Iio 0 is strictly monotone there, by the
  intermediate value theorem.
- R3 (ends): as u → 0⁻, chart (realPt u) → chart (pt 0) = M.run p.first, and as u → -∞ it tends to
  chart pole = M.run p.last (StripChart ends, continuity on compact closure half). Both limits lie in
  closure (realPt '' Iio 0) = realPt '' Iic 0 ∪ {pole}, and also on M.trace. For a middle arc,
  M.trace ∩ (realPt '' Iic 0 ∪ {pole}) = {pt 0, pole}: the open trace is in the open half, start = pt 0 and
  finish = pole. The two limits differ, since first < last and M is simple.
  If φ were decreasing, then lim at 0⁻ ≤ -1 would force chart (pt 0) = pole, i.e. M.run p.first = M.run 1, so
  p.first = 1 by simplicity, contradicting first < last ≤ 1. Hence φ is increasing, with φ → 0 at 0⁻ and φ → -∞ at
  -∞. So φ is an increasing bijection of Iio 0 (IVT).
- R4: N6_6.realInv_of_chart gives realInv (-r) = φ⁻¹(-r) for r > 0. Then |realInv (-r)| = -φ⁻¹(-r) is strictly
  increasing and positive, and tends to ∞. That is PocketTop M.
All inputs are S08-free (N6_6, N9_8D, N8_2Pocket); the only extraction needed is the approved one.

## 2026-12-21T08:54:03Z — modules added (board, uncompiled; staged for b-next-82)
- N8_2Up: C1 fixed marked prefix algebra:
  - farLeft, passWord_changeTop, reword_farLeft;
  - sites/cum/ready lemmas;
  - connect lemmas;
  - interfaces NewRootFar, AgreeWithin, FarStage.
- N8_2NewRoot: newRootFar proves N8_2Up.NewRootFar k from the InteractingSLE definitions. It is a separate module so a failure stays isolated.
- N8_2Down: downRead/downArc_eq (rfl), downKernel, DownGiven (+ downGiven_of_measurable from N73 and joint measurability), RecordNear, nearTop_of_records (NearTop ⇐ PassesMeasurable + DownGiven + RecordNear).
- The 8.2 body (audits/AuditRoot82.n8_2_body_check_down) has these premises:
  - N73 = n7_3;
  - PassesMeasurable (N1);
  - Measurable downRead (via downGiven_of_measurable);
  - RecordNear (C1 FarStage + walk iteration, C2-C6).
