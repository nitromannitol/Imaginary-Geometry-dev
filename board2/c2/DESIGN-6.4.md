# 6.4 design (igc-c2), started 2026-12-20

Frozen n6_4 = clauses 1–2 (holder laws exist) + clause 3 (CommonPart).

## Level 1 (drafted 15:00–15:10 UTC; compiling once LQ allows)
- N6_4Holder: sideWord; clauses 1–2 (`holderLaw_holderDraw`).
- N6_4Retime, N6_4Product, N6_4Transfer, N6_4Paste, N6_4Common:
  `commonPart_of_sameEnds` reduces clause 3 to **hloc**: for the changed
  pockets C (of c) and D (of d), some probability ν ≪ sideDiskLaw C and ≪ sideDiskLaw D.
- N6_4AC: generic measure lemmas (cover / coupling ⇒ absolute continuity).

## Level 2 (hloc)
ν := law of an aux chord, mapped to physical coordinates; show ν ≪ each changed-pocket law.
Generic comparison (CompLemma), applied twice (F = F_C, F = F_D):
  v, w words; F : aux H → w-coords conformal, F(0)=0, F(∞)=∞, F real and
  matching (marks, heights, args) on ℝ \ J, where J is a compact interval on the
  far side carrying cumulative 0 ≥ avoid k in v (missed: n5_1, n2_5 at junctions).
  Conclusion: (chordal k v).map (map F) ≪ chordal k w.
Proof of CompLemma:
 (C1) Windows W_n = aux H \ nbhd_{1/n}(J), keeping both ends.
 (C2) One field coupling per n: frozen n4_1 clause 2 applied twice through
      a Möbius-transformed auxiliary word in coordinates T with T(J-point)=∞,
      so that T(W_n) is bounded. Clause 2 needs only `ordered`. Then
      N14_1.exists_common_observation. (The end at the target is essential:
      putting the far flank into J would make the end laws singular, since
      the mean difference near the corner is ~ arg, with infinite energy.)
 (C3) Path agreement on {X ⊂ W_n}: launch at the opening (Launch41,
      sheared nests as in 5.4), then continuation to completion:
      - boundary contacts: frozen n4_6 clause 2 (agreesPast), two charts;
      - interior tips: **N6_4Restart*** interior two-chart continuation,
        mirroring N4_6BoundaryContinuation: per-sample carriers built from
        int_restartHyp, receiving code (ae_receiving_code_agreement) and the
        normalized disk chart of the shared physical component at a fresh cut;
      - sup argument; end limit (simple chords reach the target only at time 1).
 (C4) Assembly: N6_4AC.map_ac_of_couplings.
Aux domain: explicit thin lens or pocket-of-modified-holder (to be decided
when C3 is done); everything above is generic in F.

Note found 15:40 UTC: after the first far-flank landing the remaining domains
correspond by an exact dilation in lifted coordinates (F(aux H \ K^X) =
w-H \ K^Y). Launch caps with random marks still cannot share one reference
graph, so small mark-free caps (as in 4.6) are kept.

## Level 2 node plan (16:20 UTC, after Level 1 commit 9657c510)
Generic comparison lemma C3 (flow-line locality), stated in H coordinates:
words v, w; Φ : SphereMap conformal injective on an open W ⊂ H (v-coords), Φ(0)=0,
Φ(∞)=∞, real with matched heights/marks/arg on a real open set I ⊂ ∂W; coupling J of
paired k v and paired k w (marginals ≪) with restrictField W h_v = coordField W Φ arg χ h_w a.s.
Conclusion: a.s., X.trace ⊆ Ŵ (= onSphere W ∪ realPt '' I ∪ {0,∞}) → X.map Φ = Y.
Proof skeleton: N14_1.eq_of_prefix_extension on c = X.map Φ, d = Y (N5_4.mapped_prefix_clock
for part/map), with three a.s. inputs:
 L2c launch: initial common prefix (Launch41 / N5_4 ae_mapped_cap_prefix pattern);
 L2d real tips: frozen n4_6 clause 2 on a countable family of affine images of one valid
     tCap over mark-free rational intervals of I, BankViews ⟨v, A.f, 0⟩, ⟨w, Φ∘A.f, arg⟩;
 L2e interior tips (N6_4Restart*): fresh cut = first hit of a rational closed disk B (X) and of
     Φ(B) (Y), both PrefixStops; per-sample receiving tests at these cuts (mirror of
     N4_6BoundaryFamily with aliveHitN stops in place of landingStopN); common physical
     component of (window − past) via the N4_6 DiskCharts / ReceiverCharts, using a "big cap":
     a rational Möbius image of a valid tCap over a mark-free interval of I whose inside
     contains the window (so C.valid, A.good, B.good hold literally and the N4_6 receiving
     helpers apply unchanged); reference launch = bare (turned) launch; deterministic
     comparison mirrors N4_6LandingCompare at an interior tip.
Then: L2a aux lens domain (explicit Möbius ∘ power ∘ Möbius chart, aux word, n5_1 at J),
L2b field couplings on W_n (n4_1 clause 2 twice through a Möbius word with a J point at ∞,
N14_1.exists_common_observation), L2g assembly (N6_4AC.map_ac_of_couplings → hloc).
Order: L2f/L2d first (frozen tools, deterministic), then L2e, L2c, L2a/b, L2g.

## L2e interior continuation — plan as of 2026-12-20T18:57Z
1. Deterministic turn: N6_4Landing, Hull, TwoChart, TwoTurn (drafted). TwoChart.tip_turn gives μ → 0 at the tip.
2. Link to the cap receiving framework. Take a cap C with the interior tip region inside, bank views A = X coordinates and B = A via f. Let P be the shared physical map onto a component of C.inside minus the past, with P → tip at 0, and set E = post_A∘P, E′ = post_B∘P.
   - Then E′ = ψ∘E and α′ − α = μ∘E exactly. The B.a = M.a∘A.f + A.a identity rules out any 2πk ambiguity.
   - So α′ and α have the same turn at 0, giving n = m from tip_turn with no further anchor.
   - α and α′ then have constant turns on the base interval (common_boundary_turn), so receiving_piece with the same index i applies to both.
3. Remaining new pieces:
   - interior shared component and normalization at a fresh cut;
   - interior receiving_piece (the 4.6 one uses landingEnd only for t < life, the reword cum, and zipChart_geom);
   - the reference reword weight at an interior tip (v = 0);
   - verification of the TwoChart hypotheses from the read prefix agreement (trace_sub, trace_eq, the anchor ray beyond the visits).

## L2e interior physical framework — decision at 2026-12-20T19:24Z
Problem: the 4.6 receiving windows are rational half-disks centred on the physical real line (rationalWindow), and a cap's flat must be a mark-free interval of one ray (A.good). For an affine or Möbius A.f, a half-disk window with a mark-free base cannot contain an interior tip lying high above a mark cluster, or just above the excluded neighbourhood of J. Real Möbius maps preserve the 90° angle of half-disks, and any convex region containing such a tip and a base outside the excluded set must cut that set.
Decision:
1. Physical coordinates are v-coordinates up to translation (A.f = capMap c 1, B.f = Φ∘A.f via N6_4Bank). Caps are sheared half-disks N37_3Mu.tCap 0 ε k ρ (tCap_valid is already proved): the flat stays short while the head is wide.
2. Interior windows are rational open disks inside C.inside, with my own IntDiskCharts/IntReceiverCharts. Their existence comes from the generic exists_prefix_inverse, measurable_histOpening, exists_normalized_physical_lift_code and exists_history_launch, so the random-kernel part is not redone. The tests come from the generic ae_interior_receiving_family (72e17571) and the pieces from the generic interior_receiving_piece.
3. In L2a, the excluded neighbourhood of J is a closed rectangle E_n = [e₁, e₂] × [0, h_n] ⊃ J, and W_n = H \ E_n. Covering lemma: every z₀ ∈ W_n lies in a rational translated tCap avoiding E_n with a mark-free flat on one ray. If z₀ is above E_n, use a far-side base and large k. If z₀ is beside E_n, use a base adjacent to x₀ with e^{k y₀} = 2 and ρ = 2y₀.
4. Turn index: α′ − α = μ∘E with the TwoChart μ, so n = m by TwoChart.tip_turn, which replaces the boundary_turn_eq anchor.
5. Shared component and same opening at an interior tip come from the identity postPhys_B∘ψ = postPhys_A on small half balls, together with ψ → 0 at the tip (TwoChart). There is no forward set.

## L2 remaining plan — 2026-12-20T21:05Z (after C3 = N6_4Locality.ae_map_eq_of_cover)
Source: IG.tex lem:holdermiddle proof (2437–2493).
- ν := the auxiliary chord law. The aux domain is a thin lens over the shared compact base interval (in coordinates with ∞ moved onto the holder off the ends), with base readings and holder weight b near the ends and weight 0 (cum 0) on a closed arc J covering the artificial side. ν ≪ sideDiskLaw C and ν ≪ sideDiskLaw D, each by C3 + N6_4AC.map_ac_of_couplings. That gives hloc of N6_4Common.commonPart_of_sameEnds.
- Aux coordinates: the aux chord runs 0→∞ in H. J_aux ⊂ (−∞,0) is a compact interval (my convention: matched I = ℝ \ J_aux ⊇ Ioi 0). M_C.f = T⁻¹ ∘ chart_A is explicit and defined on all of H. M_D.f = Φ_CD ∘ M_C.f with Φ_CD = χ_D⁻¹ ∘ χ_C on the shared neighbourhood.
- Window n: W_n = H \ E_n, with E_n a closed rectangle ⊃ J_aux (DESIGN 19:24 item 3), and M_n = M restricted to W_n. The covering family is rational sheared tCaps fitting W_n. A_n = {X.trace ∩ E_n = ∅} covers ν-a.s., because the aux chord misses J_aux (cum 0 > κ/2−2 for flowing k; IG openprotection/farvertex). Find the lib lemma or prove it.
- L2b field coupling per n (the core new analytic node):
  - S(z) = z/(1 − z/j), j ∈ J_aux, sends j ↦ ∞, fixes 0, and sends ∞ to −j > 0. S(W_n) is bounded.
  - Frozen n4_1 clause 2 (Corridor.fits allows f → boundary of V at contacts; the word only needs to be ordered) is applied twice with one reference word u_S in S-coordinates:
    - (i) f = S⁻¹, V = hWin, m = v.mean;
    - (ii) f = M.f ∘ S⁻¹, m = w.mean.
  - u_S has marks at the S-images of the matched marks plus −j (the chord end), with heights v.heights∘S⁻¹ − χ·(boundary arg of (S⁻¹)′).
  - matched: mean_ext limits at non-mark contacts, plus HarmRemovable.tendsto_zero_of_finite at the jump points {0, −j} (the same mechanism as N5_4CorridorField.equivalent_buffered_fields).
  - Equivalent transitivity, then N14_1.exists_common_observation (fst = v.field exactly), then convert coordField Ob S⁻¹ equality into restrictField W_n = coordField W_n M.f M.a (coordField composition and injectivity), then lift to pairs as in N5_4CommonFields.corridor_graph_marginals.
- Side s = left: mirror by conjugation, or a mirrored anchor lemma (exists_int_anchor uses Ioi 0 ⊆ I). Decide when wiring.
- Order: L2b generic (Möbius reference word, fits, coupling); then L2a geometry (lens chart, MatchCharts, covering); then the miss-J lemma; then L2g; then S06.

## L2a/L2g concrete plan — 2026-12-20T21:53Z (after the generic L2b: FieldMob … FieldCorr)
Generic comparison lemma (N6_4Compare), next:
- Inputs: one MatchChart M : MatchChart v w with W = aux H, and a decreasing family of buffered windows W_n = H \ E_n, with E_n ⊃ J_aux.
- For each n:
  - FieldCorr.exists_field_coupling (W' = W_n, W'' = W_{n+1}-type buffer), then FieldPull.exists_pair_coupling, giving J_n.
  - Restrict M to W_n.
  - Locality.ae_map_eq_of_cover with the sheared-tCap cover of W_n (DESIGN 19:24 item 3).
- Then N6_4AC.map_ac_of_couplings with A_n = {trace ⊆ W_n ∪ I_n ∪ ∞}. The cover uses: the aux chord misses J_aux a.s., and its trace is compact.
- exists_pair_coupling must give equality for the v-marginal; map_ac_of_couplings needs fst = μ exactly. Strengthen it (additive change).

Explicit aux lens (L2a), in C's round coordinates:
- Round coordinates: the Möbius image of C's pocket H with a holder point sent to ∞. The base becomes [α, β]; the shared neighbourhood N contains a relative neighbourhood of [α', β'] ⊃ [α, β], with corners α' < α and β' > β on the holder flanks.
- L = lens over [α', β'] with small opening angle θ, so L ⊂ N.
- ψ(z) = ((z − α')/(β' − z))^{π/θ} : L → H. Its inverse is explicit: (α' + β' s)/(1 + s) with s = w^{θ/π}.
- g(t) = (t − p_α)/(p_β − t) with p_α = ψ(α), p_β = ψ(β). The aux map is g ∘ ψ : L → H, sending α ↦ 0 and β ↦ ∞.
- In aux coordinates:
  - J_aux ⊇ [−1, −p_α/p_β], the arc and the corners.
  - The flanks are (−p_α/p_β, 0) and (−∞, −1).
  - The base is (0, ∞).
- M_C.Φ = m⁻¹ ∘ ψ⁻¹ ∘ g⁻¹, where m is the round chart.
- Lift: the arc turns by 2π. The inverse round chart m⁻¹ has its pole at β with a 2π jump (as mobArg), so the lift → 0 on all of I = ℝ \ J_aux. This is IG.tex's "−1/w at the common pole".
- M_D.Φ = (chart_D⁻¹ ∘ chart_C) ∘ M_C.Φ, defined since L ⊂ N.
- Aux word v:
  - right marks: the C base marks pulled back by M_C;
  - left marks: (0, b), (j_near, −b), (j_far, +b), so cum = 0 on J_aux.
- ν := (chordal k v).map (map (chart_C ∘ M_C.Φ)) = (chordal k v).map (map (chart_D ∘ M_D.Φ)) a.s. Then ν ≪ sideDiskLaw C and ν ≪ sideDiskLaw D by the comparison lemma and AbsolutelyContinuous.map.
- Miss-J lemma: cum 0 > κ/2 − 2 for flowing k. Find it in the n5_1/n2_5 lemmas (openprotection/farvertex).

## L2a concrete construction — 2026-12-20T22:48Z (after chordal_map_ac = N6_4Compare)
Everything is done for right-normalized pockets: chart ∘ s.toRight, word s.select swap id. Side left reduces by N15_3.chordal_swap and inChart_toRight_invol.

C-coordinates (side right):
- base (0,∞), entry 0, exit ∞, holder (−∞,0).
- K_C := chart_C⁻¹(d[u,v] ∩ closure dom_C) ∪ chart_C⁻¹(c[a,b]) is compact in closure H (in ℂ) and misses [0,∞). So arg ≥ α₀ > 0 on K_C.

Aux chart, explicit, with parameters ρ ∈ (0,1) and γ ∈ (0,1):
- G(t) = (ρ^{1/γ} + ρ^{−1/γ} t)/(1+t), a real Möbius with positive determinant.
- M2(u) = (u − ρ)/(1 − ρu).
- f_C(t) = M2(G(t)^γ), using principal cpow.
- Values: f(0) = 0, f(∞) = ∞, f(−1) = −1/ρ, f(−ρ^{2/γ}) = −ρ.
- J_aux = [−1, −ρ^{2/γ}]. I = ℝ \ J_aux has two parts:
  - (−ρ^{2/γ},∞) ↦ (−ρ,∞): entry flank and base;
  - (−∞,−1) ↦ (−∞,−1/ρ): exit flank.
- Lift: a_C(t) = 2·arg(1 − ρ·conj(G^γ)) + (γ−1)·arg G − 2·arg(1+t). Its limits are 0 on both parts of I: the 2π from M2′ beyond 1/ρ cancels the −2π from G′ beyond −1.
- Avoiding K_C: M2⁻¹ → id uniformly on K_C as ρ → 0, so arg M2⁻¹(K_C) ≥ α₀/2; then take πγ < α₀/2. Hence f_C(closure H) ∩ K_C = ∅.

M_D and the shared region:
- M_D.f = τ ∘ f_C with τ = chart_D⁻¹ ∘ chart_C.
- Needed facts:
  - (D1) entry_C = entry_D and exit_C = exit_D: first_D = φ(first_C), using no contacts strictly inside a pocket interval.
  - (D2) chart_C(f_C(H)) ⊂ dom_D: it is connected, misses d.trace (the rest of d lies in c.trace) and meets dom_D near a base point.
  - (D3) The bases agree, and the end flanks are common arcs.
- Lift of τ: a_τ = arg_C − arg_D∘τ (pocket calibrations).
  - Limits are 0 on the base.
  - On the flanks: reflection (QuantumZipper.CA.exists_reflection_extension) across (−ε,ε) at the corner 0, and across the corner ∞ in −1/z coordinates. τ′ is real positive there, so the lift is locally constant in 2πℤ and equals its base value 0 through the corner.

hloc:
- ν := (chordal k v_aux).map(·.map(chart_C ∘ Φ_C)).
- ν ≪ sideDiskLaw C by chordal_map_ac(M_C) and map.
- ν ≪ sideDiskLaw D by chordal_map_ac(M_D), using chart_D ∘ Φ_D = chart_C ∘ Φ_C on closure half.
- Aux word v_aux:
  - right marks: u_C right marks pulled back by f_C⁻¹ = G⁻¹ ∘ (·)^{1/γ} ∘ M2⁻¹ on the base;
  - left marks: (0,b), (−ρ^{2/γ}, −b), (−1, +b).

Files, in order: N6_4LensMap (explicit f_C, lift, boundary values) → N6_4LensChart (M_C) → N6_4Shared (D1–D3, K_C) → N6_4Trans (τ, reflection, M_D) → N6_4Hloc → S06.

## M_D and hloc as implemented — 2026-12-21T00:34Z
- LensSetup E p q ρ γ bundles: the two changed pockets around the middle portions; LensOK; and avoidance, i.e. lensF(H ∪ lensI) misses badSet (nchart p) (midSet E). The lens is chosen by exists_lens_avoid applied to badSet_props.
- ΦD := InverseOn (nchart q) (closure half) ∘ nchart p ∘ lensSph; fD := localCoord ΦD; aD := lensA + narg p ∘ lensF − narg q ∘ fD.
  - lens_shared: shared_dom applied to L = lensF '' H, with base anchor lensR 1.
  - lens_image_sub: closure argument giving nchart p (lensSph Y) ∈ nchart q '' closure half for every Y in closure half, using only the interior.
  - Boundary reals, ΦD_real:
    - positive → q.base (base_eq), so a positive real;
    - zero → zero (the entries agree);
    - negative → open arc of p off c[a,b] (avoidance) → open arc of q (arc_shared via φ/ψ) → a negative real.
  - Lift: ntrans_lift (TransRaw) composed with lift_lensF; the left side is handled by mirror conjugation inside narg/ntrans.
  - Monotone: strictMonoOn_re (reflection) on (−lA²,∞) and (−∞,−1); across the two parts by IVT on [y,0] plus injectivity.
  - arg_lim: the base limits come directly from narg_lim. The near part (−lA²,∞) uses anchored_turn with anchor 1. The far part x<−1 uses far_turn in the −1/z coordinate, which also gives |aD| ≤ 7π near ∞ (the hfarA input of chordal_map_ac).
  - Marks and cum on the base transfer by pocketRadius q r = pocketRadius p y whenever nchart q (realPt r) = nchart p (realPt y). At the corner, cum right 0 is matched by cum_zero_transfer: the marks pulled to 0 are those below every radius, and the two pockets have the same radius range because their bases are equal.
- hloc_of: ν := (chordal aux).map(·.map (nchart p ∘ lensSph)).
  - ν ≪ sideDiskLaw C: lens_ac, then the map by nchart p; sideLaw_eq rewrites the side law in the normalized chart, with chordal_swap for left pockets.
  - ν ≪ sideDiskLaw D: lensD_ac, using nchart q ∘ ΦD = nchart p ∘ lensSph on closure half (a.e. traces).
- S06 n6_4 := ⟨holderLaw_holderDraw c, holderLaw_holderDraw d, commonPart_of_sameEnds … hloc_of⟩.

## Module map and verification state — 2026-12-21T04:21Z
The import chain is linear, so the build must go in this order:
- LensAvoid ✔ (cf83793f)
- Reflect ✔ (7ebb29f3)
- FarTurn ✔ (09a3d3db)
- Shared (b62)
- TransRaw (b62)
- Trans (b62)
- Hloc (b62)
- S06 n6_4 body

| module | role | key results |
|---|---|---|
| N6_4LensAvoid | choose (ρ, γ) | continuousOn_arg_Hbar; M2i inverse of the outer Möbius map with norm bound 2ρ(1+R²); exists_lens_avoid (least argument α of K, γ = α/4π, ρ below a uniform-continuity modulus) |
| N6_4Reflect | regular turns | exists_reflect (Schwarz reflection across matched reals), turnRegular_of, strictMonoOn_re (convex real windows) |
| N6_4FarTurn | corner at ∞ | atInf F = −1/F(−1/z) is regular on (−1, 1); far_turn gives zero limits on x < −1 and \|a\| ≤ 7π near ∞ |
| N6_4Shared | two pockets of the same chord pair | normalized nchart = chart ∘ toRight; first/last/base equal (base_eq); badSet compact and missing [0, ∞); shared_dom (a connected set of lens values with one base contact lies in q.dom) |
| N6_4TransRaw | chart transition | lcInv, τraw, its derivative and argument; ntrans in normalized coordinates (mirror for left pockets) and ntrans_lift |
| N6_4Trans | M_D | LensSetup; ΦD = (nchart q)⁻¹ ∘ nchart p ∘ lensSph on the closed half-plane; fD, aD; real boundary classification; monotonicity by IVT and injectivity; flanks by anchored_turn and far_turn; chartD : MatchChart (auxWord) (tgtWord lD); aux_ac; lensD_ac |
| N6_4Hloc | hloc | pmarks/pocketWord in right form; sideLaw_eq; marks_transfer and cum_transfer by the radius identity; cum_zero_transfer through equal radius ranges; hloc_of |

S06 body: replace only the `sorry` token (keep `:= by`) with `exact ⟨holderLaw_holderDraw …, holderLaw_holderDraw …, commonPart_of_sameEnds … (hloc_of …)⟩`. The scratch check-frozen run gives 0 breaches and lists n6_4 as proved.
