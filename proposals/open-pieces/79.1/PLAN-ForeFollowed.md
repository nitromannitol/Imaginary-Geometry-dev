TRUE AFTER CORRECTION OF THE PLAN. `fore_followed` looks true as stated. (1) `cm_gau`/`ae_shift` are not enough for step (ii). (2) The shortest way is a third one: nodes 24.1 and 4.1 (both strict) replace (i) and (ii). It gives all FRESH times (the tip is not on the earlier path), hence the whole theorem for r >= q*lam/2. (3) For r < q*lam/2 every version so far, the plan in NOTES-SecondLine.md and (b) included, misses the times at which the second line touches its own earlier winding inside Omega. They need one more piece (C below); its key tool is already in the library of 27.4.

Paper check of 23 December 2026. No Lean run: the signatures below are not compiled, and a second reader has not checked them.
Notation: Lib = IGBlueprint/Lib, root = SecondLine.lean in this folder (line numbers may differ by a few). K = p.q, lam = pi/sqrt K, rho = right+left+2 = r/lam-2.
"Clause" is `Clause k s Ω Z W φ t` of Lib/N79_1FollowedTransfer.lean, the same as `FollowedAt`.

## 1. Is (ii) enough as it stands? No.
Cutoff * difference vanishes on the curve and not near it. The missing statement (true; bounded energy gives densities bounded in L^2, and these pass to the limit):

    theorem ae_shift_limit {U A : Window} {ν : Measure (Fld U)} [IsProbabilityMeasure ν] {M G : Fld U}
      (hU : ZBAdmissible U) (hAU : A ≤ U) (hc : Gau A ν (fun T => T) M)
      (ψ : ℕ → zsSub ((⊤ : Opens ℂ) : Set ℂ)) (hψ : ∀ n, tsupport (ψ n).1 ⊆ points A) {E : ℝ}
      (hE : ∀ n, greenCov (points A) (lapOf U (ψ n).1) (lapOf U (ψ n).1) ≤ E)
      (hG : ∀ φ : Test U, Tendsto (fun n => ∫ z, (ψ n).1 z * φ z) atTop (𝓝 (G φ))) : ν.map (· + G) ≪ ν

Do not prove it. The second clause of `n4_1` (S04Local.lean; `Corridor.comparison`, Windows.lean) is strict and says the same for the field in a random domain V with its conditional mean m, up to the boundary, if the means agree there. The first clause and 24.1 even give path and field together.

## 2. Which way
- (ii) + missing statement: also needs the radial Girsanov step `path_ac` (sorry) and the law of the field given the path. About 900 lines, fresh times only.
- (b): true in exact form (up to the exit from B the weighted coupling is the other one), but it needs a restart, the same limit statement and uniqueness up to a stop. Longer.
- Third way. `n24_1` (S24Window.lean l.17) holds for EVERY legal circle word: (path up to the exit from the R-cap at the tip, field in the 2R-cap) is equivalent to the chordal pair of `o.word`. By `n4_1`, first clause, two chordal words without marks in the 3R-cap give equivalent pairs. So near a tip at a rational time s the fore word and the one-mark word have equivalent laws of (path, field), and `disk_followed` passes over.

Calibration, checked by hand: with C = pi*chi/2 + (lam/2)*sum rho_i(1-2*turn_i) the boundary values next to w are pi*chi/2 ± lam - (strength-chi)*angle. foreWord (right: turn 0, 2: turn 0, left: turn 1) gives exactly `refC p + p.d`; the one-mark word `reciprocal W (W+π/2-2π) p.ρ` gives `refC p`. The strengths agree. So both words read the SAME `localField`.

## 3. The pieces, in the order of proof
Notation: `o' := { o with a := a' }` (same z, R, x), so no casts. L' = the kernel of `N21_1Final.n21_1` for `p.q 0 (refC p)`; b' = the one-mark word above with the driver of a'.

S1 (120 lines) `Equivalent (o.reference q) ({o with a := b}).reference q` if o.a.w = b.w, both valid, all |location| > 3R. Uses `n4_1` first clause with `openingDiskNest R (2R) (3R)` and `N4_6.idLaunch` (Lib/N24_1ReferenceGraph.lean l.529-580).
S2 (150) `o.localField q 0 C = ({o with a := b}).localField q 0 C'` if the drivers, the strengths and C - (lam/2)*sum rho_i(1-2*turn_i) agree. DiskWindow.lean (`calibration`), DiskMean.lean (`harmonic`).
S3 (40) `(L a').map (cut, localField) ≪ (L' b').map (cut, localField)`. `n24_1` twice, S1, S2.
S4 (120) Deterministic: `Reg o r`, `Reg o r'`, equal cut, equal localField, 0 < t < o.time r: Clause for (r', φ') gives Clause for (r, φ). `cut_inj` (Lib/N24_2FinCap.lean l.195); the ray reads only the field in a small ball.
S5 (80) For a legal a' with all gaps in (0,2π) and o' as in S1: for L a'-almost all y, Clause for all 0 < t < o'.time with tip in D\{0}, for one fixed dense family. `disk_followed` for b', `ae_map_pair` (root l.4097), S3, S4.
S6 (250) Restart at a fixed rational s: for L(foreWord)-almost all y, if the opening (z,R) at the word of time s is as in S5, then Clause at every t in (s, s+time) with tip in Ω and not on the path up to s. Pattern: `ae_follows_after` (Lib/N79_1FollowedRestart.lean l.526) with a constant stop; `clause_of_rest`, `ae_charts`, `measurable_clauseQ`, `ae_of_given_analytic`.
S7a (200) Deterministic: at a fresh time t > 0 with tip in D\{0} all gaps are in (0,2π). For almost every s < t the gap is in (0,2π) (`ForceEq.ae_mem`, Lib/N23_1FinMono.lean l.99). A boundary point of the domain at time s is swallowed before t only if the path after s touches the old boundary; near a fresh t it does not, because a small loop would close in the cover, against `force_tip`.
S7b (150) Covering: a fresh t has a rational s < t and an opening (j/3+i, 2^-n), j = 0..3, x = (7/4)2^-n, valid, marks outside 3R, t-s < time. Four poles against three marks; the gaps stay away from 0 and 2π near t by S7a; the time by `radialTip_small_cap` (Lib/N23_1SmallCaps.lean l.16: t < δ²/64, oscillation ≤ δ/4).
S8 (60) `fore_followed_fresh`: Clause at all fresh times. S6 for countably many (s,j,n), S7.
S9 (150) r >= q*lam/2: almost surely every time with tip in D is fresh. An interior contact lies next to W on its arc, with cumulative weight 0 or rho, both >= K/2-2; near the contact it is inside a fixed cap; `n24_1` and `n5_1` (S05.lean) exclude it.
S8 + S9 = `fore_followed` for r >= q*lam/2.

Members: openings in S7b; L' by 21.1; b' is legal since rho > -2; words restarted from foreWord stay legal, since right, right+2, rho, left, left+2 are all > -2.

### C. r < q*lam/2: contact times (tip t = tip u, u < t, inside Ω)
Why they are missing: there all gaps are 0 (or all 2π), so "until a gap is δ-close" and S7 stop before them. A restart must lie before u, and between u and t the path may touch the stub with weight right or left < K/2-2, where the one-mark law is singular. `disk_followed` handles them for one mark by the plane line (28.2), which is not available for line 2: the law of line 2 given a stub of line 1 is not strict (37.2 is open).
C1 (300) Ray side: when a ray b of an ordinary family lands on a ray a (height gap D₀ > 0), b runs on, up to the exit from a cap, as G(field in the cap), G the graph of `.one e.opp 0 (D₀/lam-2)`, and the chart of the cap depends only on a and b up to the landing. `n36_1` (strict) gives this with "∃ R", without the dependence, and that is not enough to compare with the path. The dependence is in the library for the one-mark chord: `ae_boundary_receiving_record` (Lib/N27_4StoppedRecord.lean l.28). At ALL landings at once, with a chart F(K) that is any measurable function of the history K, the triple (J K, segment, field) avoids every set S whose sections are null for the local reference. What remains is to pass from the chord to the rays: `n27_5` with the test "avoids S", as in `side_graph` (Lib/N27_4Fin.lean l.46).
C2 (150) Path side: for rational σ let T be the first full fusion after σ. `n35_2` (strict, `lastFusion`, exactly for total < K/2-2) says: T is a record stop and the rest is the coupling of `.one w w ρ`. With `n24_1` the path after T is G(field in the cap), all later contacts in the cap included.
C3 (300) Given the path up to T and the two helper rays up to their hits of it, the field near the tip is absolutely continuous to the reference in both charts. `n25_1` with the background "domain at time T", `n4_1` both clauses.
C4 (150) So path and ray agree from T to the exit from a common cap. C1-C3.
C5 (250) Deterministic: for a contact t take rational σ < t close to t; then T ≤ t and t is in the cap. Before T the path is one ray (S8, `staysMerged` P39 144d07a03329, `continue_gen` there). Clause at the older visit u by induction on the number of windings.

Tests. K ≤ 2, 2 < K ≤ 8/3, 8/3 < K < 4: 24.1 and 4.1 need only q > 0; 8/3 matters only for contacts of a helper ray with itself, which P39 covers. r < q*lam/2: S1-S8 hold for the fresh times, C is needed, for every K. Weight near -2: legality is all that is used; S7a needs positive gaps only at almost every s.

`fore_edge`: 24.1, 4.1 and the restart S6 serve it, S5 does not; compare there with a CHORDAL word that keeps the near mark (right or left) in the cap and use `n5_2`, second clause; t = 0 comes from 24.1 without restart.

## Who uses it
`fore_inside` (root l.4411), then `line_reference_second`. The interior clause of `follows` (root, before l.837) asks for all t with A.run t in the strip, so contact times cannot be dropped there.

## Not checked
The proof of `ae_follows_after` beyond its first 120 lines; how `ae_boundary_receiving_record` passes through the test of `n27_5` to rays (C1; 27.4 and 27.5 are "modulo" in docs/nodes.tsv); that `partFollow_all` (PartFollow.lean) closes `followed_gap`; line counts are estimates.

## First in Lean
S1 and S2: short, and they decide whether the third way works. S4 and S7a can run in parallel. In C start with C1; C2 is independent of it.
