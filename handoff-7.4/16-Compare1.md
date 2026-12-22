# 7.4/16 · Compare1

File `IGBlueprint/Lib/N7_4Compare1.lean` (1319 lines). Requires: 7.4/03 to 7.4/15 and AmbientTerminal.

**State.** Only 2 errors were reported in the old census because the first ones stop the 1250-line proof; expect many more.

## Statements (exact, copied from the file)

```lean
theorem comparison1 {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (h72 : N7_2At k) (h73 : N7_3At k) :
    let u_rem := physRemaining s (p.wall s)
    let qU := fun U : Curve => incident U s.opp.sign
    let U_code : Curve × HField → Curve := fun z => ambArcCode p k s z.2
    (∀ᵐ U ∂(restrictedPaired p k).map U_code,
      U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
      (u_rem U).valid ∧ (∀ i, (u_rem U).diff i ≠ 0) ∧
      (∀ x : ℝ, 0 ≤ x → (u_rem U).val x ≤ 0) ∧
      physDescribes s (p.wall s) U (u_rem U) ∧
      (p.afterUp s (qU U) (u_rem U)).valid ∧ (p.afterUp s (qU U) (u_rem U)).endsOK) ∧
    Given (restrictedPaired p k) U_code Prod.fst
      (fun U => inChart (qU U).chart ((p.afterUp s (qU U) (u_rem U)).ordinaryLaw k)) := by

```

## Route

n2's proof is kept; it was drafted without a compiler, so the errors are elaboration errors, not gaps in the mathematics, unless noted here.
Input: `ambient_terminal_pocket_fresh` gives the conditional law of the terminal pocket field given the ambient arc U. Reading the chordal curve in that field and in the ambient field gives the same curve (steps 3 and 4), so the middle curve in the pocket is the chordal curve of the new profile; conditioning on avoidance gives the restricted law (step 5).
Cut the proof first into lemmas: (a) steps 1 and 2; (b) opening prefix when `(p.wall s).bottom ≤ 0`; (c) opening prefix when `0 < (p.wall s).bottom`; (d) the fiber match; (e) step 5.

Outline of `comparison1` (comments of the proof; line numbers of today):

- l.99: 1. Terminal freshness + geometry on `P` + disintegration `P = (P.map U) ⊗ₘ κ`:
- l.146: Helper: push any `P`-a.e. property onto `P.map (ambArcCode p k s)`-a.e. `U` and `κ U`-a.e. `h`
- l.164: 2. Fixed universal `G_int`, `G_real`, `D_poly`, `R_poly`, `D_real`, `R_real` for `w₀ = p.actual k` and `sd = s.opp`
- l.177: Fixed `a` sample carrier on `P` (`FixedPolySamples` + `trace_ne_of_bad` + mark avoidance)
- l.210: 3. `U`-a.e. geometry + opening prefix agreement on every `κ U`-fiber (BOTH `bottom ≤ 0` AND `0 < bottom`)
- l.238: 4. Core fiber theorem: for `P.map (ambArcCode p k s)`-a.e. `U`, on `κ U`, letting `M' := G_{v_U} (R_inp (U, h))`:
- l.249: Prepare the opening prefix event ONCE on `P`, dispatching on `(p.wall s).bottom ≤ 0` vs `0 < (p.wall s).bottom`
- l.252: Use `opening_prefix_match_at_zero_inv` with ONE `U`-independent `G_id` family on `w₀`
- l.276: Step 0 of `ambCursor p k s h` is a deterministic connector step (since `¬ (ambientWord p k s).ready`)
- l.280: On every `U`-fiber: `U` starts with `[0, x₁] ⊆ s.physicalRay` and stays away from `ball 0 (r₁ / 2) ∩ H`
- l.289: Conformal at `0` for `qU U` via `ambCursor_step1_connector_geom`
- l.457: `v_U.cum d 0 = w₀.cum d 0` on BOTH sides (since `u_rem.bottom = 0 = (p.wall s).bottom`)
- l.475: Choose pocket-side `D_polyB`, `R_polyB`, `D_realB`, `R_realB` for THIS FIXED `U` and apply `ae_pocketPolySamples`
- l.489: Also `v_U` avoids active flanks `O_U := {x ∈ s.ray | (qU U).chart (realPt x) ∈ half}` AND `s.opp`-marks
- l.501: Pull `paired k v_U`-a.e. properties back along `h ↦ (G_v (R_inp (U, h)), R_inp (U, h))` on `κ U`
- l.511: Helper: any `z ∈ closure half \ {pt 0, pole}` with `(qU U).chart z ∈ s.physicalRay` MUST lie in `s.physicalRay`
- l.539: Now apply `pocket_prefix_continue` (`sd = s.opp`) on `κ U`-a.e. `h`
- l.549: Opening prefix from `hGid_a` + `hGid_b` + `hfld_id` + `hseg_v`
- l.663: Apply `pocket_prefix_continue` (`sd = s.opp`) and eliminate Disjuncts 2, 3, 4 under `hav : p.avoids a.path ∨ p_U.avoids b.path`
- l.754: Choose small `η > 0` below all nonzero marks of `p.actual k` and `ambientWord p k s`
- l.762: Build the exact `wL, wR` raywise pair via `raywise_opening_pair_left`/`right`
- l.865: Pull `hGoodR_A`, `hG1_A`, `hG2_B` from `(ambientWord p k s).field k` back to `P = w₀.field k` via `h ↦ shift h (-s.sign * (2 * lp k))`
- l.873: Also `U.through N.inner.edge.trace = G_1 ((idLaunch (ambientWord)).localField N k (shift h ...))` `P`-a.s.
- l.874: (because step 0 of `ambCursor` is `a₀ = sampleStage (k, ambientWord, shift h ...)`, which is a simple initial prefix of `U`
- l.875: exiting `N.inner` BEFORE finishing — wait: could `a₀` finish inside `N.inner`?
- l.876: NO `a₀` finishes either at `pole` or on `s.physicalRay` at a point `x₀` with `(ambientWord p k s).cum s |x₀| ≤ -2`;
- l.877: since `3 * η < r_mk`, `(ambientWord p k s).cum s |x| = -2 + (p.wall s).bottom > -2` on `(-r_mk, r_mk)`, so `|x₀| ≥ r_mk > η`,
- l.878: hence `a₀` exits `N.inner` BEFORE finishing, so `U.through N.inner.edge.trace = a₀.path.through N.inner.edge.trace`)
- l.993: Now finish EVERY `κ U`-fiber via `hunpack` + `pocket_prefix_continue` (`sd = s.opp`)
- l.1001: Choose pocket-side `D_polyB`, `R_polyB`, `D_realB`, `R_realB` for THIS FIXED `U` and apply `ae_pocketPolySamples`
- l.1034: Pull `G₀ η' hη'` launch agreement for THIS FIXED `U` onto `κ U`
- l.1059: Check `v_U.cum s.opp 0 = w_2.cum s.opp 0` and `v_U.cum s.opp.opp 0 = avoid k`
- l.1074: Helper: any `z ∈ closure half \ {pt 0, pole}` with `(qU U).chart z ∈ s.physicalRay` MUST lie in `s.physicalRay`
- l.1095: Combine everything on `κ U`-a.e. `h`
- l.1112: Direct opening prefix via `hunpack` on `b.path` (NO `M_ext` needed)
- l.1118: Apply `pocket_prefix_continue` (`sd = s.opp`) and eliminate Disjuncts 2, 3, 4 under `hav : p.avoids a.path ∨ p_U.avoids b.path`
- l.1206: 5. Combine `hfiber_match`, `afterUp_avoids_iff_map`, and `given_normalize_restrict`
- l.1217: on `Q = {p | p.avoids p.2}`, and then identify `normalize (((κ U).map G_w).restrict avoids) = inChart (qU U).chart (p_U.ordinaryLaw k)`
- l.1258: Show `((κ U).map G_w).restrict {c | p.avoids c} = inChart (qU U).chart (p_U.restricted k)`

## Useful lemmas

- `ambient_terminal_pocket_fresh hk hp hend hreq hopp hsamp` (new argument `hend`).
- `pocket_prefix_continue (sd := s.opp)`, `opening_prefix_match_at_zero_inv`, `opening_two_angle_trace_sub`, `ae_fixedPolySamples`, `ae_pocketPolySamples`.
- `given_normalize_restrict` (BayesRestrict), `afterUp_avoids_iff_map`, `inChart_normalize_restrict` (SinglePassCore).
- `ae_sampleStage_of_coupled`, `ae_sampleStage_of_paired` (SampleStage).

## Traps

- `polyBankA_good hw cs.2.1` → `polyBankA_good hw cs.2.choose_spec` (`GoodPolyIndex` is an existential).
- `condKernel` blocks: do not rebuild uniqueness; use `given_unique_of_fst_eq`, `N4_5K.given_condKernel`, `given_push`, `given_mix_along` (AmbientTerminal).
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py Compare1` shows 0 errors after `dev.sh Compare1`, no `sorry`, then the acceptance steps of PLAN.md.
