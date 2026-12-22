# 7.4/21 · AmbientCoupling

File `IGBlueprint/Lib/N7_4AmbientCoupling.lean` (599 lines). Requires: 7.4/16 to 7.4/20.

**State.** About 10 errors reported, more hidden in `comparison2`.

## Statements (exact, copied from the file)

```lean
theorem comparison2 {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (h72 : N7_2At k) (h73 : N7_3At k) :
    let U_code : Curve × HField → Curve := fun z => ambArcCode p k s z.2
    Given (restrictedPaired p k) Prod.fst U_code
      (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) := by

theorem upExchangeOppPos_of_n7_2_n7_3 {k : ℝ} (hk : ordinary k)
    (h72 : N7_2At k) (h73 : N7_3At k) : UpExchangeOppPosAt k := by

theorem upPassExchange_of_n7_2_n7_3 {k : ℝ} (hk : ordinary k)
    (h72 : N7_2At k) (h73 : N7_3At k) : UpPassExchange k physRemaining := by

```

## Route

`comparison2`: induction on n of `StepPocketCoupling` together with a Borel map `Φ_n` from (M, pocket history) to the ambient history (outline below); at `n = ambTermBound p s` the two arcs agree, and the pocket arc has the wanted law by `upWalkCode_eq`.
`upExchangeOppPos_of_n7_2_n7_3`: `UpExchangeOppPosAt` now concludes only the reverse disintegration. So: `intro p s hp hend hreq hopp J_up hJ_up hJ_fst hJ_given` (no `u_rem`, no `qU`), and drop `refine ⟨hJamb_snd ▸ hU_ae, ?_⟩`; keep the last block.
`upPassExchange_of_n7_2_n7_3`: `UpExchangeAt` already contains bottom = 0, top = 0 and the nonnegative case. Replace everything after `hUpAt` by the four fields, the second being `fun p s hp he hs J hJ hf hG => hUpAt p s hp he hs J hJ hf hG`; delete the "Upgrade" block (60 lines).

Outline of `comparison2` (comments of the proof; line numbers of today):

- l.93: 1. Build Borel pocket pullback `R_inp_s` for `q_M = incident M s.sign` (`s.opp.opp = s`)
- l.102: 2. Pocket cursor freshness, termination, and ambient cursor termination on `μ`
- l.139: By induction on `n`, `(ambCursor n).chart` is a finite composition of `id`, `translate x`, and `a.zipChart T`, all injective on `closure half`
- l.141: 3. `Given μ Prod.fst U_poc (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst)` ALREADY holds
- l.176: 4. Step-by-step induction on `n = 0, …, ambTermBound p s` proving:
- l.214: Define the Borel event `E_step`: at step `n`, if `done = false ∧ w_A.ready`, then `U_A (n+1) = U_P (n+1).map q_M.chart`
- l.215: AND (equivalently, by `hcomm` + injectivity of `c_A.chart`) `b.path.map q_n.chart = a.path`
- l.234: Show `∀ᵐ z ∂μ.restrict S_nA, (ambCodeN p k s n z.2).1.2.1.ready → z ∈ E_match` via `ae_condKernel_ac_of_ac` + `ae_of_tower_disintegrate`
- l.287: Combine `hEmatch_rdy` (`w_A.ready`) with `stepCoupling_connect` (`¬ w_A.ready`) to get `StepPocketCoupling (n + 1)` `μ`-a.s.
- l.396: Produce Borel `Φ_{n+1}` via `stepCoupling_det_next` + `exists_measurable_factor_of_ae_det`
- l.466: 5. Evaluate at `n = ambTermBound p s` to get `U_code =ᵐ[μ] U_poc`, and conclude `comparison2`

## Useful lemmas

- `sideKernel_ok_of_n7_2_n7_3` (SideKernel), `down_fiber_oneWall_of_n7_2_n7_3` (DownFiber), `twoWall_orderB_of_up_exchange` (TwoWallOrderB), `upExchange_of_oppPos` (OppFactor): grep the current names and argument order, three of them were rewritten.
- `joint_eq_of_fst_and_given` (Assembly).

## Traps

- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py AmbientCoupling` shows 0 errors after `dev.sh AmbientCoupling`, no `sorry`, then the acceptance steps of PLAN.md.
