# 7.4/05 · RandomLocality-launchgraph

File `IGBlueprint/Lib/N7_4RandomLocality.lean` (2585 lines). Requires: none beyond increment 2; independent of 7.4/03 and 7.4/04.

**State.** 6 errors, all in the 35 lines of the proof.

## Statements (exact, copied from the file)

```lean
theorem universal_launch_graph {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {w_ref : Word} (hw : w_ref.ready) :
    let N := N6_3Nest.semiNest η
    ∃ G₀ : Fld N.middle.inside → Curve, Measurable G₀ ∧
      ∀ (B : Launch), B.valid N → (N37_3.idLaunch w_ref).matchesOn N k B →
        ∀ᵐ z ∂paired k B.word, G₀ (B.localField N k z.2) = B.segment N z.1 := by

```

## Route

1. `IGBlueprint.n4_1` applied once to the pair `(idLaunch w_ref, idLaunch w_ref)` on `N = semiNest η` gives the Borel graph `G₀`.
2. For a launch `B` with `(idLaunch w_ref).matchesOn N k B`, `n4_1` gives mutual absolute continuity (or equality after change of measure) of the laws of `(segment, localField)`, so the almost sure identity `G₀ (localField) = segment` transfers from `w_ref` to `B`.
3. The event is `{p | G₀ p.2 = p.1}`, Borel because `Curve` is standard Borel.

## Useful lemmas

- `N37_3.idLaunch_valid hN hw`, `N37_3.idLaunch_matches N q w`, `N6_3Nest.semiNest_valid hη`.
- Joint measurability of `(segment, localField)`: `N4_1Seg.lean:335` and `:352` (both AEMeasurable for `paired q A.word`).

## Traps

- `N42_1StageCurve.measurable_segment` is the WRONG lemma (stage segments, not launches).
- `deriv (localCoord id) z = 1`: write `show deriv (fun x : ℂ => x) z = 1; exact deriv_id _`.
- `Measure.map_apply` needs the set in the form `{p | G₀ p.2 ≠ p.1}`; state it with `show` before rewriting.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py RandomLocality` shows 0 errors after `dev.sh RandomLocality`, no `sorry`, then the acceptance steps of PLAN.md.
