# 7.4/07 · RandomLocality-chartlaunch

File `IGBlueprint/Lib/N7_4RandomLocality.lean` (2585 lines). Requires: 7.4/06 (statement only).

**State.** 700 lines. Three errors at the start (the side convention) stop the elaboration, so more will appear.

## Statements (exact, copied from the file)

```lean
theorem exists_intermediate_chart_launch {sd : Side} {k η : ℝ} (hk : 0 < k) (hη : 0 < η)
    {U : Curve} (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace sd.ray)
    {v_U w_ref : Word} (hv : v_U.ready) (hw_ref : w_ref = Word.adjacent (v_U.cum .left 0) (v_U.cum .right 0)) :
    let γ₀ := U.through (N6_3Nest.semiNest η).inner.edge.trace
    let q_U := incident U sd.sign
    let q_γ := incident (radialExtend γ₀) sd.sign
    let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
    let Ψ_arg : ℂ → ℝ := fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)
    let L : Launch := ⟨v_U, Ψ, Ψ_arg⟩
    ∃ η₀ > 0, ∀ η' : ℝ, 0 < η' → η' < η₀ →
      let N' := N6_3Nest.semiNest η'
      q_γ.chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball (0 : ℂ) η ∩ Hbar) ∧
      L.valid N' ∧ (N37_3.idLaunch w_ref).matchesOn N' k L ∧
      (∀ h : HField, L.localField N' k (q_U.inPocket k h) =
        coordField N'.middle.inside (localCoord q_γ.chart) q_γ.arg (chi k) h) ∧
      (∀ M' : Curve, M'.start = pt 0 → M'.trace ⊆ closure half →
        (L.segment N' M').map q_γ.chart = (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart) ∧
      (∀ M' : Curve, halfChord M' → M'.Simple →
        (M'.map q_U.chart).through (q_γ.chart '' N'.inner.edge.trace) =
          (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart) ∧
      (∀ p₀ : Sph, p₀ ≠ pt 0 → ∃ η_p > 0, ∀ η'' : ℝ, 0 < η'' → η'' < min η₀ η_p →
        p₀ ∉ Ψ '' closure (onSphere (N6_3Nest.semiNest η'').inner.inside)) := by

```

## Route

`q_γ` is the pocket of the extended opening arc and `q_U` the pocket of `U`, both on the side `sd`; near 0 the two domains agree by `radialExtend_geom`. So `Ψ = q_U⁻¹ ∘ q_γ` is defined on a small half disc.
1. Repair the start: `incident_side_of_free (s := t) hMs hMh hMfree` needs `Disjoint M.realTrace t.ray` and gives the pocket `incident M t.sign` with `.side = t`. Here `U` avoids `sd.ray`, so use `s := sd` (not `sd.opp`), and rewrite the few places which then have the wrong side.
2. Component arguments: `obtain ⟨z₁, -, hdom⟩ := hqU.2.2.2.1; rw [hdom] at hw2 ⊢; exact (connectedComponentIn_eq hw2).symm`.
3. `Ψ` is continuous and injective on the closed half disc, holomorphic inside and real on the diameter; `Ψ_arg` tends to 0 at every real point by `N6_4.anchored_turn` from one point of `sd.ray`.
4. Validity and matching: small η₀ below all nonzero marks of `v_U`. The heights agree because `cum` is constant before the first nonzero mark.
5. The field, segment and trace clauses follow from `q_U.chart ∘ Ψ = q_γ.chart`.

## Useful lemmas

- `N5_3.heights_left hw k hx hm`, `N5_3.heights_right hw k hx`, `N6_3Nest.adj_heights`/`N6_3Match.adj_heights` for `Word.adjacent`.
- `N6_4.launch_restore`, `N4_1.segment_trace_subset`, `N17_2Chart.map_map`, `N17_2Chart.map_congr`, `N6_4.exists_map_clock`.
- `N6_6Branch.closed_image hq`, `N6_6Branch.inverse_at hq hz`, `N14_1.continuousOn_inverseOn hK hc hi`.
- `N14_1.lift_comp_on` and `N4_5X.argOf_mul` instead of the hand-made lift computation if it fails.

## Traps

- `SphereRiemann.continuousAt_value hne` → `N4_5.continuousAt_value hne`.
- `hq_pc.comp_continuousWithinAt` does not exist → `ContinuousWithinAt.comp (t := closure half)`.
- `hpfU.2.2.2.2` is `ContinuousOn q.arg H`; the lift is a different component (see 7.4/03).
- `ContinuousOn.strictMonoOn_of_injOn_Icc` needs `f a ≤ f b`; the disjunction version is `ContinuousOn.strictMonoOn_of_injOn_Icc'`.
- `ContinuousOn.image_closure_subset_closure_image` does not exist → `ContinuousOn.image_closure`.
- If elaboration passes 200 s, split off steps 3 and 4 as lemmas about `Ψ`.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py RandomLocality` shows 0 errors after `dev.sh RandomLocality`, no `sorry`, then the acceptance steps of PLAN.md.
