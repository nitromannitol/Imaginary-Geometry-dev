# 7.4/06 · RandomLocality-radial

File `IGBlueprint/Lib/N7_4RandomLocality.lean` (2585 lines). Requires: none beyond increment 2.

**State.** 28 errors (2 in `radialRayRaw`, 26 in `radialExtend_geom`). Largest remaining piece of this file.

## Statements (exact, copied from the file)

```lean
def radialRayRaw (z_e : ℂ) (hz : z_e ≠ 0) : RawCurve where
  toFun u := if (u : ℝ) < 1 then pt (((1 / (1 - (u : ℝ)) : ℝ) : ℂ) * z_e) else pole
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu1 : (u : ℝ) < 1
    · have hev : (fun v : unitInterval => if (v : ℝ) < 1 then pt (((1 / (1 - (v : ℝ)) : ℝ) : ℂ) * z_e) else pole)
          =ᶠ[𝓝 u] fun v : unitInterval => pt (((1 / (1 - (v : ℝ)) : ℝ) : ℂ) * z_e) := by
        filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds hu1] with v hv
        exact if_pos hv
      refine ContinuousAt.congr ?_ hev.symm
      exact OnePoint.continuous_coe.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.sub continuous_subtype_val.continuousAt) (by linarith))).mul
          continuousAt_const)
    · have hu_eq : (u : ℝ) = 1 := le_antisymm u.2.2 (le_of_not_gt hu1)
      rw [ContinuousAt, if_neg hu1, OnePoint.tendsto_nhds_infty_iff]
      intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      have hpos_z : 0 < ‖z_e‖ := norm_pos_iff.2 hz
      set δ : ℝ := ‖z_e‖ / (max R 0 + 1)
      have hδ : 0 < δ := by positivity
      filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).mem_nhds
        (show 1 - δ < (u : ℝ) by rw [hu_eq]; linarith)] with v hv
      by_cases hv1 : (v : ℝ) < 1
      · rw [if_pos hv1]; rintro ⟨w, hwK, hweq⟩
        have hw_eq : w = ((1 / (1 - (v : ℝ)) : ℝ) : ℂ) * z_e := OnePoint.coe_injective hweq
        have hnw : ‖w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hwK
        have hpos1 : 0 < 1 - (v : ℝ) := by linarith
        have hnorm : ‖w‖ = (1 / (1 - (v : ℝ))) * ‖z_e‖ := by
          rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hpos1)]
        have hlt : 1 - (v : ℝ) < δ := by linarith [show 1 - δ < (v : ℝ) from hv]
        have hgt : max R 0 + 1 < ‖w‖ := by
          rw [hnorm, one_div, inv_mul_eq_div, lt_div_iff₀ hpos1]
          have : (max R 0 + 1) * δ = ‖z_e‖ := by dsimp [δ]; field_simp [show max R 0 + 1 ≠ 0 by positivity]
          nlinarith [show 0 < max R 0 + 1 by positivity]
        linarith [le_max_left R 0]
      · rw [if_neg hv1]; rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw

def radialExtend (γ₀ : Curve) : Curve :=

theorem radialExtend_geom {sd : Side} {η : ℝ} (hη : 0 < η) {U : Curve}
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace sd.ray) :
    let N := N6_3Nest.semiNest η
    let γ₀ := U.through N.inner.edge.trace
    let U' := radialExtend γ₀
    U'.Simple ∧ halfChord U' ∧ Disjoint U'.realTrace sd.ray ∧
    ∃ η₁ > 0, η₁ ≤ η ∧
      (∀ z ∈ ball (0 : ℂ) η₁, pt z ∈ U'.trace ↔ pt z ∈ U.trace) ∧
      (∀ z ∈ ball (0 : ℂ) η₁, pt z ∈ U'.openTrace ↔ pt z ∈ U.openTrace) := by

```

## Route

`γ₀ := U.through N.inner.edge.trace` ends at the first point `z_e` of `U` on the half circle of radius η. `radialExtend γ₀` joins the ray `{t z_e : t ≥ 1} ∪ {∞}`.
1. `z_e` has norm η, lies in `Hbar`, and `γ₀.trace \ {z_e}` lies in the open half disc (first hit).
2. The ray has norm ≥ η, so the two traces meet only at `z_e`.
3. Replace n2's 75-line hand-made concatenation (`hconc_inj`, `hU'_s`, `hU'_tr`, `hU'_st`, `hU'_fn`) by the library: `N1_1J.joinC_eq_join h`, `N42_1JoinGeometry.trace_join h`, `N42_1JoinGeometry.simple_join ha hb h hcross`, `N31_6.start_join`, `N31_6.finish_join`, with `h : γ₀.finish = ray.start` and `hcross : ∀ z ∈ a.trace ∩ b.trace, z = a.finish`.
4. Half-chord and disjointness from `sd.ray`: from the trace union; if `z_e` is real it is on `sd.opp.ray` because `U` avoids `sd.ray`, and the ray then stays there.
5. `η₁`: `U` after its first hit is compact and does not contain `pt 0`, so it has positive distance from 0. Take `η₁` below that distance and below η.

## Useful lemmas

- `radialRayRaw` continuity at 1: `N6_4Pow.lean:185` shows the pattern with `OnePoint.tendsto_nhds_infty'`; or compose `OnePoint.tendsto_coe_infty` (source filter `coclosedCompact ℂ`) with the statement that `f u` leaves every ball as u → 1.
- `N6_3Nest.arc_eq`, `N19_2.trace_ofRaw`, `N6_3Nest.closure_semi hη : closure (pt '' halfDisk η) = pt '' cdisk η`.
- First hitting times: `N17_2Step.firstTime_spec`, `N15_3G1Cut.firstTime_mem`.

## Traps

- `rw [Curve.through]` fails (no equation lemma applies): use `show` with `Curve.part 0 (firstTime …)`; `N1_1J.part_start c a b : (c.part a b).start = c.run a`.
- `IsClosed.preimage_continuousOn` does not exist: `ContinuousOn.preimage_isClosed_of_isClosed`.
- `OnePoint.tendsto_nhds_infty_iff` does not exist.
- In `radialRayRaw`, `1 - u ≠ 0` for `u < 1`: `(sub_pos.2 hu).ne'`, then `field_simp`.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py RandomLocality` shows 0 errors after `dev.sh RandomLocality`, no `sorry`, then the acceptance steps of PLAN.md.
