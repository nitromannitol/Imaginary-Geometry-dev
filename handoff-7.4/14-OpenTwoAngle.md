# 7.4/14 · OpenTwoAngle

File `IGBlueprint/Lib/N7_4OpenTwoAngle.lean` (833 lines). Requires: 7.4/05, 7.4/06, 7.4/07, 7.4/09 to 7.4/13.

**State.** 37 errors in the old census. 760 lines in one theorem.

## Statements (exact, copied from the file)

```lean
theorem opening_two_angle_trace_sub {k η : ℝ} (hk : ordinary k) (hη : 0 < η) (sd : Side)
    {wL wR w_A w_B : Word} (hL : wL.legal) (hR : wR.legal) (hRL : Raywise wL) (hRR : Raywise wR)
    (hdiff : DiffBy k (2 * lp k) wL wR) (hwA : w_A.ready) (hwB : w_B.ready)
    (hA_match : (N37_3.idLaunch (if sd = .right then wL else wR)).matchesOn (N6_3Nest.semiNest η) k (N37_3.idLaunch w_A))
    (hB_match : (N37_3.idLaunch (if sd = .right then wR else wL)).matchesOn (N6_3Nest.semiNest η) k (N37_3.idLaunch w_B))
    (hshift_law : (w_A.field k).map (fun h => shift h (-sd.sign * (2 * lp k))) = w_B.field k) :
    let N := N6_3Nest.semiNest η
    let w_1 := if sd = .right then wL else wR
    let w_2 := if sd = .right then wR else wL
    let w_ref := Word.adjacent (if sd = .left then w_2.cum .left 0 else avoid k)
      (if sd = .right then w_2.cum .right 0 else avoid k)
    ∃ (G_1 G_2 : Fld N.middle.inside → Curve)
      (G₀ : ∀ η' : ℚ, 0 < η' → Fld (N6_3Nest.semiNest (η' : ℝ)).middle.inside → Curve)
      (GoodR : Set (Fld N.middle.inside)),
      Measurable G_1 ∧ Measurable G_2 ∧ MeasurableSet GoodR ∧
      (∀ (η' : ℚ) (hη' : 0 < η'), Measurable (G₀ η' hη') ∧
        ∀ (B : Launch), B.valid (N6_3Nest.semiNest (η' : ℝ)) →
          (N37_3.idLaunch w_ref).matchesOn (N6_3Nest.semiNest (η' : ℝ)) k B →
          ∀ᵐ z ∂paired k B.word, G₀ η' hη' (B.localField (N6_3Nest.semiNest (η' : ℝ)) k z.2) =
            B.segment (N6_3Nest.semiNest (η' : ℝ)) z.1) ∧
      (∀ᵐ z ∂paired k w_A, G_1 ((N37_3.idLaunch w_A).localField N k z.2) = z.1.through N.inner.edge.trace) ∧
      (∀ᵐ z ∂paired k w_B, G_2 ((N37_3.idLaunch w_B).localField N k z.2) = z.1.through N.inner.edge.trace) ∧
      (∀ᵐ h ∂w_A.field k, (N37_3.idLaunch w_A).localField N k h ∈ GoodR) ∧
      (∀ (h : HField) (U C_B M' : Curve) (v_U : Word),
        (N37_3.idLaunch w_A).localField N k h ∈ GoodR →
        U.Simple → halfChord U → Disjoint U.realTrace sd.ray →
        U.through N.inner.edge.trace = G_1 ((N37_3.idLaunch w_A).localField N k h) →
        C_B.Simple → C_B.start = pt 0 →
        C_B.through N.inner.edge.trace = G_2 ((N37_3.idLaunch w_B).localField N k (shift h (-sd.sign * (2 * lp k)))) →
        M'.Simple → M'.start = pt 0 → M'.trace ⊆ closure half → M'.finish ≠ pt 0 → v_U.ready →
        v_U.cum sd 0 = w_2.cum sd 0 → v_U.cum sd.opp 0 = avoid k →
        (∀ (η' : ℚ) (hη' : 0 < η'),
          let N' := N6_3Nest.semiNest (η' : ℝ)
          let q_U := incident U sd.sign
          let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) sd.sign
          let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
          let L : Launch := ⟨v_U, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
          L.valid N' → (N37_3.idLaunch w_ref).matchesOn N' k L →
          G₀ η' hη' (L.localField N' k (q_U.inPocket k (shift h (-sd.sign * (2 * lp k))))) =
            L.segment N' M') →
        ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1,
          (M'.part 0 t₀).map (incident U sd.sign).chart = C_B.part 0 s₀) := by

```

## Route

n2's proof is kept; it was drafted without a compiler, so the errors are elaboration errors, not gaps in the mathematics, unless noted here.
Before repairing, cut the theorem at its comments 1 to 6 into lemmas in the same file (each 100 to 200 lines); the elaboration time and the hidden errors both drop.

Outline of `opening_two_angle_trace_sub` (comments of the proof; line numbers of today):

- l.135: Valid `idLaunch` helper on `N`:
- l.143: 1. `IGBlueprint.n4_1` on `N`: local equivalence `(w_1 ↔ w_A)` AND `(w_2 ↔ w_B)` with common graphs `G_1, G_2`
- l.150: 2. Universal `n4_1` graphs `G₀ η' hη'` for `w_ref` and Borel sub-window pullbacks `R_mid η' hη'`
- l.155: Constant-shift map on `Fld N.middle.inside`
- l.166: Measurability of `radialExtend` (built by `N1_1J.joinC` of `c` and the radial segment from `c.finish` to `pole`)
- l.179: 3. Define the Borel set `GoodR ⊆ Fld N.middle.inside`
- l.215: 4. Prove `∀ᵐ h ∂w_1.field k, (idLaunch w_1).localField N k h ∈ GoodR` via `IGBlueprint.n5_3`
- l.230: Unify the `sd = .right` (Clause 1) and `sd = .left` (Clause 2) cases into `P_1 = w_1.field k`
- l.269: Disintegrate `w_1.field k` along `C₁` using `hGK`: for a.e. `U = C₁ h`, `(C₂ h, shift h ...) ~ K U` satisfies `ReadsSecond k sd w_2 (avoid k)`
- l.286: Also `C₁` is a.s. a simple `halfChord` avoiding `sd.ray` (since `w_1.legal` and `avoid k ≤ w_1.cum sd r`)
- l.331: Push `G_1`, `G_2`, and `C₂` simple `halfChord` onto `κ₁ U`
- l.344: Disintegrate `(w_1.field k) (loc ⁻¹' GoodRᶜ)` via `κ₁`
- l.389: `v_q` is ready and `w_ref = Word.adjacent (v_q.cum .left 0) (v_q.cum .right 0)`
- l.461: Apply `exists_intermediate_chart_launch` to `U` and `v_q`
- l.464: On `κ₁ U`, `(q_U.branch (C₂ h), q_U.inPocket k (shift h ...))` has law `paired k v_q`
- l.476: For every rational `0 < η' < η₀`, `G₀ η' hη'` matches `L.segment` on `κ₁ U`-a.e. `h`
- l.493: Also `q_U.branch (C₂ h)` is a.s. a simple `halfChord` with `(q_U.branch (C₂ h)).map q_U.chart = C₂ h`
- l.529: Assemble `GoodR` for `κ₁ U`-a.e. `h`
- l.586: `q_γ.chart '' N'.inner.edge.trace ⊆ pt '' (ball 0 η ∩ Hbar)` is strictly inside `N.inner.edge.trace = pt '' (sphere 0 η ∩ Hbar)`
- l.604: Because `C₂ h` starts at `pt 0` and ends at `pole`, it hits `q_γ '' N'.inner.edge.trace` strictly before `N.inner.edge.trace`
- l.614: Since `C₂ h = M'.map q_U.chart`, `t₁` is `φ (M'.firstTime (Ψ '' N'.inner.edge.trace))`, strictly in `(0, 1)`
- l.652: On `[0, t₁]`, `(C₂ h).run t` stays inside `q_γ.chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball 0 η ∩ Hbar)`,
- l.653: which is DISJOINT from `N.inner.edge.trace ⊆ pt '' (sphere 0 η)`
- l.703: 5. Transfer `GoodR` from `w_1.field k` to `w_A.field k` via `hEq_1 : Equivalent`
- l.731: 6. Deterministic unpacking of `GoodR` via `exists_intermediate_chart_launch` + `prefix_of_trace_sub`
- l.781: `t₀ := M'.firstTime (Ψ '' N'.inner.edge.trace)` lies in `Ioo 0 1`, and `X = (M'.part 0 t₀).map q_U.chart` is simple
- l.802: `Y = C_B.part 0 t_Y` is simple (`0 < t_Y ≤ 1`), so `prefix_of_trace_sub` gives `s_rel ∈ Ioo 0 1` with `X = Y.part 0 s_rel = C_B.part 0 s₀`
- l.815: Re-express `(C_B.part 0 t_Y).part 0 s_rel = C_B.part 0 s₀` with `s₀ ∈ Ioo 0 1`

## Useful lemmas

- `universal_launch_graph`, `exists_intermediate_chart_launch`, `radialExtend_geom`, `prefix_of_trace_sub`, `exists_measurable_inPocket_mid`.
- `IGBlueprint.n5_3` for the pair of angles; `N5_3.exists_word_field_kernel k hk`.
- Measurability of `radialExtend`: `N1_1J.measurable_joinC` and `CurveBorel.continuous_ofRaw`.

## Traps

- The comment in step 4 uses `given_unique_of_fst_eq`; its types are now `Type`, not `Type*`.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py OpenTwoAngle` shows 0 errors after `dev.sh OpenTwoAngle`, no `sorry`, then the acceptance steps of PLAN.md.
