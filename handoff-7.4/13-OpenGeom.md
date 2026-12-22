# 7.4/13 · OpenGeom

File `IGBlueprint/Lib/N7_4OpenGeom.lean` (791 lines). Requires: 7.4/09, 7.4/10.

**State.** About 90 errors in the old census (43 in `exists_measurable_inPocket_mid`, 32 in `afterUp_opp_marks_and_cum`).

## Statements (exact, copied from the file)

```lean
theorem ambCursor_step1_connector_geom {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hbot : (p.wall s).bottom ≤ 0)
    {U : Curve} (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hseg : ∀ x : ℝ, 0 ≤ x → x ≤ r₁ → realPt (s.sign * x) ∈ U.trace)
    (haway : ∀ y : ℝ, r₁ < y → ∀ z ∈ U.openTrace, z = realPt (s.sign * y) ∨ z ∉ pt '' ball (0 : ℂ) (r₁ / 2) ∨
      ∃ x ∈ Ioo 0 r₁, z = realPt (s.sign * x)) :
    let q_U := incident U s.opp.sign
    ∃ r₀ > 0,
      (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_U.chart (realPt x) = realPt y ∧
        (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
      (∀ x ∈ Ioo (-r₀) r₀, Tendsto q_U.arg (𝓝[H] (x : ℂ)) (𝓝 0)) := by

theorem afterUp_opp_marks_and_cum {k : ℝ} {p : Profile} {s : Side} {U : Curve} {u_rem : Wall}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    (hdesc : physDescribes s (p.wall s) U u_rem) (hu_ends : u_rem.endsOK) :
    let q_U := incident U s.opp.sign
    let p_U := p.afterUp s q_U u_rem
    let v₀ := p_U.actual k
    let w₀ := p.actual k
    p_U.valid ∧ p_U.endsOK ∧ v₀.ready ∧
    (∀ x ∈ s.opp.ray, x ∉ v₀.marks ↔ q_U.atReal x ∉ w₀.marks) ∧
    (∀ x ∈ s.opp.ray, v₀.cum s.opp |x| = w₀.cum s.opp |q_U.atReal x|) ∧
    (∀ x ∈ s.ray, q_U.chart (realPt x) ∈ half → v₀.cum s |x| = avoid k) := by

theorem exists_measurable_inPocket_mid (k : ℝ) (sd : Side) {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') :
    let N := N6_3Nest.semiNest η
    let N' := N6_3Nest.semiNest η'
    ∃ R : Curve × Fld N.middle.inside → Fld N'.middle.inside, Measurable R ∧
      ∀ (c : Curve) (h : HField), c.Simple → halfChord c → Disjoint c.realTrace sd.ray →
        (incident c sd.sign).chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball (0 : ℂ) η ∩ Hbar) →
        R (c, (N37_3.idLaunch (Word.adjacent 0 0)).localField N k h) =
          coordField N'.middle.inside (localCoord (incident c sd.sign).chart)
            (incident c sd.sign).arg (chi k) h := by

theorem ambCursor_past_mono {k : ℝ} {p : Profile} {s : Side} {h : HField} (n : ℕ)
    (hch : ContinuousOn (ambCursor p k s h n).chart (closure half))
    (hfin : (ambCursor p k s h n).done = false →
      (ambCursor p k s h n).past.finish = (ambCursor p k s h n).chart (pt 0))
    (hgen : (ambCursor p k s h n).done = false → (ambCursor p k s h n).w.ready →
      sampleStage (k, (ambCursor p k s h n).w, (ambCursor p k s h n).h) ∈ N4_6Gen.Gen) :
    (ambCursor p k s h n).past.trace ⊆ (ambCursor p k s h (n + 1)).past.trace := by

theorem pocket_inPocket_eq_of_chart_eq {q q' : Pocket} {U U' : Curve} {s : Side}
    (hq : q.ofChord U) (hq' : q'.ofChord U') (hqs : q.side = s) (hqs' : q'.side = s)
    (heq : EqOn q.chart q'.chart (closure half)) {k : ℝ} (h : HField) :
    q.inPocket k h = q'.inPocket k h := by

```

## Route

`exists_measurable_inPocket_mid`: do not repair line by line. Rebuild it on `N4_6FieldRandom.measurable_pullAdd_family` as `exists_measurable_inPocket` in PocketReader does (lines 540 to 680 there): same `argCode`, same `chartInv`, with target window `N'.middle.inside` and source window `N.middle.inside`. The mapping clause supplies `MapsTo` into the smaller window.
`afterUp_opp_marks_and_cum`: part 1 is `Profile.afterUp_valid`, `Profile.afterUp_endsOK` (PassChart) and `Profile.actual_ready`. Parts 2 and 3 are `afterUp_good` and `inSide_val_of_free`/`inSide_valid_of_free` (RemainingBridge, TwoSideUp). Part 4 is `Profile.actual_cum_required`.
`ambCursor_step1_connector_geom`: near 0 the curve U is the segment [0, x₁] of `s.physicalRay`, so the pocket domain contains a half disc at 0, and `q_U` is real on a full interval at 0. The argument clause is then the accepted `ZipConj.arg_tendsto_near_zero hq hq1 hr hreal`; only the real interval has to be proved.

## Useful lemmas

- `twoSide_facts`, `afterUp_good hp he hs hUp` (TwoSideUp); `Wall.inSide_top_eq` (SideKernel); `Profile.actual_cum_free`.
- `measurableSet_isHalfChord` (SideKernel) replaces the dropped `measurableSet_halfChord`; `N15_6R.measurableSet_simple` replaces `measurableSet_simple_curve`.

## Traps

- `physRemaining` has bottom = top = 0 only under `u.endsOK`.
- `Profile.afterUp_required_iff` has explicit arguments: `(Profile.afterUp_required_iff _ _ _ _ _).2 h`.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py OpenGeom` shows 0 errors after `dev.sh OpenGeom`, no `sorry`, then the acceptance steps of PLAN.md.
