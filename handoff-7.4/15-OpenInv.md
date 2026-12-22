# 7.4/15 · OpenInv

File `IGBlueprint/Lib/N7_4OpenInv.lean` (539 lines). Requires: 7.4/09.

**State.** 46 errors in the old census. The same construction as step 3 to 5 of 7.4/07 for a single chart.

## Statements (exact, copied from the file)

```lean
theorem opening_prefix_match_at_zero_inv {k : ℝ} (hk : 0 < k) {w₀ v₀ : Word}
    (hw₀ : w₀.ready) (hv₀ : v₀.ready) (heq0 : ∀ d, v₀.cum d 0 = w₀.cum d 0)
    {U : Curve} {q : Pocket} (hq_of : q.ofChord U)
    (hq0 : q.chart (pt 0) = pt 0) (hq1 : q.chart pole = pole)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreal_both : ∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q.chart (realPt x) = realPt y ∧
      (x < 0 → y < 0) ∧ (0 < x → 0 < y))
    (harg0 : ∀ x ∈ Ioo (-r₀) r₀, Tendsto q.arg (𝓝[H] (x : ℂ)) (𝓝 0))
    (G_id : ∀ η : ℚ, 0 < η → Fld (N6_3Nest.semiNest (η : ℝ)).middle.inside → Curve)
    (hG_id : ∀ (η : ℚ) (hη : 0 < η) (B : Launch),
      B.valid (N6_3Nest.semiNest (η : ℝ)) →
      (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k B →
      ∀ᵐ z ∂paired k B.word, G_id η hη (B.localField (N6_3Nest.semiNest (η : ℝ)) k z.2) =
        B.segment (N6_3Nest.semiNest (η : ℝ)) z.1) :
    let Ψ : SphereMap := InverseOn q.chart (closure half)
    let Ψ_arg : ℂ → ℝ := fun z => -q.arg (localCoord Ψ z)
    let L_inv : Launch := ⟨v₀, Ψ, Ψ_arg⟩
    ∃ (η : ℚ) (hη : 0 < η),
      let N := N6_3Nest.semiNest (η : ℝ)
      (N37_3.idLaunch w₀).valid N ∧
      (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn N k (N37_3.idLaunch w₀) ∧
      L_inv.valid N ∧
      (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn N k L_inv ∧
      (∀ h : HField, L_inv.localField N k (q.inPocket k h) = (N37_3.idLaunch w₀).localField N k h) ∧
      (∀ᵐ z ∂paired k v₀, G_id η hη (L_inv.localField N k z.2) = L_inv.segment N z.1) ∧
      (∀ M' : Curve, M'.start = pt 0 → M'.trace ⊆ closure half →
        (M'.through (Ψ '' N.inner.edge.trace)).map q.chart = L_inv.segment N M') := by

```

## Route

The launch is `L_inv = ⟨v₀, Ψ, -q.arg ∘ Ψ⟩` with `Ψ = InverseOn q.chart (closure half)`. As `q` is conformal at 0 with positive derivative there, `Ψ` maps a small half disc at 0 into H, is real and increasing on the diameter, and its lift tends to 0.
Repair 7.4/07 first and reuse the pieces: continuity and injectivity of the inverse chart, the lift of the inverse (`pocketInv_hasDerivAt`, `pocketInv_differentiableOn`, `pocketInv_lift` in PocketBank do exactly this), the choice of η below all nonzero marks.

## Useful lemmas

- `pocketInv q`, `pocketInv_chart`, `inverse_pt hq hu`, `inverse_injOn`, `exists_atReal hq hs hb hx` (PocketBank).
- `N37_3.localField_id hN q w h`, `N37_3.segment_id hN w h0 hc`, `N37_3.idLaunch_valid`, `N4_6.pullAdd_congr_on`.

## Traps

- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py OpenInv` shows 0 errors after `dev.sh OpenInv`, no `sorry`, then the acceptance steps of PLAN.md.
