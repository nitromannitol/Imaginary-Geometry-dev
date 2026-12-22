# 7.4/09 · CurveTools

File `IGBlueprint/Lib/N7_4CurveTools.lean` (591 lines). Requires: none beyond increment 2.

**State.** Split off from the unsplit AmbientCoupling. About 50 errors in the old census, 20 of them in `map_join_eq`.

## Statements (exact, copied from the file)

```lean
theorem map_join_eq {a b : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (ha : a.trace ⊆ K) (hb : b.trace ⊆ K) (hf : ContinuousOn f K)
    (hab : a.finish = b.start) :
    (a.join b).map f = (a.map f).join (b.map f) := by

theorem stripChart_comp_translate_right {f : SphereMap} {U : Region} {x y : Sph}
    (hf : StripChart f U x y) (a : ℝ) :
    StripChart (f ∘ translate (a : ℂ)) U (f (translate (a : ℂ) (pt 0))) (f (translate (a : ℂ) pole)) := by

theorem linePiece_trace (a b : ℝ) :
    (linePiece a b).trace = (fun t : ℝ => realPt (a + t * (b - a))) '' unitInterval := by

theorem eq_of_simple_trace_ends {a b : Curve} (ha : a.Simple) (hb : b.Simple)
    (hst : a.start = b.start) (hfn : a.finish = b.finish) (htr : a.trace = b.trace) : a = b := by

theorem isOpen_traceIn {U : Set Sph} (hU : IsOpen U) : IsOpen {c : Curve | c.trace ⊆ U} := by

theorem alongRay_simple (s : Side) : (alongRay s).Simple := by

```

## Route

Elementary curve facts. Replace long proofs by accepted lemmas and keep the statements:
- `start_map_of_continuousOn`, `finish_map_of_continuousOn` ← `ends_map_on hK hf hc` (PassDilLaw).
- `map_join_eq` ← `join_map_on hK hf ha hb hab` (PassDilLaw). This removes 20 errors at once.
- `alongRay_simple`, `alongRay_trace_sub_closure_half` ← `ZipConj.alongRay_simple`, `ZipConj.alongRay_sub`.
- `homeo_of_simple` must be a `def`, not a theorem: `unitInterval ≃ₜ Y.trace` is data.
- The others: repair as reported.

## Useful lemmas

- `N1_1J.joinC_eq_join h`, `N42_1JoinGeometry.trace_join`, `N4_1.isCompact_trace c`, `N30_2.translate_pt z u : translate z (pt u) = pt (u + z)`.
- `translate_realPt` is in AmbientGeom (the duplicate was removed here).

## Traps

- The names must not clash with other N7_4 modules: run `dupcheck.py` before the commit.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py CurveTools` shows 0 errors after `dev.sh CurveTools`, no `sorry`, then the acceptance steps of PLAN.md.
