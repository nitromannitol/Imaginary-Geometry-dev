# 7.4/03 · RandomLocality-bridge

File `IGBlueprint/Lib/N7_4RandomLocality.lean` (2585 lines). Requires: increment 2 (PLAN.md).

**State.** Statement fixed. 12 errors at the compile of 01:04 UTC (names `WangWu.*` are repaired since; recheck first).

## Statements (exact, copied from the file)

```lean
theorem pocket_int_bridge {sd : Side} {w₀ v₀ : Word} {U : Curve} {q : Pocket}
    (hq_of : q.ofChord U) (hq_s : q.side = sd) (hq_b : q.base = sd.physicalRay)
    (hq0 : q.chart (pt 0) = pt 0) (hq1 : q.chart pole = pole)
    {cs : List ℚ} {v_val : ℝ}
    (hB : (polyBankB v₀ q cs).good N6_4.stdCap v_val sd)
    (hA : (polyBankA w₀ cs).good N6_4.stdCap v_val sd)
    (hmaps : MapsTo (ratPolyEval cs) (halfDisk 1) (points q.dom))
    {b a : Stage}
    (hgb : b.generated) (hWb : Continuous b.W) (hb0 : b.W 0 = 0)
    (hga : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0)
    {Q T_t : ℝ≥0} (hQ0 : 0 < Q) (hT0 : 0 < T_t) (hQL : (Q : ℝ≥0∞) < b.life) (hTL : (T_t : ℝ≥0∞) < a.life)
    (hsub : ∀ u ≤ Q, b.η u ∈ H ∪ Complex.ofReal '' ({0} ∪ sd.ray))
    (heq_tr : localCoord q.chart '' (b.η '' Iic Q) = a.η '' Iic T_t)
    (htips : localCoord q.chart (b.η Q) = a.η T_t) (hHb : b.η Q ∈ H) (hHa : a.η T_t ∈ H)
    (hfresh : a.η T_t ∉ a.η '' Iio T_t)
    {y : ℝ} (hy_ray : y ∈ sd.ray)
    (hya : ∃ u, QuantumZipper.IsForwardSol b.toDrive.realDriver (y : ℂ) Q u)
    (hyb : ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (localCoord q.chart (y : ℂ)) T_t u)
    {p₀ : ℂ} (hp₀ : p₀ ∈ points N6_4.stdCap.inside) (htip : pt (b.η Q) = (polyBankB v₀ q cs).f (pt p₀)) :
    ∃ χ : ℂ → ℂ, Tendsto χ (𝓝[H] 0) (𝓝[H] 0) ∧
      (∀ᶠ z in 𝓝[H] (0 : ℂ),
        N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z =
          N4_6PostPhys.postPhys N6_4.stdCap (polyBankA w₀ cs) a T_t (χ z)) ∧
      Tendsto (fun z => (polyBankA w₀ cs).a (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z) -
          (polyBankB v₀ q cs).a (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z) +
        (N37_3.logTerm a.toDrive.realDriver T_t
            (N4_6PostForward.postForward (polyBankA w₀ cs) a T_t
              (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z)) -
          N37_3.logTerm b.toDrive.realDriver Q
            (N4_6PostForward.postForward (polyBankB v₀ q cs) b Q
              (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z))))
        (𝓝[H] 0) (𝓝 0) := by

```

## Route

Interior bridge between the bank pieces `polyBankB v₀ q cs` (pocket side, stage b, time Q) and `polyBankA w₀ cs` (ambient side, stage a, time T_t).
1. `V₁`, `V₂` are the centred drivers; `ψ := fwdMap V₂ T_t ∘ localCoord q.chart ∘ fwdMapInv V₁ Q` maps H to H, is holomorphic and injective (the traces correspond by `heq_tr`).
2. `ψ` extends continuously to the real line near 0 and is real there, so it extends by Schwarz reflection; `N6_4.anchored_turn` fixes the argument at one real point and gives `Tendsto μ → 0`.
3. Both tips are fresh, so `ψ` tends to 0 at 0. The three claims are then read off for `χ := ψ`.
4. The last block needs that the two physical bank pieces agree: use `pocketBank_physical` (already in the proof text).

## Useful lemmas

- `pocketBank_physical hq_of hA hmaps hp : (pocketBank v q A).f p ∈ closure half ∧ q.chart ((pocketBank v q A).f p) = A.f p`; `hmaps` is stated on `points stdCap.inside`: `rw [N6_4.points_stdCap] at hz`.
- `N4_5J.pocket_facts hq` = ⟨diff, maps, inj, image = points dom, ContinuousOn arg⟩; the lift is `hq.2.2.2.2.2.2.2.2.2.1 : Lift H (localCoord q.chart) q.arg` (named `hqL`).
- `InteractingSLE.WangWu.extendFrom_fwdMap hW hW0 ht hz`, `InteractingSLE.WangWu.extendFrom_fwdMapInv_eq` (Prop418Side, imported).
- `N4_5X.argOf_mul/argOf_pos/argOf_exp`, `QuantumZipper.CA.exists_reflection_extension`, `N6_4.anchored_turn`.

## Traps

- `H` is ambiguous between `IGBlueprint.H` and `QuantumZipper.H`: inside this proof everything is written with `QuantumZipper.H`. Keep it so.
- `hz.le` fails for `z ∈ H`; use the local `hle : ∀ z ∈ QuantumZipper.H, z ∈ Hbar`.
- `hτ : b.path.run t = pt (b.η τ)` has the run on the left.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py RandomLocality` shows 0 errors after `dev.sh RandomLocality`, no `sorry`, then the acceptance steps of PLAN.md.
