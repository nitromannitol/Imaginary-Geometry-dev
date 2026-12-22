# 7.4/12 · PrefixTower

File `IGBlueprint/Lib/N7_4PrefixTower.lean` (498 lines). Requires: 7.4/09.

**State.** About 35 errors in the old census (15 in `prefix_of_trace_sub`, 14 in `ae_condKernel_ac_of_ac`). Pure topology and measure theory; good first task.

## Statements (exact, copied from the file)

```lean
theorem prefix_of_trace_sub {X Y : Curve} (hXs : X.Simple) (hYs : Y.Simple)
    (hX0 : X.start = pt 0) (hY0 : Y.start = pt 0)
    (hXfn0 : X.finish ≠ pt 0) (hXfnY : X.finish ≠ Y.finish)
    (hsub_q : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → X.run q ∈ Y.trace) :
    ∃ s ∈ Ioo (0 : ℝ) 1, X = Y.part 0 s := by

theorem exists_measurable_factor_of_ae_det {Ω α β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} {Z : Ω → α} (hXm : Measurable X) (hZm : Measurable Z)
    {G : Set Ω} (hGm : MeasurableSet G) (hG1 : μ Gᶜ = 0)
    (hdet : ∀ ω₁ ∈ G, ∀ ω₂ ∈ G, X ω₁ = X ω₂ → Z ω₁ = Z ω₂) :
    ∃ Φ : β → α, Measurable Φ ∧ Z =ᵐ[μ] Φ ∘ X := by

theorem ae_of_tower_disintegrate {Ω α β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} {Z : Ω → α} {Φ : β → α}
    (hXm : Measurable X) (hZm : Measurable Z) (hΦm : Measurable Φ)
    (hZ_eq : Z =ᵐ[μ] Φ ∘ X)
    {E : Set Ω} (hEm : MeasurableSet E)
    {P_Z : α → Ω → Prop} {P_X : β → Ω → Prop}
    (hPZ : ∀ᵐ z ∂μ.map Z, ∀ᵐ ω ∂(μ.map (fun ω => (Z ω, ω))).condKernel z, P_Z z ω)
    (hPX : ∀ᵐ x ∂μ.map X, ∀ᵐ ω ∂(μ.map (fun ω => (X ω, ω))).condKernel x, P_X x ω)
    (hdet : ∀ z x ω, Z ω = z → X ω = x → P_Z z ω → P_X x ω → ω ∈ E) :
    ∀ᵐ ω ∂μ, ω ∈ E := by

theorem ae_condKernel_ac_of_ac {Ω α : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace α]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hac : μ ≪ ν) {Z : Ω → α} (hZm : Measurable Z) :
    let π_μ := μ.map (fun ω => (Z ω, ω))
    let π_ν := ν.map (fun ω => (Z ω, ω))
    μ.map Z ≪ ν.map Z ∧
    ∀ᵐ z ∂μ.map Z, π_μ.condKernel z ≪ π_ν.condKernel z := by

```

## Route

`prefix_of_trace_sub`: rational times are dense and traces are compact, so `X.trace ⊆ Y.trace`. `Y` is a homeomorphism of [0,1] onto its trace; pull `X` back to an injective continuous path φ in [0,1] with φ 0 = 0, so φ is strictly monotone with image [0,s], and `X = Y.part 0 s` by `eq_of_simple_trace_ends`.
`ae_condKernel_ac_of_ac`: replace the 120-line proof. With `ρ_μ = μ.map (fun ω => (Z ω, ω))` one has `ρ_μ = (μ.map Z) ⊗ₘ ρ_μ.condKernel` (disintegration, `ρ_μ.fst = μ.map Z`), the same for ν, and `ρ_μ ≪ ρ_ν` from `hac.map`. Mathlib has `Measure.AbsolutelyContinuous.kernel_of_compProd : μ ⊗ₘ κ ≪ ν ⊗ₘ η → ∀ᵐ a ∂μ, κ a ≪ η a` (file `Mathlib/Probability/Kernel/Composition/AbsolutelyContinuous.lean`; check its namespace). That is the second claim; the first is `hac.map hZm`.
`exists_measurable_factor_of_ae_det`: only 2 errors, keep the proof. `ae_of_tower_disintegrate`: 4 errors, keep the proof.

## Useful lemmas

- `Measure.ae_ae_of_ae_compProd`, `Measure.ae_compProd_of_ae_ae hset h`, `N1_1.map_pair_eq_compProd hG`, `measurableSet_toMeasurable`.
- `N6_4.exists_map_clock`, `N14_1.continuousOn_inverseOn` for the inverse of a simple curve.

## Traps

- `Measure.withDensity_absolutelyContinuous` has another name: `MeasureTheory.withDensity_absolutelyContinuous`.
- `ContinuousOn.strictMonoOn_or_strictAntiOn_of_injOn` does not exist: `ContinuousOn.strictMonoOn_of_injOn_Icc'`.
- `≪` goals: `refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_`.
- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py PrefixTower` shows 0 errors after `dev.sh PrefixTower`, no `sorry`, then the acceptance steps of PLAN.md.
