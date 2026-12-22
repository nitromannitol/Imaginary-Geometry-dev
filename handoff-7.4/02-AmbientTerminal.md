# 7.4/02 · AmbientTerminal

File `IGBlueprint/Lib/N7_4AmbientTerminal.lean` (794 lines). Requires: 7.4/01, PocketReader.

**State.** Last recheck: one real error (a unification timeout in `measurable_affField_comp`), repaired. Acceptance: see PLAN.md, table of modules.

## Statements (exact, copied from the file)

```lean
theorem given_push {Ω X Y A B : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B] [Nonempty Y] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hG : Given P Z G K)
    {Ψ : X × Y → B} (hΨ : Measurable Ψ) {g : X → A} (hg : Measurable g) (L : Kernel A B)
    [IsMarkovKernel L] (h : ∀ᵐ x ∂P, (K (Z x)).map (fun y => Ψ (Z x, y)) = L (g (Z x))) :
    Given P (fun x => g (Z x)) (fun x => Ψ (Z x, G x)) L := by

theorem given_mix_along {Ω A B H Y : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace H] [MeasurableSpace Y] {Q : Measure Ω}
    [IsFiniteMeasure Q] {C : Ω → A} {W : Ω → B} (hC : Measurable C) (hW : Measurable W)
    {κ : Kernel A B} [IsMarkovKernel κ] (h0 : Given Q C W κ) {R : A × B → H} {G : A × B → Y}
    (hR : Measurable R) (hG : Measurable G) {D : Set (A × B)} (hD : MeasurableSet D)
    (K : Kernel H Y) [IsMarkovKernel K]
    (h : ∀ᵐ ω ∂Q, Given ((κ (C ω)).restrict {b | (C ω, b) ∈ D}) (fun b => R (C ω, b))
      (fun b => G (C ω, b)) K) :
    Given (Q.restrict {ω | (C ω, W ω) ∈ D}) (fun ω => R (C ω, W ω)) (fun ω => G (C ω, W ω)) K := by

theorem terminalAt_law {p : Profile} {k : ℝ} {s : Side} {h : HField} {U : Curve}
    {f : SphereMap} {H₀ : HField} {hts : ℝ → ℝ} (hk : 0 < k) (hp : p.valid) (hreq : p.required s)
    (ht : TerminalAt p k s h U f H₀ hts) {g : C(N42_1ChartRead.K, Sph)}
    (hg : ∀ z : N42_1ChartRead.K, g z = f z) {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X : Ω → HField} {S₀ : Set ℝ} {m₀ : ℂ → ℝ} (hS₀ : S₀.Finite)
    (hX : InteractingSLE.IsGFFWithBoundaryData ν X hts S₀)
    (hm₀ : InteractingSLE.IsBoundedHarmonicExtension hts S₀ m₀) :
    ν.map (fun ω => affField (s.sign * (2 * lp k)) (wallChart s.opp U) g (X ω)) =
      afterUpKernel p k hk s U := by

theorem fiber_connect {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hsamp : Sampler sampleStage) (hg : AmbGeom p k s h c) (hdone : c.done = false)
    (hnr : ¬ c.w.ready) (hopp0 : avoid k ≤ c.w.cum s.opp 0) {q : CursorCode}
    (hm : CodeMatch (q, c.h) c) {R : Curve × HField → HField} (hR : Measurable R) :
    Given ((c.w.field k).restrict {y | (stepCode k s (q, y)).1.2.2.1 = true})
      (fun y => (stepCode k s (q, y)).1.2.2.2) (fun y => readField k s R (q, y))
      (afterUpKernel p k hk.1 s) := by

theorem fiber_active {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hsamp : Sampler sampleStage) (hg : AmbGeom p k s h c) (hdone : c.done = false)
    (hrdy : c.w.ready) (hopp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c.w.cum s.opp r) {q : CursorCode}
    (hm : CodeMatch (q, c.h) c) {R : Curve × HField → HField} (hR : Measurable R)
    (hRe : ∀ c h, c.Simple → halfChord c → Disjoint c.realTrace s.opp.ray →
      R (c, h) = (incident c s.opp.sign).inPocket k h) :
    Given ((c.w.field k).restrict {y | (stepCode k s (q, y)).1.2.2.1 = true})
      (fun y => (stepCode k s (q, y)).1.2.2.2) (fun y => readField k s R (q, y))
      (afterUpKernel p k hk.1 s) := by

theorem ambient_terminal_kernel {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) :
    Given ((p.actual k).field k) (ambArcCode p k s)
      (fun h => (incident (ambArcCode p k s h) s.opp.sign).inPocket k h)
      (afterUpKernel p k hk.1 s) := by

theorem ambient_terminal_pocket_fresh {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) :
    Given ((p.actual k).field k) (ambArcCode p k s)
      (fun h => (incident (ambArcCode p k s h) s.opp.sign).inPocket k h)
      (fun U => ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).field k) := by

```

## Route

Fresh proof (not n2's): the completing step is fibered over the state before it. On a fiber the arc and the pocket field are a fixed measurable function of the current field (`fiber_connect`, `fiber_active`), whose law is the kernel `afterUpKernel` of the arc; `given_mix_along` mixes over the fibers and `given_sum` adds the steps m.

## Useful lemmas

- `affField`, `measurable_affField_comp`, `afterUpKernel_eq` (PocketReader).

## Traps

- `(measurable_affField _).comp …` times out in unification: use `measurable_affField_comp`.

## Done when

`errs.py AmbientTerminal` shows 0 errors after `dev.sh AmbientTerminal`, no `sorry`, then the acceptance steps of PLAN.md.
