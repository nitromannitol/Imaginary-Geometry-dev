# 7.4/01 · AmbientGeom

File `IGBlueprint/Lib/N7_4AmbientGeom.lean` (3581 lines). Requires: the 32 accepted modules (WallAlgebra to AmbientFresh, on team/c6).

**State.** Compiles without errors since 22 Dec 01:08 UTC. Acceptance: see PLAN.md, table of modules.

## Statements (exact, copied from the file)

```lean
def TerminalAt (p : Profile) (k : ℝ) (s : Side) (h : HField) (U : Curve) (f : SphereMap)
    (H₀ : HField) (hts : ℝ → ℝ) : Prop :=

structure AmbGeom (p : Profile) (k : ℝ) (s : Side) (h : HField) (c : Cursor) : Prop where
  live : N42_1LiveChart.LiveChart c
  profile : N42_1RayProfile.Profile c
  simplePast : c.past.Nontrivial → c.past.Simple
  pastStart : c.past.start = pt 0
  pastSub : c.past.trace ⊆ closure half
  pastAvoidOpp : Disjoint c.past.realTrace s.opp.ray
  bdryToBdry : ∀ z ∈ closure half \ half, c.chart z ∈ (closure half \ half) ∪ c.past.trace
  holo : DifferentiableOn ℂ (localCoord c.chart) H
  mapsH : MapsTo (localCoord c.chart) H H
  injH : InjOn (localCoord c.chart) H
  fieldLift : ∃ α : ℂ → ℝ, Lift H (localCoord c.chart) α ∧
    (∀ x ∈ s.opp.ray, c.chart (realPt x) ∉ c.past.trace → Tendsto α (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
    c.h = coordField hWin (localCoord c.chart) α (chi k) (shift h (-s.sign * (2 * lp k)))
  /-- Off a finite exceptional set `S` containing `c.w.marks`, every `x ∈ d.ray \ S` is either:
      - free (`c.chart (realPt x) ∉ c.past.trace`) with original height/cumulative, OR
      - on `c.past.trace`, with `0 ≤ c.w.cum d |x|` and (for `d = s.opp`) locally constant
        connector/active-flank height reading! -/
  heights : ∃ S : Set ℝ, S.Finite ∧ c.w.marks ⊆ S ∧
    ∀ (d : Side) (x : ℝ), x ∈ d.ray → x ∉ S →
      (c.chart (realPt x) ∉ c.past.trace →
        ∃ y ∈ d.ray, y ∉ (ambientWord p k s).marks ∧ c.chart (realPt x) = realPt y ∧
          c.w.cum d |x| = (ambientWord p k s).cum d |y|) ∧
      (c.chart (realPt x) ∈ c.past.trace →
        0 ≤ c.w.cum d |x| ∧
        (d = s.opp →
          (∃ v ≤ (0 : ℝ),
            (∀ᶠ x' in 𝓝 x, c.chart (realPt x') ∈ s.physicalRay ∧
              (p.wall s).val |(value (c.chart (realPt x'))).re| = v) ∧
            c.w.heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + v)) ∨
          ((∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', c.chart (realPt x'') ∈ s.physicalRay)) ∧
            c.w.heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k))))
  /-- Before any ready (active) step, every `x ∈ s.ray` is fresh off `c.past.trace`. -/
  sRayFresh : c.w.ready → ∀ x ∈ s.ray, c.chart (realPt x) ∉ c.past.trace
  /-- Near the physical origin `pt 0` along the `s.opp`-bank of `c.past.trace`, `physExposed` is 0
      (i.e. whenever `c.past.Nontrivial`, every `x ∈ s.opp.ray` sufficiently close to the preimage of
      `pt 0` either has `¬ original` or has `(p.wall s).val = 0`). Recorded cleanly as: for any
      `x₀ ∈ s.opp.ray` with `c.chart (realPt x₀) = pt 0`, near `x₀` on the `c.past.trace` side
      (`x` between `x₀` and `0`) either `¬ original` or `(p.wall s).val = 0`! -/
  nearOriginZero : ∀ x₀ : ℝ, x₀ ∈ s.opp.ray → c.chart (realPt x₀) = pt 0 →
    ∃ δ > 0, ∀ x : ℝ, x ∈ s.opp.ray → |x| < |x₀| → |x₀| - δ < |x| →
      ((∀ᶠ x' in 𝓝 x, c.chart (realPt x') ∈ s.physicalRay ∧
        (p.wall s).val |(value (c.chart (realPt x'))).re| = 0) ∨
       (∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', c.chart (realPt x'') ∈ s.physicalRay)))

theorem terminal_connect {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hg : AmbGeom p k s h c) (hwo : c.w.ordered) (hnr : ¬ c.w.ready)
    (hopp0 : avoid k ≤ c.w.cum s.opp 0) (hemp : c.w.sites s ∩ s.ray = ∅) {U : Curve}
    (hU : U = c.past.join ((alongRay s).map c.chart)) :
    TerminalAt p k s h U c.chart c.h (c.w.heights k) := by

theorem terminal_active {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hg : AmbGeom p k s h c) (hwo : c.w.ordered)
    (hfresh : ∀ x ∈ s.ray, c.chart (realPt x) ∉ c.past.trace) {a : Stage}
    (hge : a ∈ N4_6Gen.Gen) (hG8 : a ∈ N2_8Transfer.G8) (htop : a.life = ⊤)
    (hdisj : Disjoint a.path.realTrace s.opp.ray) {U : Curve}
    (hU : U = c.past.join (a.path.map c.chart)) :
    TerminalAt p k s h U (c.chart ∘ (incident a.path s.opp.sign).chart)
      ((incident a.path s.opp.sign).inPocket k c.h)
      ((incident a.path s.opp.sign).pocketHeights c.w k) := by

theorem ambCursor_geom {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) :
    ∀ᵐ h ∂(p.actual k).field k, ∀ n : ℕ, (ambCursor p k s h n).done = false →
      AmbGeom p k s h (ambCursor p k s h n) := by

theorem ambCursor_terminal_geom {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) :
    ∀ᵐ h ∂(p.actual k).field k,
      ∃ m < ambTermBound p s,
        (ambCodeN p k s m h).1.2.2.1 = false ∧
        (ambCodeN p k s (m + 1) h).1.2.2.1 = true ∧
        (ambCursor p k s h m).done = false ∧
        (ambCursor p k s h (m + 1)).done = true ∧
        (ambCodeN p k s m h).1.2.1 = (ambCursor p k s h m).w ∧
        (ambCodeN p k s m h).2 = (ambCursor p k s h m).h ∧
        ambArc p k s h = ambArcCode p k s h ∧
        ambArc p k s h = (ambCursor p k s h (m + 1)).past ∧
        let U := ambArcCode p k s h
        let q_U := incident U s.opp.sign
        let u_rem := physRemaining s (p.wall s) U
        U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
        q_U.ofChord U ∧ q_U.side = s.opp ∧ q_U.base = s.opp.physicalRay ∧
        physDescribes s (p.wall s) U u_rem ∧
        (∀ x : ℝ, 0 ≤ x → u_rem.val x ≤ 0) ∧ u_rem.endsOK ∧
        (p.afterUp s q_U u_rem).valid ∧ (p.afterUp s q_U u_rem).endsOK ∧
        (¬ (ambCursor p k s h m).w.ready →
          ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
            EqOn q_U.chart ((ambCursor p k s h m).chart ∘ translate (s.opp.sign * b) ∘ dilation a) (closure half) ∧
            q_U.inPocket k h =
              shift (pullAdd hWin (fun z : ℂ => (a : ℂ) * z + (s.opp.sign * b : ℝ)) (fun _ => 0)
                (ambCursor p k s h m).h) (s.sign * (2 * lp k)) ∧
            ∃ S : Set ℝ, S.Finite ∧ ((p.afterUp s q_U u_rem).actual k).marks ⊆ S ∧
              ∀ x ∉ S, ((p.afterUp s q_U u_rem).actual k).heights k x =
                (ambCursor p k s h m).w.heights k (a * x + s.opp.sign * b) + s.sign * (2 * lp k)) ∧
        ((ambCursor p k s h m).w.ready →
          let a_m := sampleStage (k, (ambCursor p k s h m).w, (ambCursor p k s h m).h)
          let p_m := incident a_m.path s.opp.sign
          a_m.life = ⊤ ∧ p_m.ofChord a_m.path ∧ p_m.side = s.opp ∧
          ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
            EqOn q_U.chart ((ambCursor p k s h m).chart ∘ p_m.chart ∘ translate (s.opp.sign * b) ∘ dilation a) (closure half) ∧
            q_U.inPocket k h =
              shift (pullAdd hWin (fun z : ℂ => (a : ℂ) * z + (s.opp.sign * b : ℝ)) (fun _ => 0)
                (p_m.inPocket k (ambCursor p k s h m).h)) (s.sign * (2 * lp k)) ∧
            ∃ S : Set ℝ, S.Finite ∧ ((p.afterUp s q_U u_rem).actual k).marks ⊆ S ∧
              ∀ x ∉ S, ((p.afterUp s q_U u_rem).actual k).heights k x =
                p_m.pocketHeights (ambCursor p k s h m).w k (a * x + s.opp.sign * b) + s.sign * (2 * lp k)) := by

```

## Route

Nothing to prove. `AmbGeom p k s h c` is the invariant of the ambient cursor; `ambCursor_terminal_geom` gives, almost surely, a step m with the terminal description `TerminalAt` of the completed arc.

## Useful lemmas

- none

## Traps

- `levelAt_pull` needs explicit `(φ := …) (f := …) (g := …)`.

## Done when

`errs.py AmbientGeom` shows 0 errors after `dev.sh AmbientGeom`, no `sorry`, then the acceptance steps of PLAN.md.
