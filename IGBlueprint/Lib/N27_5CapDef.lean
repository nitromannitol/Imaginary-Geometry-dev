import IGBlueprint.Lib.N43_1FinRcv

/-!
# Node 27.5: a stretch of a ray in the image of a cap is a stretch of a chord (the statement)

`SendCore`: the reverse of `N43_1Fin.receive_core`, for a general seed. If a stopped ray stays after the time `τ`
in the image of the inner cap up to the time `v`, then its arc on `[r, v]`, `τ < r < v`, is the image of a stretch
of the matched chord, and the chord stays in the inner cap up to the end of this stretch.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Cap

open IGBlueprint
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N27_1Fin (kcap phys)
open IGBlueprint.Lib.N27_5Fin (TipX Matched)
open IGBlueprint.Lib.N28_2Fin (arc)

/-- **The reverse of `N43_1Fin.receive_core`.** -/
def SendCore : Prop :=
  ∀ {e : PlaneRay} {τ : ℝ} {o : Opening} {G k₀ : ℂ → ℂ} {δ a D : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}
    {p : Seed} (_ : p.good) {U V : Window} (z : ℂ) (_ : TipX e τ p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D)
    {x : ExitPair U} (_ : x.1.absolute τ = e.absolute τ) (_ : Adm p V x.1) (_ : τ < x.1.exitTime V)
    {w : Curve × HField} (_ : Matched e τ p o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D x w) (_ : w.1.Simple) (_ : w.1.start = pt 0)
    (_ : w.1.trace ⊆ closure half) (_ : w.1.finish = pole) {r v : ℝ} (_ : τ < r) (_ : r < v)
    (_ : v ≤ x.1.exitTime V) (_ : ∀ y ∈ Ioc τ v, ∃ u ∈ kcap a (D/4), x.1.η y = phys (e.trace τ) o (G u))
    (_ : InjOn x.1.η (Icc r v)) (_ : ∀ y₀ < r, ∀ y ∈ Icc r v, x.1.η y₀ ≠ x.1.η y),
    ∃ t t', 0 < t ∧ t < t' ∧ t' ≤ 1 ∧ (∀ s ∈ Ioc 0 t', w.1.run s ∈ pt '' kcap a (D/4)) ∧
      x.1.η r = phys (e.trace τ) o (G (value (w.1.run t))) ∧
      (∀ y' ∈ Icc t t', ∃ y ∈ Icc r v, x.1.η y = phys (e.trace τ) o (G (value (w.1.run y')))) ∧
      (w.1.part t t').map (atInfinity fun u => phys (e.trace τ) o (G u) + z) = arc (fun y => x.1.η y + z) r v

end IGBlueprint.Lib.N27_5Cap
