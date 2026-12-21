import IGBlueprint.InteriorTests
import IGBlueprint.RayFamilies
import IGBlueprint.Boundary
import IGBlueprint.Lib.N25_6RootAssembly
import IGBlueprint.Lib.N25_6InteriorComplete

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def Ray.lands (U : Window) (z : ℂ) (γ : Ray) (w : Sph) :=
  ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, live (around U z) γ t →
    endTime (around U z) γ i < t → sdist (pt (atPoint U z γ t)) w < ε

def Ray.fresh (U : Window) (z : ℂ) (γ : Ray) (s : ℝ) :=
  let V := around U z
  let E := {t | s ≤ t ∧ live V γ t}
  live V γ s ∧ InjOn (atPoint U z γ) E ∧
    ∀ t ∈ E, s < t → atPoint U z γ t ∉ (front U z γ s).finiteTrace

/-- Upper half-plane coordinates for a Jordan prime-end disk. Use
the actual marked lift to fix the derivative branch on the fresh
opening. At infinity the negative ray approaches x from the right. -/
def Aimed (k : ℝ) (z : ℂ) (γ : Ray) (x s : ℝ) (F : SphereMap) (α : ℂ → ℝ) :=
  let V := around hWin z
  let a := Ray.atClock V γ s
  let c := Ray.front hWin z γ s
  let p := Seed.flow k 0 0
  let A := F '' half
  Ray.fresh hWin z γ s ∧ A ⊆ half \ c.trace ∧
  (∀ᶠ u in 𝓝 (0 : ℝ), F (realPt u) ∈ c.trace) ∧
  (∀ᶠ u in 𝓝 (0 : ℝ), ∃ v : ℝ, F (exchange (realPt u)) = realPt v) ∧
  ChordChart F A c.finish (realPt x) ∧ Lift H (localCoord F) α ∧
  (∀ t, s < t → Ray.live V γ t → pt (Ray.atPoint hWin z γ t) ∈ A) ∧
  Tendsto (fun u => InverseOn F half (pt (Ray.atPoint hWin z γ u)))
    (𝓝[>] s) (𝓝 (pt 0)) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ side : Side, ∀ u ∈ side.ray, |u| < δ →
    Tendsto (fun w => a.mean p s (localCoord F w - z) - chi k * α w)
      (𝓝[H] (u : ℂ)) (𝓝 (side.sign * lam k))

def terminalTest (k : ℝ) (d : Steps) (x : ℝ) (α : ℂ → ℝ) :=
  let hL := limUnder (𝓝[<] x) d.value
  let hR := limUnder (𝓝[>] x) d.value
  ∃ a : ℝ, Tendsto (fun t : ℝ => α (t + Complex.I)) atTop (𝓝 a) ∧
    Tendsto (fun t : ℝ => α (t + Complex.I)) atBot (𝓝 (a-fullTurn)) ∧
    avoid k ≤ -(hR - chi k * (a-fullTurn))/lam k - 1 ∧
    avoid k ≤ (hL - chi k * a)/lam k - 1

/-- 25.6. The Jordan disk is given in a half-plane coordinate with
any finite step heights there. The comparison at two openings uses
the same genuine collars as 4.1. -/
theorem n25_6 (k : ℝ) (hk : flowing k) :
    InteriorTests k ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched k w m → C.comparison V k w m) ∧
    ∀ d : Steps, d.valid → ∀ z ∈ H, ∀ x : ℝ,
      let J := maximal (.flow k 0 0) (around hWin z) (fun u => d.mean (u+z))
      ∀ᵐ y ∂J, Ray.lands hWin z y.1 (realPt x) →
        (limUnder (𝓝[>] x) d.value - limUnder (𝓝[<] x) d.value)/lam k ≤ -2 ∧
        (∃ s F α, Aimed k z y.1 x s F α) ∧
        ∀ s F α, Aimed k z y.1 x s F α → terminalTest k d x α := by
  have hInt := IGBlueprint.Lib.N25_6.interior_complete hk.1
  exact ⟨hInt,IGBlueprint.Lib.N25_6.corridor_comparison k hk,
    IGBlueprint.Lib.N25_6.terminal_complete hk hInt
      (n23_1 (Seed.flow k 0 0) (IGBlueprint.Lib.N25_6.ordinary_seed_good hk) hk.2).2.1⟩

end IGBlueprint
