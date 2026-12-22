import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.S04Local

/-!
# Node 25.6: a proposed correction, and the clause that is already proved

`Aimed` asks for a half-plane chart onto the whole component of `half \ front`, which surrounds the
prefix. `AimedIn` asks for a chart onto a simply connected part of it which contains the remaining
arc and a half-neighbourhood of the landing point. `Corrected` is the frozen statement with this
change only. It is stated here, not proved. The corridor clause is node 4.1 (`corridors`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint

/-- `Aimed` with the target domain a part of the complement of the prefix. -/
def AimedIn (k : ℝ) (z : ℂ) (γ : Ray) (x s : ℝ) (F : SphereMap) (α : ℂ → ℝ) :=
  let V := around hWin z
  let a := Ray.atClock V γ s
  let c := Ray.front hWin z γ s
  let p := Seed.flow k 0 0
  let A := F '' half
  Ray.fresh hWin z γ s ∧ A ⊆ half \ c.trace ∧
  (∃ r : ℝ, 0 < r ∧ pt '' (Metric.ball (x : ℂ) r ∩ H) ⊆ A) ∧
  ChordChart F A c.finish (realPt x) ∧ Lift H (localCoord F) α ∧
  (∀ t, s < t → Ray.live V γ t → pt (Ray.atPoint hWin z γ t) ∈ A) ∧
  Tendsto (fun u => InverseOn F half (pt (Ray.atPoint hWin z γ u)))
    (𝓝[>] s) (𝓝 (pt 0)) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ side : Side, ∀ u ∈ side.ray, |u| < δ →
    Tendsto (fun w => a.mean p s (localCoord F w - z) - chi k * α w)
      (𝓝[H] (u : ℂ)) (𝓝 (side.sign * lam k))

/-- The frozen statement of 25.6 with `AimedIn` for `Aimed`. NOT proved here. -/
def Corrected : Prop :=
  ∀ k : ℝ, flowing k → InteriorTests k ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched k w m → C.comparison V k w m) ∧
    ∀ d : Steps, d.valid → ∀ z ∈ H, ∀ x : ℝ,
      let J := maximal (.flow k 0 0) (around hWin z) (fun u => d.mean (u+z))
      ∀ᵐ y ∂J, Ray.lands hWin z y.1 (realPt x) →
        (limUnder (𝓝[>] x) d.value - limUnder (𝓝[<] x) d.value)/lam k ≤ -2 ∧
        (∃ s F α, AimedIn k z y.1 x s F α) ∧
        ∀ s F α, AimedIn k z y.1 x s F α → terminalTest k d x α

/-- The second clause of 25.6. -/
theorem corridors (k : ℝ) (hk : flowing k) :
    ∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched k w m → C.comparison V k w m :=
  (IGBlueprint.n4_1 k hk.1).2

end IGBlueprint.Lib.N25_6Fin
