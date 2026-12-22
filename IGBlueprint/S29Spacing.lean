import IGBlueprint.S29SpacingData
import IGBlueprint.Lib.N29_14Fin
import IGBlueprint.Lib.N29_15Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 29.14. At κ = 2 the two ends alone do not select a component. -/
theorem n29_14 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (γ : Ω → Fin 3 → Ray)
    (hg : RayFamily (.plane (Seed.flow 2 (chi 2) 0).r) (.flow 2 (chi 2) 0)
      P (fun _ => 0) ![0,π,2*π] h γ) :
    let p := Seed.flow 2 (chi 2) 0
    p.ρ = 2 ∧ p.r = 4*lam 2 ∧ coneWord p (2*π*p.σ) = .adjacent 0 0 ∧
    ∀ᵐ x ∂P, (Ray.limitPath ⊤ 0 (γ x 0)).Simple ∧
      ∃ l : Lens, l.based p 0 (γ x 0) ∧
      (∀ j : Lens, j.based p 0 (γ x 0) → j.dom = l.dom) ∧
      twoRegions (l.transit p (2*π) (γ x 2)) (l.transit p π (γ x 1)) := by
  exact Lib.N29_14Fin.n29_14 P h γ hg

/-- 29.15. Include equality in the nonintersection region and
require simplicity also at n = 1. -/
theorem n29_15 (n : ℕ) (hn : 1 ≤ n) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      (k α β t : ℝ) (h : Ω → PlaneField) (γ : Ω → Fin n → Ray),
      flowing k → -chi k < α →
      let p := Seed.flow k α β
      let θ := fun i : Fin n => t + i.val*p.r/(n*chi k)
      RayFamily (.plane p.r) p P (fun _ => 0) θ h γ →
        (∀ᵐ x ∂P, separatedRays (γ x) ↔ k*lam k/2 ≤ p.r/n) ∧
        (p.r/n = k*lam k/2 ↔ α = spacingValue n k)) ∧
    StrictMonoOn (spacingValue n) (Ioo 0 4) ∧
    (∀ α, (∃ k, flowing k ∧ α = spacingValue n k) ↔ α < (n : ℝ)/2) ∧
    spacingValue n (8/((n : ℝ)+2)) = 0 := by
  exact Lib.N29_15Fin.n29_15 n hn

end IGBlueprint
