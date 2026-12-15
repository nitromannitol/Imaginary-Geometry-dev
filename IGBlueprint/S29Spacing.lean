import IGBlueprint.S29Cones

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def twoRegions (c y : Curve) :=
  let V := H \ c.finiteTrace
  Crosscut half c ∧ c.start = pt 0 ∧ c.finish = pole ∧
  ∃ l r : Pocket, l.ofChord c ∧ l.side = .left ∧ r.ofChord c ∧ r.side = .right ∧
    points l.dom ≠ points r.dom ∧ componentsOf V = {points l.dom,points r.dom} ∧
    l.entry = pt 0 ∧ r.entry = pt 0 ∧ l.exit = pole ∧ r.exit = pole ∧
    Disjoint y.finiteTrace (points l.dom) ∧ (y.finiteTrace ∩ points r.dom).Nonempty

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
  sorry

def separatedRays {ι : Type} (γ : ι → Ray) :=
  (∀ i, (Ray.limitPath ⊤ 0 (γ i)).Simple) ∧
  ∀ i j, i ≠ j → Disjoint (Ray.limitPath ⊤ 0 (γ i)).openTrace
    (Ray.limitPath ⊤ 0 (γ j)).openTrace

def spacingValue (n : ℕ) (k : ℝ) := (n+2 : ℝ)*Real.sqrt k/4 - 2/Real.sqrt k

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
  sorry

end IGBlueprint
