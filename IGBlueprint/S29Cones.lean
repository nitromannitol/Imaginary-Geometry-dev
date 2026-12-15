import IGBlueprint.LensFields

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def absoluteBanks (p : Seed) (θ φ : ℝ) (x y : Ray) :=
  let a := sheets p θ x
  let b := sheets p φ y 0
  ∀ l : Lens, l.incident (a 0) (a 1) →
    (∃ j : Lens, j.based p θ x ∧ j.dom = l.dom ∧ j.scaled) ∧
    (∃ j : Lens, j.based p θ x ∧ j.dom = l.dom ∧ j.chart = l.chart) ∧
    (l.calibrated (a 0) (a 1) → l.upright b b.packedLine)

/-- 29.7. One geometry-chosen section is enough. Both the identity
of directed secant lifts and the absolute law are specified. -/
theorem n29_7 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
    (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
    Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)) := by
  sorry

def properLensGraph {U : Window} (p : Seed) (θ φ : ℝ) (h : Fld U) (x y : Ray) :=
  let a := Passage.logLine (around U 0) x p θ
  let b := Passage.logLine (around U 0) y p φ 0
  let w := coneWord p ((φ-θ)*p.σ)
  ∀ l : Lens, l.completeIn U (a 0) (a 1) →
    (∃ j : Lens, j.dom = l.dom ∧ j.completeIn U (a 0) (a 1) ∧
      j.scaled ∧ j.calibrated (a 0) (a 1)) ∧
    (l.scaled → l.calibrated (a 0) (a 1) →
      ∀ s ∈ b.I, packed (b.pos s) = l.entry →
      ∃ t ∈ b.I, s < t ∧ packed (b.pos t) = l.exit ∧
        l.crosses (b.packedTo t) ∧
        l.traversal (b.packedTo t) = graphPath p.q w (l.field p φ h))

/-- 29.8. Independence of the joint curve-field observations given
the directed old ray. The proper-domain clause only uses lenses
entirely inside U and only on actual arrival. -/
theorem n29_8 {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray)
    (hk : flowing k) (ha : -chi k < α) (hl : 0 ≤ θ 0) (ho : θ 0 < θ 1)
    (hr : θ 1 < (Seed.flow k α β).r/chi k) :
    let p := Seed.flow k α β
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    let B := fun x => (X x).companion (γ x 1)
    (∀ h, conicPair p P θ h γ →
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      Conditional P A (fun x => (B x,(X x).groundField p (h x))) (LensGraphs p (θ 0) (θ 1))) ∧
    (∀ (U : Window) m (h : Ω → Fld U), properData U m →
      RayFamily (.proper U m) p P (fun _ => 0) θ h γ →
        ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (X x) (γ x 1)) := by
  sorry

end IGBlueprint
