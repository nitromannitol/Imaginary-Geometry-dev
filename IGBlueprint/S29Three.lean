import IGBlueprint.S29Cones

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def RightTraversal (k l r : ℝ) (c : Curve) (ν : Measure Curve) :=
  (∀ᵐ y ∂ν, Pasted c y .right ∧
    ∀ v : Pocket, v.ofChord c → v.side = .left → Disjoint y.finiteTrace (points v.dom)) ∧
  (∀ v : Pocket, v.ofChord c → v.side = .right → HasLawOn ν v.branch (adjLaw k l r)) ∧
  Across ν (fun v => v.ofChord c ∧ v.side = .right) Pocket.branch

def MiddleLaw (p : Seed) (θ : Fin 3 → ℝ) (ac : Ray × Ray) (J : Measure Ray) :=
  let B := fun l : Lens => l.based p (θ 0) ac.1 ∧ l.scaled
  let d₃₂ := (θ 2-θ 1)*p.σ
  let d₂₁ := (θ 1-θ 0)*p.σ
  (∀ l, B l → RightTraversal p.q (d₃₂/lam p.q-2) (d₂₁/lam p.q-2)
      (l.transit p (θ 2) ac.2) (J.map (l.transit p (θ 1)))) ∧
  AcrossLenses J B (fun l => l.transit p (θ 1))

variable {Ω : Type} [MeasurableSpace Ω]

/-- 29.9. The observation consists only of the first and last
directed rays. The law specifies independence within a lens and
among different lenses. -/
theorem n29_9 (p : Seed) (P : Measure Ω)
    (θ : Fin 3 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 3 → Ray)
    (hp : p.good) (hk : p.q < 4) (hl : 0 ≤ θ 0)
    (h₁ : θ 0 < θ 1) (h₂ : θ 1 < θ 2) (hr : θ 2 < p.r/p.σ)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) :
    let X := fun x => γ x 0
    let Z := fun x => ((X x).ground,(X x).companion (γ x 2))
    let C := fun x => (Ray.geometry ⊤ 0 (γ x 0),Ray.geometry ⊤ 0 (γ x 2))
    Recovers P C Z ∧ Recovers P Z C ∧
    Conditional P Z (fun x => (X x).companion (γ x 1)) (MiddleLaw p θ) := by
  sorry

def Lens.physicalError (l : Lens) (c : Curve) (s : Side) :=
  let A := pt '' frontier l.physical
  let y := s.select c c.rev
  let t := y.firstTime A
  y.run t ∈ A ∧ y.run t ≠ expPacked (s.select l.entry l.exit)

/-- 29.10. Separate positive events for the first and last prescriptions. -/
theorem n29_10 (P : Measure Ω) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hg : conicPair (.flow 3 0 0) P ![0,π] h γ) :
    ∀ e : Side, Positive P {x |
      let a := γ x 0
      ∃ l : Lens, l.based (.flow 3 0 0) 0 a ∧
        l.physicalError (Ray.limitPath ⊤ 0 a) e ∧
        l.crosses (sheets (.flow 3 0 0) π (γ x 1) 0).packedLine} := by
  sorry

/-- 29.11. Count parameter pairs, including those at multiply visited points. -/
theorem n29_11 (b : Background) (k : ℝ) (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ)
    (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray) (hg : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P,
      let A := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
      (A.crossPairs B).encard ≤ 1 := by
  sorry

end IGBlueprint
