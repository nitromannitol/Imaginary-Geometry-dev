import IGBlueprint.S29ThreeData
import IGBlueprint.Lib.N29_11Closed
import IGBlueprint.Lib.N29_9Fin
import IGBlueprint.Lib.N29_10Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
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
  exact (Lib.N29_9Fin.n29_9_of n28_2) p P θ h γ hp hk hl h₁ h₂ hr hg

/-- 29.10. Separate positive events for the first and last prescriptions. -/
theorem n29_10 (P : Measure Ω) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hg : conicPair (.flow 3 0 0) P ![0,π] h γ) :
    ∀ e : Side, Positive P {x |
      let a := γ x 0
      ∃ l : Lens, l.based (.flow 3 0 0) 0 a ∧
        l.physicalError (Ray.limitPath ⊤ 0 a) e ∧
        l.crosses (sheets (.flow 3 0 0) π (γ x 1) 0).packedLine} := by
  exact Lib.N29_10Fin.n29_10 P h γ hg

/-- 29.11. Count parameter pairs, including those at multiply visited points. -/
theorem n29_11 (b : Background) (k : ℝ) (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ)
    (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray) (hg : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P,
      let A := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
      (A.crossPairs B).encard ≤ 1 := by
  exact (Lib.N29_11Closed.n29_11_of n27_5 n28_2) b k P z θ h γ hg

end IGBlueprint
