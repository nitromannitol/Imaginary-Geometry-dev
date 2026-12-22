import IGBlueprint.S28GraphData
import IGBlueprint.S24Order

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 28.3. Both formulations of determination use the regular
coordinate, before adding the fixed conic singularity. -/
theorem n28_3 (k α β : ℝ) (hk : flowing k) (ha : -chi k < α) :
    let p := Seed.flow k α β
    p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
    ∀ U m, properData U m → ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U := by
  sorry

/-- 28.4. Includes the two-sample law (take ι = Fin 2). All
ordered, directed observations in a dense family are simultaneous.
No unconditional one-angle inverse in proper domains is asserted. -/
theorem n28_4 {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (k θ : ℝ)
    (b : Background) (P : Measure Ω) (z : ι → ℂ) (h : Ω → Fld b.U) (γ : Ω → ι → Ray)
    (hf : SameField b k P z (fun _ => θ) h γ) :
    let Z := fun x => geometries b.U z (γ x)
    Recovers P h Z ∧
    (b.U = ⊤ →
      (∀ᵐ x ∂P, ∀ i j, z i ≠ z j → coalesce k θ (z i) (z j) (γ x i) (γ x j)) ∧
      (denseList b.U z → Recovers P Z h)) := by
  sorry

end IGBlueprint
