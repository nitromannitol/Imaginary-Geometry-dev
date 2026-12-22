import IGBlueprint.Capacity
import IGBlueprint.S24Coordinate
import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.N26_1Root

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 26.1. The joint posterior statement includes the law of the
whole mean and uses the actual index in the chosen geometric lift.
The last observation records all of its transported predecessors. -/
theorem n26_1 (k : ℝ) (hk : flowing k) (U : Window) (m : ℂ → ℝ) (hu : properData U m) :
    let p := Seed.flow k 0 0
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ (period k) m g) ∧
    ∀ V, Exhausts U V → ∀ J, Maximal p U m V J →
      let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i))) := by
  exact Lib.N26_1.n26_1_of_exitUnique k hk U m hu (fun _ hV =>
    Lib.N22_1.local_exit_unique (Seed.flow k 0 0) (Lib.N26_1.flow_seed_good hk) hu hV)

/-- 26.3. Samples need only have their individual joint laws with
the same field. In the plane h is stored in the period section.
In the proper case the target is the original absolute field. -/
theorem n26_3 {Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ)
    (P : Measure Ω) (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hd : denseList b.U z) (hs : SameField b k P z (fun _ => θ) h γ) :
    let Z := fun x => geometries b.U z (γ x)
    let large := ∀ᵐ x ∂P, ∀ i, divergent b.U (Z x i)
    (b.U = ⊤ ∨ large → Recovers P Z h) ∧
    (b.U ≠ ⊤ → ((scDomain b.U → thickBoundary b.U) ∧
      (thickBoundary b.U → large))) := by
  sorry

end IGBlueprint
