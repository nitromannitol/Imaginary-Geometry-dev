import IGBlueprint.Lib.N26_3FinUnit
import IGBlueprint.Lib.N26_3FinThick

/-!
# Node 26.3: the geometric traces determine the field

`n26_3_of` has the frozen type of node 26.3. Its hypotheses are the exact frozen statements of
nodes 21.2, 22.1 and 26.1. Node 26.1 identifies the lift from the trace in the proper case. Nodes
21.2 and 22.1 enter because the laws `entrance`, `exitJoint` and `maximal` in the statement are
choices: they are the prescribed laws only once such laws are known to exist.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_3Fin

/-- **Node 26.3, from nodes 21.2, 22.1 and 26.1.** -/
theorem n26_3_of
    (n21_2 : ∀ (p : Seed) (_ : p.good),
      (∃! ν : Measure (WPField p.r), IsWPField ν) ∧ ∃ J, IsEntrance p J)
    (n22_1 : ∀ (p : Seed) (U : Window) (m : ℂ → ℝ) (_ : p.good) (_ : properData U m),
      (∀ V, IGBlueprint.exitWindow V U →
        let J := exitJoint p m V U
        (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
        (∀ τ, exitStop V J τ → posterior J τ) ∧
        ∀ O, IGBlueprint.exitWindow O U → insideCompactly V O →
          HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧
            (IGBlueprint.PlaneGraph p → IGBlueprint.ExitGraph p m V O U)) ∧
      (∃ V, IGBlueprint.Exhausts U V) ∧
      (∀ V, IGBlueprint.Exhausts U V → ∃! J, IGBlueprint.Maximal p U m V J) ∧
      (IGBlueprint.PlaneGraph p → IGBlueprint.ProperGraph p U m))
    (n26_1 : ∀ (k : ℝ) (_ : flowing k) (U : Window) (m : ℂ → ℝ) (_ : properData U m),
      let p := Seed.flow k 0 0
      (∀ V O, IGBlueprint.exitWindow V U → IGBlueprint.exitWindow O U → insideCompactly V O →
        let J := exitJoint p m V U
        ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
          BankPosterior J τ (period k) m g) ∧
      ∀ V, IGBlueprint.Exhausts U V → ∀ J, IGBlueprint.Maximal p U m V J →
        let Z := fun y : IGBlueprint.MaxPair U => fun i => (y.1 i).exitPath (V i)
        Recovers (J.restrict {y | divergent U (Z y)}) Z
          (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i))))
    {Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ)
    (P : Measure Ω) (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hd : denseList b.U z) (hs : SameField b k P z (fun _ => θ) h γ) :
    let Z := fun x => geometries b.U z (γ x)
    let large := ∀ᵐ x ∂P, ∀ i, divergent b.U (Z x i)
    (b.U = ⊤ ∨ large → Recovers P Z h) ∧
    (b.U ≠ ⊤ → ((scDomain b.U → thickBoundary b.U) ∧
      (thickBoundary b.U → large))) := by
  intro Z large
  refine ⟨fun H => ?_, fun hU => ⟨fun h => thick_of_sc h hU, large_proper n22_1 hs hU⟩⟩
  by_cases hU : b.U = ⊤
  · exact recovers_plane n21_2 hd hs hU
  · exact recovers_proper n22_1 n26_1 hd hs hU (H.resolve_left hU)

end IGBlueprint.Lib.N26_3Fin
