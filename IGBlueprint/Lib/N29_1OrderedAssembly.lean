import IGBlueprint.Lib.N29_1SideCross
import IGBlueprint.Lib.N29_1X
import IGBlueprint.S29LiftsData

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- Global closed-side comparisons and exclusion of shared pieces imply every conjunct
of the frozen lifted-ordering proposition. -/
theorem ae_ordering_of_closed_sides {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : conicPair p P θ h γ)
    (hshared : ∀ᵐ x ∂P, ¬ ((sheets p (θ 0) (γ x 0) 0).project 0).sharedAny
      ((sheets p (θ 1) (γ x 1) 0).project 0))
    (hside : ∀ᵐ x ∂P, ∀ i j : ℤ,
      range (sheets p (θ 1) (γ x 1) j).pos ⊆ closure (upSet (sheets p (θ 0) (γ x 0) i).pos) ∨
      range (sheets p (θ 1) (γ x 1) j).pos ⊆ closure (downSet (sheets p (θ 0) (γ x 0) i).pos)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      let A := (a 0).project 0
      let B := (b 0).project 0
      A.crossPairs B = ∅ ∧ ¬ A.sharedAny B ∧
      (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
      ∀ j, ∃ i, (a i).between (b j) (a (i+1)) := by
  have hb := ae_between_of_sides hp hq hg (hside.mono fun _ hs j i => hs i j)
  filter_upwards [hshared,hside,hb,ae_isLine' hp hq hg] with x hshr hs hbetween hl
  have hl' (i j : ℤ) : IsLine (sheets p (θ 0) (γ x 0) i) ∧ IsLine (sheets p (θ 1) (γ x 1) j) :=
    ⟨hl 0 (θ 0) i,hl 1 (θ 1) j⟩
  refine ⟨no_projected_crossPairs_of_closed_sides hl' hs,hshr,?_,hbetween⟩
  intro i j
  refine ⟨(hl' i j).1,(hl' i j).2,eq_empty_iff_forall_notMem.2 ?_⟩
  rintro ⟨s,t⟩ ⟨e,he⟩
  exact no_lifted_cross_of_closed_side (properLine_of_isLine (hl' i j).1) (hl' i j).2.2.1 (hs i j) he

end IGBlueprint.Lib.N29_1
