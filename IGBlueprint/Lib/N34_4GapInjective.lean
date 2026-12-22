import IGBlueprint.Lib.N34_4RayWalls
import IGBlueprint.Lib.N29_8SelectedRay

/-!
# Node 34.4: only one lens of the first ray covers a given point

The gap between two consecutive sheets of the first ray lies in one period of the exponential.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5

open private liftMap_diff from IGBlueprint.Lib.N29_8NameUnique

/-- The lenses of the first ray project injectively, and two of them which cover a common point
have the same physical window. -/
theorem gap_injective {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (hp : p.good) (hk : p.q < 4)
    (hg : conicPair p P θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) (m : ℂ) :
    ∀ᵐ x ∂P, ∀ l : Lens, l.based p (θ 0) (γ x 0).ground → InjOn l.project H ∧
      ∀ j : Lens, j.based p (θ 0) (γ x 0).ground → m ∈ l.physical → m ∈ j.physical →
        l.physical = j.physical := by
  filter_upwards [ae_strip_companion hp hk hg hd] with x hs l hl
  set a := sheets p (θ 0) (γ x 0).ground 0 with ha
  set c := sheets p (θ 0) (γ x 0).ground 1 with hc
  have hD := deckPair_of_strip hs
  have hinj : InjOn Complex.exp (a.gapRegion c) := by
    rw [gapRegion_eq hD]
    exact exp_injOn_gap hD
  have hsub : ∀ j : Lens, j.based p (θ 0) (γ x 0).ground → points j.dom ⊆ a.gapRegion c := by
    intro j hj
    obtain ⟨z, -, hz⟩ := hj.1.2.1
    rw [hz]
    exact connectedComponentIn_subset _ _
  refine ⟨?_, fun j hj hml hmj => ?_⟩
  · obtain ⟨-, hlift, hmaps, -⟩ := liftMap_diff (l := l) hl.1.1
    exact hinj.comp hlift fun z hz => hsub l hl (hmaps hz)
  · obtain ⟨z, hz, hzm⟩ := hml
    obtain ⟨w, hw, hwm⟩ := hmj
    have e : z = w := hinj (hsub l hl hz) (hsub j hj hw) (hzm.trans hwm.symm)
    subst e
    obtain ⟨u, -, hu⟩ := hl.1.2.1
    obtain ⟨v, -, hv⟩ := hj.1.2.1
    have hdom : points l.dom = points j.dom := by
      rw [hu] at hz ⊢
      rw [hv] at hw ⊢
      rw [connectedComponentIn_eq hz, connectedComponentIn_eq hw]
    unfold Lens.physical
    rw [hdom]

end IGBlueprint.Lib.N34_4
