import IGBlueprint.Lib.N29_8SelectedRay
import IGBlueprint.Lib.N29_8NameRay

/-!
# Node 29.8: the field of a fixed name

The piece `selected_gff` of the sub-root of `selected`: restricted to the event of a name, the
pulled field is the free field with the mean of the two cone heights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_8

open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ}
  {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

theorem selected_gff (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    (hb : ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground
      ((γ x 0).companion (γ x 1)))
    (hf : Conditional P (fun x => (γ x 0).ground)
      (fun x => (γ x 0).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    {i : ℕ} {E : Set Ω} {c : Ω → Curve} {Y : Ω → HField}
    (_he : MeasurableSet E) (hY : Measurable Y) (hne : P E ≠ 0)
    (hi : ∀ᵐ x ∂P, x ∈ E ↔ ∃ l, Tag p (θ 0) (γ x 0).ground i l)
    (ho : ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l →
        c x = l.transit p (θ 1) ((γ x 0).companion (γ x 1)) ∧
        Y x = l.field p (θ 1) ((γ x 0).groundField p (h x))) :
    GFF (normalize (P.restrict E)) Y (coneHeights p ((θ 1 - θ 0)*p.σ)).mean := by
  obtain ⟨G, t, hG, ht, -, hGt⟩ := names_ray hp hk hg hd i
  refine selected_gff_of_ray hp hk hg hd hb hf hY hne hi ho G t hG ht ?_
  filter_upwards [hGt] with x hx l htag
  exact ⟨(hx l htag).1, (hx l htag).2.symm⟩

end IGBlueprint.Lib.N29_8
