import IGBlueprint.Lib.N29_1ContactBase
import IGBlueprint.Lib.N29_1RestartFresh
import IGBlueprint.Lib.N29_1AllContacts

/-!
# Node 29.1: the local rule at all contacts

This uses the rules of 27.5 and 28.2.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The touching regime follows from the earlier return-contact rule, and in the
boundary-avoiding regime every projected visit is fresh. -/
theorem ae_localRule_all_contacts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ (O : Window) (F : Fld O), LocalRule p.q (fun _ => univ) F
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t := by
  by_cases hρ : p.ρ < avoid p.q
  · exact ae_localRule_of_return_node hp hq hρ hg
  · exact ae_localRule_of_injective_tips hp hq hg (ae_injective_rayLaw_of_avoid hp hq (le_of_not_gt hρ))

end IGBlueprint.Lib.N29_1
