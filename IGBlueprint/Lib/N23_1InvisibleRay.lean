import IGBlueprint.Lib.N23_1HarmonicMultiple
import IGBlueprint.Lib.N23_1SeedAvoid

/-! Transfer harmonic invisibility from a stationary whole-plane law
to every prefix of the seed law, including the colliding regime. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Real
namespace IGBlueprint.Lib.N23_1
open IGBlueprint

theorem ae_invisible_rayLaw {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, ∀ T V, IsComp (e.prefixTo T).traceᶜ V →
      (∃ f, Extended f disc V) ∧ ∀ f, Extended f disc V →
        volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (e.prefixTo T).visits (f (cpt θ))} = 0 :=
  ae_invisible_multiple ⟨hp.1,hq⟩ hp.2 (N24_5.planeLaw_rayLaw hp)
    (ae_nonzero_rayLaw hp)

end IGBlueprint.Lib.N23_1
