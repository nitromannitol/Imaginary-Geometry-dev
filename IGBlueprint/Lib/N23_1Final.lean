import IGBlueprint.Lib.N23_1Fin
import IGBlueprint.Lib.N22_1Fin

/-! # Node 23.1, with no hypotheses -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint

/-- Node 23.1, with no hypotheses -/
theorem n23_1 :
    ∀ p : Seed, p.good → p.q < 4 →
      (∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T) ∧
      (∀ U V m, properData U m → exitWindow V U →
        ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V)) ∧
      (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
        let L := chordal p.q (.one s x p.ρ)
        (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
        ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
      ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
        ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip :=
  n23_1_of_ac @N22_1Fin.n22_1_of N22_1Fin.exit_tilt

end IGBlueprint.Lib.N23_1Fin
