import IGBlueprint.S23
import IGBlueprint.Lib.N23_1ExitTransfer

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- The conditional assembly has exactly the frozen 23.1 conclusion. -/
theorem c1_n23_1_frozen_match (p : Seed) (hp : p.good) (hq : p.q < 4)
    (hrep : ∀ U V m, properData U m → exitWindow V U →
      Lib.N23_1.StoppedPlaneRep p V (exitJoint p m V U)) :
    (∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T) ∧
    (∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V)) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip :=
  Lib.N23_1.n23_1_of_stoppedPlaneRep p hp hq hrep

end IGBlueprint

#print axioms IGBlueprint.c1_n23_1_frozen_match

namespace IGBlueprint
/-- The witness-as-hypothesis root also has exactly the frozen conclusion. -/
example (p : Seed) (hp : p.good) (hq : p.q < 4)
    (hW1 : ∀ U V m, properData U m → exitWindow V U →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
        (ν : Measure Ω) (_ : SFinite ν) (_ : NeZero ν) (Φ : Ω → ExitPair U) (g : Ω → PlaneRay),
        Measurable Φ ∧ Measurable g ∧ exitJoint p m V U ≪ ν.map Φ ∧ ν.map g ≪ p.rayLaw ∧
        ∀ᵐ ω ∂ν, (Φ ω).1 ∈ Lib.N20_0.planeCont ∧ (Φ ω).1.η = ((g ω).exitRay V).η) :
    (∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T) ∧
    (∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V)) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip :=
  Lib.N23_1.n23_1_of_exitWitness p hp hq hW1
end IGBlueprint
