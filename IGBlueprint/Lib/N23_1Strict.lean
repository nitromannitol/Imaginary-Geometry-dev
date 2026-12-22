import IGBlueprint.Lib.N23_1ExitTransfer
import IGBlueprint.Lib.N22_1ExitWitnessComplete

/-!
# Node 23.1, strict: from W1's unconditional proper exit witness

IG.tex 23.1. `N23_1.n23_1_of_exitWitness` (verified) reduces the conclusion of node 23.1 to an
s-finite exit witness for every proper window; W1's reviewed `N22_1.exitWitness`
(exact team/w1 0a36671f, lead ACCEPT 05:32Z) supplies it with no premise.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N23_1Strict
open IGBlueprint IGBlueprint.Lib N21_2 N20_0

/-- **Node 23.1** (conclusion of the original statement, in the unfolded form of
`N23_1.n23_1_of_exitWitness`). -/
theorem n23_1_strict (p : Seed) (hp : p.good) (hq : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ T : ℝ,
      (∀ s t, s < t → t ≤ T →
        ¬ (e.portion s t).finiteTrace ⊆ e.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic T) ∧ InjOn l (Iic T) ∧
        ∀ t ≤ T, Complex.exp (l t) = e.η t) ∧
      ∀ t ≤ T, e.η t ≠ 0 ∧ ∀ V, IsComp (e.prefixTo t).traceᶜ V →
        (∃ f, Extended f disc V) ∧ ∀ f, Extended f disc V →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (e.prefixTo t).visits (f (cpt θ))} = 0) ∧
    (∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U,
      (∀ s t, s < t → t ≤ x.1.exitTime V →
        ¬ (x.1.portion s t).finiteTrace ⊆ x.1.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (x.1.portion s t) < ε ∧ c.trace ⊆ x.1.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic (x.1.exitTime V)) ∧ InjOn l (Iic (x.1.exitTime V)) ∧
        ∀ t ≤ x.1.exitTime V, Complex.exp (l t) = x.1.η t) ∧
      ∀ t ≤ x.1.exitTime V, x.1.η t ≠ 0 ∧ ∀ W, IsComp (x.1.prefixTo t).traceᶜ W →
        (∃ f, Extended f disc W) ∧ ∀ f, Extended f disc W →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (x.1.prefixTo t).visits (f (cpt θ))} = 0) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip :=
  N23_1.n23_1_of_exitWitness p hp hq (N22_1.exitWitness p hp)

end IGBlueprint.Lib.N23_1Strict
