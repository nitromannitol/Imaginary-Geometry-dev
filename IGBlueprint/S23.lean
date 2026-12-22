import IGBlueprint.S22
import IGBlueprint.Lib.N23_1Strict

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Harmonic nullity from every complementary component, tested by
angular Lebesgue measure in *every* disk uniformization. -/
def invisible (U A : Region) :=
  ∀ V, IsComp U V →
    (∃ f, Extended f disc V) ∧
    ∀ f, Extended f disc V →
      volume {x ∈ Icc (0 : ℝ) fullTurn | f (cpt x) ∈ A} = 0

def Curve.multiple (c : Curve) := {x | 1 < c.visits x}

namespace PlaneRay

/-- The restart can be approximated in order inside the complement,
even through a self-touch. No positive interval lies in the past. -/
def noCrossTo (e : PlaneRay) (T : ℝ) :=
  ∀ s t, s < t → t ≤ T →
    ¬ (e.portion s t).finiteTrace ⊆ e.trace s ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s

def simpleLiftTo (e : PlaneRay) (T : ℝ) :=
  ∃ l : ℝ → ℂ, ContinuousOn l (Iic T) ∧ InjOn l (Iic T) ∧
    ∀ t ≤ T, Complex.exp (l t) = e.η t

def ordinaryTo (e : PlaneRay) (T : ℝ) :=
  e.noCrossTo T ∧ e.simpleLiftTo T ∧ ∀ t ≤ T,
    e.η t ≠ 0 ∧ invisible (e.prefixTo t).traceᶜ (e.prefixTo t).multiple

end PlaneRay

/-- 23.1. All prefix assertions are simultaneous. For polarity
the point is chosen before sampling. -/
theorem n23_1 (p : Seed) (hp : p.good) (hq : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T) ∧
    (∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V)) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip := by
  exact Lib.N23_1Strict.n23_1_strict p hp hq

end IGBlueprint
