import IGBlueprint.S72ThresholdData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- First half: the source ray of real angle `-π/2` has points arbitrarily near the target which are
off the physical image of the whole band of the two banks. Second half: the two banks start on one
physical path up to the first visit of the circle, at a point `e` which is not the opening; from there
they run along the two complementary arcs to the opening. -/
theorem n72_9 :
    (∀ᵐ x ∂upperConeExample.markedLaw,
      let p := upperConeExample
      let L := p.sourceLine (-(π/2)) x
      ∀ ε > 0, ∃ t ∈ L.I, ‖Complex.exp (L.pos t)‖ < ε ∧
        pt (Complex.exp (L.pos t)) ∉ coneProjection '' (p.banks x).closed) ∧
    ∀ᵐ x ∂boundaryConeExample.markedLaw,
      let Z := boundaryConeExample.banks x
      let F := coneProjection
      ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1, ∃ e ∈ Ioo (0 : ℝ) fullTurn,
        ((Z .left).part 0 t).map F = ((Z .right).part 0 v).map F ∧
        F ((Z .left).run t) = cpt e ∧ (∀ s ∈ Ico (0 : ℝ) t, F ((Z .left).run s) ∈ disc) ∧
        F '' ((Z .left).part t 1).trace = cpt '' Icc 0 e ∧
        F '' ((Z .right).part v 1).trace = cpt '' Icc e fullTurn := by
  sorry

theorem n72_10 (K α β : ℝ) (hK : 4 < K) (ha : α < chi (dual K)) :
    let p := halfPlaneCone K α β
    let a := p.circular
    p.c = K-6-2*π*α/lam K ∧
    (p.law.map Prod.fst = radial K (-β/Real.sqrt K) a) ∧
    (∀ x ∈ Ioo (0 : ℝ) π,
      -(a.harmonic K p.C (cis x) + insertion (a.strength K) (-β) (cis x)) =
        -lam K - 3*period (dual K)/4 + chi (dual K)*x) ∧
    radial 8 (-1/Real.sqrt 8) (halfPlaneCone 8 0 1).circular ≠
      radial 8 1 (halfPlaneCone 8 0 1).circular := by
  sorry

theorem n72_11 (p : ConeProfile) (hp : p.good) (hc : -2 < p.c) :
    ∀ᵐ x ∂p.markedLaw, ∀ (t : ℝ≥0) (B : ConeComparison p x t) (s : Side) (a b : ℝ),
      B.valid → B.Framed → B.OuterPass s a b →
      let S := B.chart '' (realPt '' Ioo a b)
      let A := x.1.path.trace
      let swallowed := ∀ y ∈ S, y ∉ closure (pt '' x.1.dom t)
      (swallowed → p.c ≤ crit p.K → S ⊆ A) ∧
      (swallowed → crit p.K < p.c → ∀ u v, a ≤ u → u < v → v ≤ b →
        ¬ B.chart '' (realPt '' Ioo u v) ⊆ A) ∧
      (avoid p.K ≤ p.c → Disjoint S (x.1.arc t).trace ∧ (swallowed → Disjoint S A)) := by
  sorry

end IGBlueprint
