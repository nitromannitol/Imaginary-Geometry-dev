import IGBlueprint.Lib.N5_3GapOrientation
import IGBlueprint.Lib.N5_3LiftOrder

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region N4_2 N5_3LiftBase N5_3LiftDivide

/-- The sum of actual chart lifts at the two ends of a gap is the
global directed secant lift of the original holder. -/
theorem gap_end_lift {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hy : Pasted c y side) {p q : Pocket} (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord (p.branch y)) (hg : q.side = p.side.opp)
    {A : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A orderedTriangle)
    (hA' : ∀ z ∈ orderedTriangle, ArgOf (A z) (secant (roundCurve c) z)) (hA₀ : A (0,1) = 0)
    {B C : ℂ × ℂ → ℝ}
    (hB : ContinuousOn B (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1))
    (hB' : ∀ z ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, ArgOf (B z) (dd (roundPocket p) z.1 z.2))
    (hBe : extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) B ((-1 : ℂ),1) =
      arg (roundPocket p 1-roundPocket p (-1)))
    (hCe : extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) C ((-1 : ℂ),1) =
      arg (roundPocket q 1-roundPocket q (-1))) :
    ∃ s ∈ Icc p.first p.last, ∃ t ∈ Icc p.first p.last, s < t ∧
      p.chart q.entry = c.run s ∧ p.chart q.exit = c.run t ∧
      A (s,t) = extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) B (roundPocket q (-1),roundPocket q 1) +
      extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) C ((-1 : ℂ),1) := by
  obtain ⟨s,hs',t,ht',hst,hcs,hct,hbs,hbt⟩ := gap_holder_clocks hc hy hp hs hq hg
  have h := round_bank_secant_transport hc hp hA hA' hA₀ hB hB' hBe hs' ht' hst
  obtain ⟨he,hl⟩ := roundPocket_ends hq
  rw [←show q.entry = (p.branch y).run q.first from hq.2.2.2.2.1.1.2.1] at he
  rw [←show q.exit = (p.branch y).run q.last from hq.2.2.2.2.1.1.2.2] at hl
  rw [hbs,hbt,←he,←hl,←hCe,add_comm] at h
  exact ⟨s,hs',t,ht',hst,hcs,hct,h⟩

end IGBlueprint.Lib.N5_3
