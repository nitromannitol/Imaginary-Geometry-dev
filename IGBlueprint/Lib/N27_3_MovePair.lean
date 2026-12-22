import IGBlueprint.Arrivals
import IGBlueprint.Lib.N4_2
import IGBlueprint.Lib.N4_2Core

/-! 27.3/01: the difference of the secant lifts of two flattenings is constant along a path of pairs. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem move_pair {F G : Flattening} (hf : PairLift univ F.F F.L)
    (hg : PairLift univ G.F G.L) {x y : unitInterval → ℂ}
    (hx : Continuous x) (hy : Continuous y)
    (hF : ∀ i, F.F (y i) - F.F (x i) ∈ Complex.slitPlane)
    (hG : ∀ i, G.F (y i) - G.F (x i) ∈ Complex.slitPlane) :
    let D := fun p q => G.L p q - F.L p q -
      ((G.F q - G.F p).arg - (F.F q - F.F p).arg)
    D (x 1) (y 1) = D (x 0) (y 0) := by
  intro D
  have hne : ∀ i, x i ≠ y i := fun i h => by
    have := Complex.slitPlane_ne_zero (hF i)
    rw [h, sub_self] at this
    exact this rfl
  have hc : ∀ H : Flattening, PairLift univ H.F H.L →
      Continuous fun i => H.L (x i) (y i) := fun H hH =>
    hH.1.comp_continuous (hx.prodMk hy) (fun i => ⟨mem_univ _, mem_univ _, hne i⟩)
  have ha : ∀ H : Flattening, (∀ i, H.F (y i) - H.F (x i) ∈ Complex.slitPlane) →
      Continuous fun i => (H.F (y i) - H.F (x i)).arg := fun H hH =>
    Complex.continuousOn_arg.comp_continuous
      ((H.F.continuous.comp hy).sub (H.F.continuous.comp hx)) hH
  have he : ∀ H : Flattening, PairLift univ H.F H.L →
      (∀ i, H.F (y i) - H.F (x i) ∈ Complex.slitPlane) → ∀ i,
      Circle.exp (H.L (x i) (y i)) =
        Circle.exp ((H.F (y i) - H.F (x i)).arg - (y i - x i).arg) := by
    intro H hH hs i
    have h1 := (hH.2 (x i) (mem_univ _) (y i) (mem_univ _) (hne i)).1
    have h2 := N4_2.argOf_div (Complex.slitPlane_ne_zero (hs i))
      (sub_ne_zero.2 (hne i).symm)
    rw [N4_2.exp_eq_unit h1, N4_2.exp_eq_unit h2]
  have key := N4_2.increment_eq (φ := fun i => G.L (x i) (y i) - F.L (x i) (y i))
    (ψ := fun i => (G.F (y i) - G.F (x i)).arg - (F.F (y i) - F.F (x i)).arg)
    ((hc G hg).sub (hc F hf)) ((ha G hG).sub (ha F hF)) (fun i => by
      rw [Circle.exp_sub, he G hg hG, he F hf hF, ← Circle.exp_sub]
      congr 1
      ring)
  simp only [D]
  linarith

end IGBlueprint.Lib.N27_3
