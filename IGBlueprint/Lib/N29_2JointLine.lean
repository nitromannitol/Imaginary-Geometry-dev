import IGBlueprint.Lib.N29_2IndexExtension
import IGBlueprint.Lib.N29_2TipLogRead

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- A single family of jointly Borel evaluations of the actual log lifts at arbitrary real
angles. Correctness holds at each existing alignment, with the angle shift applied to the
original field before taking the quotient. -/
theorem exists_joint_line_evals {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : Measurable F) :
    ∃ L : ℝ → PlaneField → ℝ → ℂ,
      (∀ t, Measurable fun y : ℝ × PlaneField => L y.1 y.2 t) ∧
      ∀ θ H, let H' := shift H (θ * p.σ)
        let e := F (reduceField p.r H')
        e.generated → ∀ t, e.η t ≠ 0 → ∀ j, (e.addIndex j).aligned p H' → L θ H t = deck j (e.tipLog t) := by
  obtain ⟨J, hJ, hj⟩ := exists_measurable_alignedIndex hp
  choose M hM hEq using exists_measurable_tipLog_at
  let H := fun y : ℝ × PlaneField => shift y.2 (y.1 * p.σ)
  let E := fun y : ℝ × PlaneField => F (reduceField p.r (H y))
  have hH : Measurable H := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    simp only [H, N21_2.shift_apply]
    exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add
      ((measurable_fst.mul_const p.σ).mul_const (mass φ))
  have hE : Measurable E := hF.comp ((N21_2.measurable_reduce p.r).comp hH)
  let i := fun y : ℝ × PlaneField => J (E y, H y)
  have hi : Measurable i := hJ.comp (hE.prodMk hH)
  refine ⟨fun θ h t => deck (i (θ, h)) (M t (E (θ, h))), fun t => ?_, ?_⟩
  · have hi' : Measurable fun y => ((i y : ℤ) : ℂ) := (measurable_of_countable (fun j : ℤ => (j : ℂ))).comp hi
    unfold deck
    exact ((hM t).comp hE).add ((hi'.const_mul _).mul_const _)
  · intro θ h H' e hgen t hne j ha
    have hj' := hj (E (θ, h)) (H (θ, h)) hgen j ha
    change deck (i (θ, h)) (M t (E (θ, h))) = deck j ((E (θ, h)).tipLog t)
    rw [show i (θ, h) = j from hj', hEq t _ hgen hne]

end IGBlueprint.Lib.N29_2
