import IGBlueprint.Lib.N81_2FinRoot
import IGBlueprint.Lib.N81_2FinTip

/-!
# Node 81.2, `SingleLevel` from the statement `step` of 78.1

`XoneStep` has the text of `N78_Xone.step` (`78.1/XoneRoot.lean` of the other group), with `Pinched` written out.
`singleLevel_of_step : XoneStep → Root812.SingleLevel`. The proofs of `time_change`, `once` and `xoneFibre` are those of `XoneRoot.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N81_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N78_Tips

/-- **Step.** For almost every ray time, a later pass a nonzero number of turns away is pinched. -/
def XoneStep : Prop := ∀ (p : PairParameters) (_ : p.good) (B : Curve) (M : Measure Curve) [IsProbabilityMeasure M]
    (_ : pairComponents' p B M), ∀ᵐ A ∂M, ∀ c : ℝ ≃o ℝ,
      (∀ t, (coordinateRay' A).η t = Complex.exp ((relativeLift (heldLift' B) A).pos (c t))) →
      ∀ᵐ s ∂(volume : Measure ℝ), ∀ u, s < u → ∀ k : ℤ, k ≠ 0 →
        (relativeLift (heldLift' B) A).pos (c u)
          = (relativeLift (heldLift' B) A).pos (c s) + k * (2 * π * Complex.I) →
        (relativeLift (heldLift' B) A).pos (c u) ∈ range (heldLift' B).pos ∧
          (relativeLift (heldLift' B) A).pos (c u) - 2 * π * Complex.I ∈ range (heldLift' B).pos

theorem time_change (p : PairParameters) (B : Curve) (M : Measure Curve) [IsProbabilityMeasure M]
    (h : pairComponents' p B M) : ∀ᵐ A ∂M, ∃ c : ℝ ≃o ℝ,
      ∀ t, (coordinateRay' A).η t = Complex.exp ((relativeLift (heldLift' B) A).pos (c t)) := by
  have h4 := h.2.2.2
  filter_upwards [h4] with A hA
  have hb := (cuts_of_ordered hA.1).2
  have hl := hA.1.2.1
  obtain ⟨e, cc, he, -, hη, hpe⟩ := stub_of_lift hb hl
  obtain ⟨hEg, hEt, hEp, -⟩ := he.chosen hpe
  have hηe : (coordinateRay' A).η = e.η := eta_unique hEg he.gen hEt he.top (hEp.trans hpe.symm)
  exact ⟨cc, fun t => by rw [hηe, hη]⟩

theorem lift_once (p : PairParameters) (B : Curve) (M : Measure Curve) [IsProbabilityMeasure M]
    (h : pairComponents' p B M) : ∀ᵐ A ∂M, Function.Injective (relativeLift (heldLift' B) A).pos := by
  filter_upwards [h.2.2.2] with A hA
  exact (core_of_ordered hA.1).lg.inj

theorem xoneFibre (step : XoneStep) : ∀ q : PairParameters, q.good → ∀ B M, IsProbabilityMeasure M →
    pairComponents' q.swap B M → XoneFibre B M := by
  intro q hq B M hM h
  have hq' : q.swap.good := by
    obtain ⟨h1, h2⟩ := hq
    refine ⟨h1, ?_⟩
    constructor
    · show 0 < q.r - q.d
      linarith [h2.2]
    · show q.r - q.d < q.r
      linarith [h2.1]
  filter_upwards [time_change q.swap B M h, lift_once q.swap B M h, step q.swap hq' B M h] with A ⟨c, hc⟩ h1 h3
  refine ⟨c, hc, ?_⟩
  filter_upwards [h3 c hc] with s hs u hsu he
  rw [hc, hc, Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨k, hk⟩ := he
  by_cases h0 : k = 0
  · rw [h0, Int.cast_zero, zero_mul, add_zero] at hk
    exact absurd (h1 hk) (c.strictMono hsu).ne'
  exact hs u hsu k h0 hk

/-- **`SingleLevel`** from the one open statement of 78.1. -/
theorem singleLevel_of_step (step : XoneStep) : Root812.SingleLevel := by
  intro p hp P hP
  have hP' : OrderedResampling' p P := hP
  exact (singleTips_of_xone hp hP' (xoneFibre step)).exists

end IGBlueprint.Lib.N81_2Fin

#print axioms IGBlueprint.Lib.N81_2Fin.singleLevel_of_step
