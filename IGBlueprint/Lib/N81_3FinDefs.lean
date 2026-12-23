import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N75_0FinDefs

/-!
 # Node 81.3 (corrected): the completed tail with a winding integer

`CircleBrownian` asks that almost every point of the space of ALL functions `ℝ → ℝ`, with its product sigma field, is a continuous function.
No probability measure has this property: a measurable set in the product sigma field depends on countably many times, so a measurable set
of continuous functions is empty. `CircleBrownian'` says instead that `P` is the law of a process with almost surely continuous paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint

/-- **Corrected definition.** The two sided circle Brownian motion: `P` is the law of a process with almost surely continuous paths; the phase is uniform at each
time and independent of the later increments, which are independent and normal. The only change to `IGBlueprint.CircleBrownian` is the second line. -/
def CircleBrownian' (v m₀ m₁ : ℝ) (P : Measure (ℝ → ℝ)) :=
  IsProbabilityMeasure P ∧
    (∃ (N : Experiment) (X : N.space → ℝ → ℝ), (∀ᵐ ω ∂N.law, Continuous (X ω)) ∧ HasLawOn N.law X P) ∧
    (∀ t, HasLawOn P (fun X => cis (X t)) uniformPhase) ∧
    ∀ (n : ℕ) (t : ℕ → ℝ), StrictMono t →
      let Δ := fun i : Fin n => fun X => X (t (i.val+1))-X (t i.val)
      iIndepFun Δ P ∧ IndepFun (fun X => cis (X (t 0))) (fun X i => Δ i X) P ∧
        ∀ i, NormalAt (P.map (Δ i)) (driftAcross m₀ m₁ (t i.val) (t (i.val+1)))
          (v*(t (i.val+1)-t i.val))

/-- **Corrected node 81.3**: the frozen text with `CircleBrownian'` for `CircleBrownian`. -/
def Corrected : Prop := ∀ (p : PairParameters), p.good → ∀ (j : ℝ × ℝ),
    let R := twoCanonicalEnds p j
    (∀ β t, let P := wpLaw p.q p.ρ (-β/Real.sqrt p.q)
      Recovers P (fun e s => cis (circlePhase p e (min t s)))
        (fun e => (e.prefixTo t,angleCorrection p e t))) ∧
    (∃ P : Measure (ℝ → ℝ),
      CircleBrownian' (circleVariance p) (circleDrift p j.1) (circleDrift p j.2) P ∧
      (∀ S > (0 : ℝ), ∃ (K : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Measure ((ℝ → ℂ) × ℝ)),
        (∀ n, Given P (circleTails n) (recentCircle S) (K n)) ∧
        ∀ᵐ X ∂P, Tendsto
          (fun n => tv (K n (circleTails n X)) (P.map (recentCircle S))) atTop (𝓝 0)) ∧
      (∀ S > (0 : ℝ), ∀ n : ℕ, S < n →
        Conditional P (circleTails n) (midDisplacement S) (fun z J =>
          NormalAt J (S*z.2.2/n) (2*circleVariance p*S*(1-S/n)))) ∧
      ∃ F : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Curve × Curve × ℤ,
        (∀ n, Equivalent ((P.map (circleTails n)).map (F n)) (R.map (stubWithInteger p n))) ∧
        ∀ V, commonTailValue P circleTails V → ∃ c, ∀ᵐ X ∂P, V X = c) ∧
    ∀ Q : Measure ((PlaneRay × PlaneRay) × ℤ), Q ≪ R → IsProbabilityMeasure Q →
      ∀ V, commonTailValue Q (stubWithInteger p) V → ∃ c, ∀ᵐ x ∂Q, V x = c

end IGBlueprint.Lib.N81_3Fin
